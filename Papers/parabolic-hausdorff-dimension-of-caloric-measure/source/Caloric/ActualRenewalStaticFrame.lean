import Caloric.ActualRenewalCompactRelease
import Mathlib.MeasureTheory.Measure.Prod

/-! Actual static-return Markov frame including an already-contacting
placement (exit time zero), and restriction by any actual measurable
state event at that contact. Needed to show the release subkernel
iteration is on the SAME Wiener path. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 650000

theorem renewal_shift_zero_of_start {n:ℕ}(p:SpatialPath n)(hp:p 0=0):
    spatialPathShift 0 p=p:=by
  ext u
  simp [spatialPathShift,hp]

theorem renewal_shift_add {n:ℕ}(p:SpatialPath n)(h r:ℝ≥0):
    spatialPathShift r (spatialPathShift h p)=spatialPathShift (h+r) p:=by
  ext u
  simp only [spatialPathShift,ContinuousMap.coe_mk,add_assoc]
  abel

theorem renewal_exitTime_zero_of_outside {n:ℕ}{Ω:Set (SpaceTime n)}
    (hΩ:IsOpen Ω){z:SpaceTime n}(hz:z∉Ω)(p:SpatialPath n)(hp:p 0=0):
    exitTime .forward Ω z p=0:=by
  apply le_antisymm _ zero_le
  exact (exitTime_le_iff_hit hΩ z p 0).2
    ⟨0,le_rfl,by rw [hitTimes,mem_setOf_eq,trajectory_zero _ _ _ hp];exact hz⟩

/-- Genuine first-exit frame for all spatial starting points,
including z already outside the open domain. At a genuine time
zero exit the future path is the original independent Wiener
path, with the deterministic stopped state. -/
theorem renewal_static_frame_all_start {n:ℕ}{Ω:Set (SpaceTime n)}
    (hΩ:IsOpen Ω)(hNonempty:Ωᶜ.Nonempty)(z:SpaceTime n):
    let P:=wienerMeasure n
    let T (p:SpatialPath n):=(exitTime .forward Ω z p).toNNReal
    let R:=P.restrict (finiteExitSet .forward Ω z)
    Measure.map (fun p=>actualFrame z.1 p (T p)) R=
      (Measure.map (fun p=>actualState z.1 p (T p)) R).prod P:=by
  intro P T R
  by_cases hz:z∈Ω
  · exact actual_stopped_full_frame_finite_law (wienerLaw_actual n) hΩ hNonempty hz z.1
  · have hZero:=wiener_zero_ae (wienerLaw_actual n)
    have hExit:∀ᵐ p ∂P,exitTime .forward Ω z p=0:=
      hZero.mono (fun p hp=>renewal_exitTime_zero_of_outside hΩ hz p hp)
    have hR:R=P:=by
      apply Measure.restrict_eq_self_of_ae_mem
      filter_upwards [hExit] with p hp
      change exitTime .forward Ω z p≠⊤
      rw [hp]
      exact ENNReal.zero_ne_top
    rw [hR]
    let s₀:StopState n:=(0,z.1)
    have hF:(fun p:SpatialPath n=>actualFrame z.1 p (T p))=ᵐ[P]
        (fun p=>(s₀,p)):=by
      filter_upwards [hZero,hExit] with p hp htp
      have hT:T p=0:=by simp [T,htp]
      rw [hT,actualFrame,renewal_shift_zero_of_start p hp]
      have hS:actualState z.1 p 0=s₀:=by simp [actualState,s₀,physicalPos,hp]
      rw [hS]
    have hV:(fun p:SpatialPath n=>actualState z.1 p (T p))=ᵐ[P]
        (fun _=>s₀):=by
      filter_upwards [hF] with p hp
      exact congrArg Prod.fst hp
    rw [Measure.map_congr hF,Measure.map_congr hV]
    ext A hA
    have hM:Measurable (fun p:SpatialPath n=>(s₀,p)):=
      measurable_const.prodMk measurable_id
    rw [Measure.map_apply hM hA,Measure.prod_apply hA,
      lintegral_map (measurable_measure_prodMk_left hA) measurable_const]
    simp

/-- A full actual finite first-exit Markov frame remains a product
after restricting by an arbitrary measurable event of the stopped
time/position, and mapping the stopped state. This is the exact
conditional law of the *selected* next release and its future,
not an independence assumption after path selection. -/
theorem renewal_static_frame_selected {n:ℕ}{Ω:Set (SpaceTime n)}
    (hΩ:IsOpen Ω)(hNonempty:Ωᶜ.Nonempty)(z:SpaceTime n)
    {S:Type*}[MeasurableSpace S]
    (f:StopState n→S)(hf:Measurable f){B:Set (StopState n)}(hB:MeasurableSet B):
    let P:=wienerMeasure n
    let T (p:SpatialPath n):=(exitTime .forward Ω z p).toNNReal
    let V (p:SpatialPath n):=actualState z.1 p (T p)
    let U (p:SpatialPath n):=actualFrame z.1 p (T p)
    let R:=P.restrict ((finiteExitSet .forward Ω z)∩V ⁻¹' B)
    Measure.map (fun p=>(f (V p),(U p).2)) R=
      (Measure.map (fun p=>f (V p)) R).prod P:=by
  intro P T V U R
  let A:=finiteExitSet .forward Ω z
  let M:=P.restrict A
  have hT:Measurable T:=exitNNReal_measurable hΩ z
  have hV:Measurable V:=(actualState_joint_continuous z.1).measurable.comp (measurable_id.prodMk hT)
  have hU:Measurable U:=(actualFrame_joint_continuous z.1).measurable.comp (measurable_id.prodMk hT)
  have hA:MeasurableSet A:=finiteExitSet_measurable hΩ z
  have hR:R=M.restrict (V ⁻¹' B):=by
    unfold R M A
    rw [Measure.restrict_restrict (hV hB),inter_comm]
  have hLaw:Measure.map U M=(Measure.map V M).prod P:=
    renewal_static_frame_all_start hΩ hNonempty z
  have hMark:Measure.map U R=(Measure.map V R).prod P:=by
    have he:U ⁻¹' (B×ˢ univ)=V ⁻¹' B:=by ext p;simp [U,V,actualFrame]
    calc
      _=(Measure.map U M).restrict (B×ˢ univ):=by
        rw [Measure.restrict_map hU (hB.prod MeasurableSet.univ),he,hR]
      _=((Measure.map V M).restrict B).prod P:=by
        rw [hLaw,←Measure.restrict_prod_eq_prod_univ]
      _=_:=by rw [Measure.restrict_map hV hB,hR]
  let G:StopFrame n→S×SpatialPath n:=Prod.map f id
  have hG:Measurable G:=hf.prodMap measurable_id
  change Measure.map (G∘U) R=(Measure.map (f∘V) R).prod P
  rw [←Measure.map_map hG hU,hMark,←Measure.map_prod_map _ _ hf measurable_id,
    Measure.map_id,Measure.map_map hf hV]

end Caloric.Actual
