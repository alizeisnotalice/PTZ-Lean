import Caloric.ActualRenewalForeignRun
import Caloric.ActualGeometricSubkernel

/-! Actual summed foreign-mismatch event along the isolated process.
First residual is retained rather than bounded by one; later selected
release costs are summed using genuine next-state subkernel decay. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BigOperators
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 750000

def renewalForeignRunMass (A F:Set (Spatial 1))(w:RenewalPhase)(μ:Measure RenewalReleaseState):ℝ≥0∞:=
  ∫⁻z,renewalForeignRunBad A F w z∂(μ.prod (wienerMeasure 1))

def renewalForeignStateLegBound (A:Set (Spatial 1))(w:RenewalPhase)(G:ℝ)(s:RenewalReleaseState):ℝ≥0∞:=
  (renewalReleaseLive A w).indicator (fun s=>ENNReal.ofReal (2*√((renewalStateResidual w s):ℝ)/(√π*G))) s

lemma renewalForeignStateLegBound_measurable {A:Set (Spatial 1)}(hA:IsClosed A)(w:RenewalPhase)(G:ℝ):
    Measurable (renewalForeignStateLegBound A w G):=by
  apply Measurable.indicator _ (renewalReleaseLive_measurable hA w)
  exact ENNReal.measurable_ofReal.comp ((measurable_const.mul
    (Real.continuous_sqrt.measurable.comp (NNReal.continuous_coe.measurable.comp (renewalStateResidual_measurable w)))).div_const _)

lemma renewalForeignStateLegBound_uniform {A:Set (Spatial 1)}(w:RenewalPhase){G:ℝ}(hG:0<G)(s:RenewalReleaseState):
    renewalForeignStateLegBound A w G s≤ENNReal.ofReal (2/(√π*G)):=by
  classical
  unfold renewalForeignStateLegBound
  by_cases hs:s∈renewalReleaseLive A w
  · rw [indicator_of_mem hs]
    apply ENNReal.ofReal_le_ofReal
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h:= (renewalStateResidual_pos_le_one hs).2
    have H:((renewalStateResidual w s):ℝ)≤1:=by exact_mod_cast h
    have hR:√((renewalStateResidual w s):ℝ)≤1:=by simpa using sqrt_le_sqrt H
    linarith
  · rw [indicator_of_notMem hs];exact zero_le

lemma renewalForeignRunMass_le_mass (A F:Set (Spatial 1))(w:RenewalPhase)(μ:Measure RenewalReleaseState):
    renewalForeignRunMass A F w μ≤μ univ:=by
  unfold renewalForeignRunMass
  calc
    _≤∫⁻_z:RenewalReleaseSample,1∂(μ.prod (wienerMeasure 1)):=lintegral_mono (renewalForeignRunBad_le_one A F w)
    _=μ univ:=by rw [lintegral_const,one_mul,←univ_prod_univ,Measure.prod_prod,
      show (wienerMeasure 1) univ=1 from measure_univ,mul_one]

lemma renewalForeignLegMass_bound {A F:Set (Spatial 1)}(hA:IsClosed A)(hF:IsClosed F)
    (w:RenewalPhase){G:ℝ}(hG:0<G)(hSep:∀x∈A,∀u∈F,G≤|u 0-x 0|)(s:RenewalReleaseState):
    (∫⁻p,renewalForeignLegBad A F w (s,p)∂wienerMeasure 1)≤renewalForeignStateLegBound A w G s:=by
  classical
  let P:=wienerMeasure 1
  by_cases hs:s∈renewalReleaseLive A w
  · let T₁(p:SpatialPath 1):ℝ≥0∞:=renewalStateStaticReturn (A∪F) w (s,p)
    let T₂(p:SpatialPath 1):ℝ≥0∞:=renewalStateStaticReturn A w (s,p)
    have hT₁:Measurable T₁:=(renewalStateStaticReturn_measurable (hA.union hF) w).comp (measurable_const.prodMk measurable_id)
    have hT₂:Measurable T₂:=(renewalStateStaticReturn_measurable hA w).comp (measurable_const.prodMk measurable_id)
    have hM:MeasurableSet {p:SpatialPath 1|T₁ p<T₂ p}:=measurableSet_lt hT₁ hT₂
    have hEq:(fun p:SpatialPath 1=>renewalForeignLegBad A F w (s,p))=
        {p|renewalStateStaticReturn (A∪F) w (s,p)<renewalStateStaticReturn A w (s,p)}.indicator (fun _=>1):=by
      funext p
      unfold renewalForeignLegBad
      by_cases hp:renewalStateStaticReturn (A∪F) w (s,p)<renewalStateStaticReturn A w (s,p)
      · rw [indicator_of_mem (show (s,p)∈{z|z.1∈renewalReleaseLive A w∧renewalStateStaticReturn (A∪F) w z<renewalStateStaticReturn A w z} from ⟨hs,hp⟩),
          indicator_of_mem hp]
      · rw [indicator_of_notMem (show (s,p)∉{z|z.1∈renewalReleaseLive A w∧renewalStateStaticReturn (A∪F) w z<renewalStateStaticReturn A w z} from fun h=>hp h.2),indicator_of_notMem hp]
    rw [hEq]
    change (∫⁻p,{p|T₁ p<T₂ p}.indicator (fun _=>1) p∂P)≤_
    rw [lintegral_indicator_const hM,one_mul,renewalForeignStateLegBound,indicator_of_mem hs]
    have hR:=renewalForeignLeg_probability hA hF hs.1 hG (hSep s.2 hs.1) (renewalStateResidual_pos_le_one hs).1
    exact hR
  · simp [renewalForeignLegBad,renewalForeignStateLegBound,hs]

/-- True one-step inequality using both the physically selected
continuation law and actual residual-dependent early-hit probability. -/
theorem renewalForeignRunMass_step {A F:Set (Spatial 1)}(hA:IsClosed A)(hF:IsClosed F)
    (w:RenewalPhase){G:ℝ}(hG:0<G)(hSep:∀x∈A,∀u∈F,G≤|u 0-x 0|)(μ:Measure RenewalReleaseState):
    renewalForeignRunMass A F w μ≤(∫⁻s,renewalForeignStateLegBound A w G s∂μ)+
      renewalForeignRunMass A F w (μ.bind (renewalCompactReleaseKernel A hA w)):=by
  let P:=wienerMeasure 1
  let K:=renewalCompactReleaseKernel A hA w
  let B:=renewalForeignRunBad A F w
  let L:=renewalForeignLegBad A F w
  let R:=renewalStateFutureFrame A w
  let E:=renewalStateContinue A w
  have hB:=renewalForeignRunBad_measurable hA hF w
  have hL:=renewalForeignLegBad_measurable hA hF w
  have hE:=renewalStateContinue_measurable hA w
  have hR:=renewalStateFutureFrame_measurable hA w
  have hMap:Measure.map R ((μ.prod P).restrict E)=(μ.bind K).prod P:=
    actual_state_future_bind μ P K (Kernel.measurable K) R hR hE
      (fun s=>renewalCompactReleaseFrame_law hA w s)
  have hNext:(∫⁻z,E.indicator (B∘R) z∂μ.prod P)=renewalForeignRunMass A F w (μ.bind K):=by
    unfold renewalForeignRunMass
    rw [lintegral_indicator hE]
    change (∫⁻z,B (R z)∂(μ.prod P).restrict E)=∫⁻z,B z∂(μ.bind K).prod P
    rw [←lintegral_map hB hR,hMap]
  unfold renewalForeignRunMass
  change (∫⁻z,B z∂μ.prod P)≤(∫⁻s,renewalForeignStateLegBound A w G s∂μ)+renewalForeignRunMass A F w (μ.bind K)
  calc
    _≤∫⁻z,L z+E.indicator (B∘R) z∂μ.prod P:=lintegral_mono (renewal_foreign_run_bad_split hA hF w)
    _=(∫⁻z,L z∂μ.prod P)+(∫⁻z,E.indicator (B∘R) z∂μ.prod P):=lintegral_add_left hL _
    _≤_:=by
      rw [hNext,lintegral_prod _ hL.aemeasurable]
      exact add_le_add (lintegral_mono (renewalForeignLegMass_bound hA hF w hG hSep)) le_rfl

lemma renewalForeignRunMass_iterate {A F:Set (Spatial 1)}(hA:IsClosed A)(hF:IsClosed F)
    (w:RenewalPhase){G:ℝ}(hG:0<G)(hSep:∀x∈A,∀u∈F,G≤|u 0-x 0|)(μ:Measure RenewalReleaseState):
    ∀n:ℕ,renewalForeignRunMass A F w μ≤
      (∑j∈Finset.range n,∫⁻s,renewalForeignStateLegBound A w G s∂iterateSubkernel (renewalCompactReleaseKernel A hA w) μ j)+
      renewalForeignRunMass A F w (iterateSubkernel (renewalCompactReleaseKernel A hA w) μ n):=by
  intro n
  induction n with
  | zero=>simp [iterateSubkernel_zero]
  | succ n ih=>
    rw [Finset.sum_range_succ,add_assoc,iterateSubkernel_succ]
    exact ih.trans (add_le_add le_rfl (renewalForeignRunMass_step hA hF w hG hSep _))

/-- Infinite reference-chain sum, with the genuine initial cost
still separated. All later reference release mass is ≤1/6 of its
initial open mass. -/
theorem renewalForeignRunMass_geometric {A F:Set (Spatial 1)}(hA:IsClosed A)(hF:IsClosed F)
    (w:RenewalPhase){G:ℝ}(hG:0<G)(hSep:∀x∈A,∀u∈F,G≤|u 0-x 0|)
    (μ:Measure RenewalReleaseState)[IsFiniteMeasure μ]:
    renewalForeignRunMass A F w μ≤(∫⁻s,renewalForeignStateLegBound A w G s∂μ)+
      ENNReal.ofReal (2/(√π*G))*((1:ℝ≥0∞)/6)*μ univ:=by
  let K:=renewalCompactReleaseKernel A hA w
  let M:=iterateSubkernel K μ
  let C:=ENNReal.ofReal (2/(√π*G))
  let L:=renewalForeignStateLegBound A w G
  let P:ℝ≥0∞:=(∫⁻s,L s∂μ)+C*((1:ℝ≥0∞)/6)*μ univ
  have hMass:∀s,K s univ≤1/7:=renewalCompactReleaseKernel_mass_bound hA w
  have hTail:∀n:ℕ,(M (n+1)) univ≤μ univ*(1/7:ℝ≥0∞)^(n+1):=
    fun n=>actual_subkernel_mass_decay K (Kernel.measurable K) μ hMass (n+1)
  have hGeo:(∑'n:ℕ,((1:ℝ≥0∞)/7)^(n+1))=1/6:=by
    simp_rw [pow_succ]
    rw [ENNReal.tsum_mul_right,ENNReal.tsum_geometric]
    calc
      _=(ENNReal.ofReal 1-ENNReal.ofReal (1/7:ℝ))⁻¹*ENNReal.ofReal (1/7:ℝ):=by norm_num [ENNReal.ofReal_div_of_pos]
      _=ENNReal.ofReal ((1-1/7:ℝ)⁻¹*(1/7:ℝ)):=by
        rw [←ENNReal.ofReal_sub _ (by norm_num),←ENNReal.ofReal_inv_of_pos (by norm_num),←ENNReal.ofReal_mul (by norm_num)]
      _=_:=by norm_num [ENNReal.ofReal_div_of_pos]
  have hSum:(∑'n:ℕ,∫⁻s,L s∂M (n+1))≤C*(1/6:ℝ≥0∞)*μ univ:=by
    calc
      _≤∑'n:ℕ,C*(μ univ*(1/7:ℝ≥0∞)^(n+1)):=by
        apply ENNReal.tsum_le_tsum;intro n
        exact ((lintegral_mono (renewalForeignStateLegBound_uniform w hG)).trans_eq (lintegral_const _)).trans
          (mul_le_mul_right (hTail n) _)
      _=_:=by simp_rw [←mul_assoc];rw [ENNReal.tsum_mul_left,hGeo];ac_rfl
  have hFinite:∀n:ℕ,renewalForeignRunMass A F w μ≤P+(M (n+1)) univ:=by
    intro n
    have h:=renewalForeignRunMass_iterate hA hF w hG hSep μ (n+1)
    apply h.trans (add_le_add _ (renewalForeignRunMass_le_mass A F w _))
    rw [Finset.sum_range_succ',iterateSubkernel_zero]
    rw [add_comm]
    change (∫⁻s,L s∂μ)+(∑k∈Finset.range n,∫⁻s,L s∂M (k+1))≤P
    exact add_le_add le_rfl ((ENNReal.sum_le_tsum _).trans hSum)
  have hLimit:=actual_subkernel_survival_zero K (Kernel.measurable K) μ (measure_lt_top _ _) (by norm_num) hMass
  have hT:Tendsto (fun n:ℕ=>P+(M (n+1)) univ) atTop (𝓝 P):=by
    have hh: Tendsto (fun n:ℕ=>(M (n+1)) univ) atTop (𝓝 0):=hLimit.comp (tendsto_add_atTop_nat 1)
    simpa only [add_zero] using tendsto_const_nhds.add hh
  exact ge_of_tendsto hT (Eventually.of_forall hFinite)

end Caloric.Actual
