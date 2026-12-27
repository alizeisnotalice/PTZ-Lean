import Caloric.ActualRenewalAcceptedBudget
import Caloric.ActualRenewalContactPast

/-! Literal first-run estimate in manuscript Lemma9, for arbitrary
finite incoming time/location measure supported on the true compact
contact set and independent newest accepted renewal clock. Actual
joint Brownian first-exit depends measurably on the whole clock;
actual release budget gives 3v times live-start mass; stationarity
and newest independence give exact 1/27. The integral contains the
true accepted-exit time of the single newest-level run on the
continuous path, not a formal abstract transition chain.
Source-only pending kernel. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 800000

/-- Genuine joint Borel accepted first-contact time as function of
the entire newest clock, initial time/location and continuous
Brownian path. Closed physical contact is projected over compact
finite time intervals. -/
theorem renewalAcceptedRunTime_joint_measurable {C:Set (Spatial 1)}(hC:IsClosed C):
    Measurable (fun v:RenewalPhase×RenewalReleaseSample=>renewalAcceptedRunTime C v.1 v.2):=by
  let W:=RenewalPhase×RenewalReleaseSample
  let τ:W→ℝ≥0∞:=fun v=>renewalAcceptedRunTime C v.1 v.2
  have hτ:∀v:W,τ v=exitTime .forward (renewalAcceptedDomain C v.1)
      (renewalStateST v.2.1) v.2.2:=fun _=>rfl
  apply measurable_of_Iic
  intro R
  by_cases hR:R=⊤
  · rw [hR,Iic_top,preimage_univ]
    exact MeasurableSet.univ
  · let I:=Icc (0:ℝ≥0) R.toNNReal
    letI:CompactSpace I:=isCompact_iff_compactSpace.mp (show IsCompact I from isCompact_Icc)
    let A:Set (W×I):={z|
      physicalPos z.1.2.1.2 z.2.val z.1.2.2∈C∧
        ¬renewalActualOpenAt (z.1.2.1.1+(z.2.val:ℝ)) z.1.1}
    have hpos:Continuous (fun z:W×I=>physicalPos z.1.2.1.2 z.2.val z.1.2.2):=by
      unfold physicalPos
      exact continuous_fst.snd.fst.snd.add
        ((continuous_eval.comp (continuous_fst.snd.snd.prodMk
          (continuous_subtype_val.comp continuous_snd))).const_smul (√(2:ℝ)))
    have hclock:Continuous (fun z:W×I=>(z.1.1,z.1.2.1.1+(z.2.val:ℝ))):=
      continuous_fst.fst.prodMk (continuous_fst.snd.fst.fst.add
        (NNReal.continuous_coe.comp (continuous_subtype_val.comp continuous_snd)))
    have hA:IsClosed A:=(hC.preimage hpos).inter
      (renewalActualOpenAt_joint_open.preimage hclock).isClosed_compl
    have he:τ ⁻¹' Iic R=Prod.fst '' A:=by
      ext v
      change τ v≤R↔v∈Prod.fst '' A
      rw [hτ v,←ENNReal.coe_toNNReal hR,exitTime_le_iff_hit
        (renewalAcceptedDomain_open hC v.1)]
      constructor
      · rintro ⟨u,hu,hHit⟩
        change ¬(physicalPos v.2.1.2 u v.2.2∉C∨
          renewalActualOpenAt (v.2.1.1+(u:ℝ)) v.1) at hHit
        push_neg at hHit
        exact ⟨(v,⟨u,zero_le,hu⟩),hHit,rfl⟩
      · rintro ⟨⟨v,u⟩,hA',rfl⟩
        refine ⟨u.val,u.property.2,?_⟩
        change ¬(physicalPos v.2.1.2 u.val v.2.2∉C∨
          renewalActualOpenAt (v.2.1.1+(u.val:ℝ)) v.1)
        exact fun h=>h.elim (fun h=>h hA'.1) hA'.2
    rw [he]
    exact (isClosedMap_fst_of_compactSpace _ hA).measurableSet

theorem renewalLiveRunDefect_joint_measurable {C:Set (Spatial 1)}(hC:IsClosed C)(v:ℝ):
    Measurable (fun z:RenewalPhase×RenewalReleaseSample=>renewalLiveRunDefect C z.1 v z.2):=by
  let A:Set (RenewalPhase×RenewalReleaseSample):={z|z.2.1∈renewalReleaseLive C z.1}
  have hA:MeasurableSet A:=
    (measurable_snd.fst.snd hC.measurableSet).inter
      ((measurable_snd.fst.fst.prodMk measurable_fst) renewalActualOpenAt_joint_measurable)
  let G:RenewalPhase×RenewalReleaseSample→ℝ≥0∞:=fun z=>
    ENNReal.ofReal (laplaceDefect (1/v) (renewalAcceptedRunTime C z.1 z.2))
  have hG:Measurable G:=ENNReal.measurable_ofReal.comp ((laplaceDefect_measurable _).comp
    (renewalAcceptedRunTime_joint_measurable hC))
  change Measurable (A.indicator G)
  exact hG.indicator hA

/-- Average newest-clock live mass ≤1/27 of the input mass, for
all genuine finite time/location measures. For inputs supported on
C it is equality, but the upper estimate suffices. -/
theorem renewal_average_live_mass {C:Set (Spatial 1)}(hC:IsClosed C)
    (μ:Measure RenewalReleaseState)[IsFiniteMeasure μ]:
    (∫⁻w,μ (renewalReleaseLive C w) ∂renewalClockMeasure)≤μ univ/27:=by
  let A:Set (RenewalReleaseState×RenewalPhase):={z|renewalActualOpenAt z.1.1 z.2}
  have hA:MeasurableSet A:=
    (measurable_fst.fst.prodMk measurable_snd) renewalActualOpenAt_joint_measurable
  let G:=A.indicator (fun _:RenewalReleaseState×RenewalPhase=>(1:ℝ≥0∞))
  have hG:Measurable G:=measurable_const.indicator hA
  have hOpen:=renewal_open_random_start_mass μ (Prod.fst:RenewalReleaseState→ℝ)
    measurable_fst (fun _=>1) measurable_const
  change (∫⁻z,G z∂μ.prod renewalClockMeasure)=_ at hOpen
  rw [lintegral_const,one_mul] at hOpen
  calc
    _≤∫⁻w,μ {s|renewalActualOpenAt s.1 w} ∂renewalClockMeasure:=
      lintegral_mono (fun w=>measure_mono (show renewalReleaseLive C w⊆{s:RenewalReleaseState|renewalActualOpenAt s.1 w} from fun _ hs=>hs.2))
    _=∫⁻w,∫⁻s,G (s,w)∂μ ∂renewalClockMeasure:=by
      apply lintegral_congr
      intro w
      have hw:MeasurableSet {s:RenewalReleaseState|renewalActualOpenAt s.1 w}:=
        (measurable_fst.prodMk measurable_const) renewalActualOpenAt_joint_measurable
      change μ {s|renewalActualOpenAt s.1 w}=
        ∫⁻s,{s|renewalActualOpenAt s.1 w}.indicator (fun _=>1) s∂μ
      rw [lintegral_indicator_const hw,one_mul]
    _=μ univ/27:=by rw [←lintegral_prod_symm' G hG,hOpen]

/-- The actual accepted-run cost integrated over the newest clock
is exactly its live-start cost whenever the incoming spatial
point belongs to C (otherwise only the live restriction is used).
A start already closed is admissible at time zero on genuine
Wiener paths. -/
theorem renewal_full_run_eq_live {C:Set (Spatial 1)}(hC:IsClosed C)
    (μ:Measure RenewalReleaseState)[IsFiniteMeasure μ]
    (hSupp:∀ᵐs∂μ,s.2∈C)(w:RenewalPhase)(v:ℝ):
    (∫⁻z,ENNReal.ofReal (laplaceDefect (1/v) (renewalAcceptedRunTime C w z))
      ∂μ.prod (wienerMeasure 1))=renewalAcceptedFunctional C w v μ:=by
  let P:=wienerMeasure 1
  let G:RenewalReleaseSample→ℝ≥0∞:=fun z=>ENNReal.ofReal
    (laplaceDefect (1/v) (renewalAcceptedRunTime C w z))
  have hG:Measurable G:=ENNReal.measurable_ofReal.comp ((laplaceDefect_measurable _).comp
    (renewalAcceptedRunTime_measurable hC w))
  unfold renewalAcceptedFunctional
  rw [lintegral_prod _ hG.aemeasurable,
    lintegral_prod _ (renewalLiveRunDefect_measurable hC w v).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hSupp] with s hs
  by_cases ho:renewalActualOpenAt s.1 w
  · have he:∀p:SpatialPath 1,renewalLiveRunDefect C w v (s,p)=G (s,p):=
      fun p=>indicator_of_mem (show (s,p)∈{z:RenewalReleaseSample|z.1∈renewalReleaseLive C w} from ⟨hs,ho⟩) _
    simp_rw [he]
  · have hLive:∀p:SpatialPath 1,renewalLiveRunDefect C w v (s,p)=0:=
      fun p=>indicator_of_notMem (show (s,p)∉{z:RenewalReleaseSample|z.1∈renewalReleaseLive C w} from fun h=>ho h.2) _
    simp_rw [hLive]
    rw [lintegral_zero]
    apply (lintegral_eq_zero_iff' (hG.comp (measurable_const.prodMk measurable_id)).aemeasurable).mpr
    filter_upwards [wiener_zero_ae (wienerLaw_actual 1)] with p hp
    change ENNReal.ofReal (laplaceDefect (1/v) (renewalAcceptedRunTime C w (s,p)))=0
    rw [renewalAcceptedRun_zero_if_closed hC hs ho hp,laplaceDefect_zero,ENNReal.ofReal_zero]

/-- EXACT source first-run discount budget in newest-level units:
v=λ_k/λ_ℓ, 0<v≤1, arbitrary singular incoming spatial law in C,
possibly non-probability finite mass. Newest clock has the actual
stationary accepted law and is independent of all incoming data.
The upper bound is 3v/27 times incoming mass. This is the
specific first edge required in Lemma9. Source-only until checked. -/
theorem renewalActualFirstRun_discount {C:Set (Spatial 1)}(hC:IsClosed C)
    (μ:Measure RenewalReleaseState)[IsFiniteMeasure μ]
    (hSupp:∀ᵐs∂μ,s.2∈C){v:ℝ}(hv:0<v)(hv1:v≤1):
    (∫⁻z,ENNReal.ofReal (laplaceDefect (1/v) (renewalAcceptedRunTime C z.1 z.2))
      ∂renewalClockMeasure.prod (μ.prod (wienerMeasure 1)))≤
        ENNReal.ofReal (3*v)*μ univ/27:=by
  let G:RenewalPhase×RenewalReleaseSample→ℝ≥0∞:=fun z=>
    ENNReal.ofReal (laplaceDefect (1/v) (renewalAcceptedRunTime C z.1 z.2))
  have hG:Measurable G:=ENNReal.measurable_ofReal.comp
    ((laplaceDefect_measurable _).comp (renewalAcceptedRunTime_joint_measurable hC))
  change (∫⁻z,G z∂renewalClockMeasure.prod (μ.prod (wienerMeasure 1)))≤_
  rw [lintegral_prod _ hG.aemeasurable]
  have he:∀w,(∫⁻z,G (w,z) ∂μ.prod (wienerMeasure 1))=renewalAcceptedFunctional C w v μ:=
    fun w=>renewal_full_run_eq_live hC μ hSupp w v
  simp_rw [he]
  calc
    _≤∫⁻w,ENNReal.ofReal (3*v)*μ (renewalReleaseLive C w) ∂renewalClockMeasure:=
      lintegral_mono (fun w=>renewalAcceptedFunctional_live_bound hC w hv hv1 μ)
    _=ENNReal.ofReal (3*v)*∫⁻w,μ (renewalReleaseLive C w) ∂renewalClockMeasure:=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _≤ENNReal.ofReal (3*v)*(μ univ/27):=mul_le_mul_right (renewal_average_live_mass hC μ) _
    _=_:=by rw [div_eq_mul_inv,div_eq_mul_inv,mul_assoc]

end Caloric.Actual
