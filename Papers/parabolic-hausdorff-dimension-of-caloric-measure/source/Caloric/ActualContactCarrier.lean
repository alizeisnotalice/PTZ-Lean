import Caloric.ActualPotentialContactZero
import Caloric.ActualDensityCarrier

/-! Actual positive compact contact carrier from the measure's upper
Hausdorff dimension. Both the density exception and G=0 are proved on
real first-exit boundary measure. This covers the first two
conclusions of published Lemma 1; spatial/time Taylor growth remains
separate. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory

theorem survivingHeatReal_joint_measurable {n : ℕ} {μ : Measure (SpaceTime n)} [SFinite μ] :
    Measurable (fun w : SpaceTime n=>survivingHeatReal μ (timeValue w.2) w.1) := by
  let F (p : Spatial n×ℝ) := exitConvolution μ p.2 p.1
  let g (w : SpaceTime n) := paraValue w
  have hF : Measurable F := exitConvolution_joint_measurable
  have hg : Measurable g := continuous_paraValue.measurable
  have hC : Measurable (fun w : SpaceTime n=>(F∘g) w) := hF.comp hg
  have hW : Measurable (fun w : SpaceTime n=>heatKernel w.1 (timeValue w.2)) :=
    heatKernel_measurable.comp (measurable_fst.prodMk (continuous_timeValue.measurable.comp measurable_snd))
  exact hW.sub (ENNReal.measurable_toReal.comp hC)

/-- Actual high-dimensional compact positive-mass contact set in
any Borel positive-time V. Its uniform upper s-ball bound belongs
to the *whole* exit measure, not only the restricted carrier. -/
theorem actual_contact_compact_zero {n : ℕ} {P : Measure (SpatialPath n)} (hP : WienerLaw P)
    {Ω : Set (SpaceTime n)} (hΩ : IsOpen Ω) (hΩC : Ωᶜ.Nonempty)
    (hz : originST n∈Ω) {V : Set (SpaceTime n)} (hV : MeasurableSet V)
    (hVTime : ∀ w∈V,0<timeValue w.2) {s : ℝ≥0} (hs : (n:ℝ)<(s:ℝ))
    (hd : (s:ℝ≥0∞)<upperMeasureDim ((caloricMeasure P .forward Ω (originST n)).restrict V)) :
    ∃ F : Set (SpaceTime n),∃ N : ℕ,
      F⊆V ∧ F⊆frontier Ω ∧ IsCompact F ∧ 0<caloricMeasure P .forward Ω (originST n) F ∧
      (∀ w∈F,∀ r : ℝ,0<r → r < 1/((N:ℝ)+1) →
        caloricMeasure P .forward Ω (originST n) (ball w r)≤
          ((N:ℝ≥0∞)+1)*ENNReal.ofReal (r^(s:ℝ))) ∧
      (∀ w∈F,survivingHeatReal (elapsedExitMeasure P .forward Ω (originST n)) (timeValue w.2) w.1=0) := by
  letI := hP.probability
  letI : LocallyCompactSpace (SpaceTime n) := (paraHomeomorph n).symm.isOpenEmbedding.locallyCompactSpace
  let μ := caloricMeasure P .forward Ω (originST n)
  letI : IsFiniteMeasure μ := by unfold μ caloricMeasure;infer_instance
  have hFR : μ (frontier Ω)ᶜ=0 := caloricMeasure_frontier_full hP hΩ hz
  have hFront : ∀ᵐ w ∂μ,w∈frontier Ω := ae_iff.mpr hFR
  let U := frontier Ω∩V
  have hU : MeasurableSet U := isClosed_frontier.measurableSet.inter hV
  have he : μ.restrict U=μ.restrict V := by
    have h := Measure.restrict_eq_self_of_ae_mem (ae_restrict_of_ae (s:=V) hFront)
    rw [Measure.restrict_restrict isClosed_frontier.measurableSet] at h
    exact h
  have hd' : (s:ℝ≥0∞)<upperMeasureDim (μ.restrict U) := by rw [he];exact hd
  have hs' : 0<s := by exact_mod_cast (show 0<(s:ℝ) from (Nat.cast_nonneg n).trans_lt hs)
  obtain ⟨K,N,hKU,hK,hKm,hmass⟩ := positive_compact_density_carrier μ hU hs' hd'
  let ν := μ.restrict K
  letI : IsFiniteMeasure ν := inferInstance
  let R : ℝ := 1/((N:ℝ)+1)/4
  have hR : 0<R := by unfold R;positivity
  let C := ((N:ℝ≥0∞)+1)*ENNReal.ofReal ((2:ℝ)^(s:ℝ))
  have hC : C≠∞ := by unfold C;finiteness
  have hG : uniformMassGrowth ν (s:ℝ) C R := by
    intro w r hr hrr
    have hr' : 2*r<1/((N:ℝ)+1) := by unfold R at hrr;linarith [show 0<1/((N:ℝ)+1) by positivity]
    exact restricted_all_center_growth μ K ((N:ℝ≥0∞)+1) (by exact_mod_cast hs') hmass w hr hr'
  have hνK : ν Kᶜ=0 := by
    unfold ν
    rw [Measure.restrict_apply hK.isClosed.measurableSet.compl,compl_inter_self,measure_empty]
  have hKsub : K⊆Ωᶜ := by
    intro w hw
    have hw' := (hKU hw).1
    rw [frontier,hΩ.interior_eq] at hw'
    exact hw'.2
  have hPos : ν {w | timeValue w.2≤0}=0 := by
    unfold ν
    have hm : MeasurableSet {w : SpaceTime n | timeValue w.2≤0} := measurableSet_le (continuous_timeValue.measurable.comp measurable_snd) measurable_const
    rw [Measure.restrict_apply hm]
    have hE : {w : SpaceTime n | timeValue w.2≤0}∩K=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact hw.1.not_gt (hVTime w (hKU hw.2).2)
    rw [hE,measure_empty]
  have hKN : K.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn,measure_empty] at hKm
    exact (lt_irrefl _ hKm)
  obtain ⟨w,hw,hmax⟩ := hK.exists_isMaxOn hKN (continuous_timeValue.comp continuous_snd).continuousOn
  let T : ℝ≥0 := ⟨max 1 (timeValue w.2),zero_le_one.trans (le_max_left _ _)⟩
  have hT : 0<T := by change 0<max 1 (timeValue w.2);exact zero_lt_one.trans_le (le_max_left _ _)
  have hTime : ν {v | (T:ℝ)<timeValue v.2}=0 := by
    unfold ν
    have hm : MeasurableSet {v : SpaceTime n | (T:ℝ)<timeValue v.2} := measurableSet_lt measurable_const (continuous_timeValue.measurable.comp measurable_snd)
    rw [Measure.restrict_apply hm]
    have he : {v : SpaceTime n | (T:ℝ)<timeValue v.2}∩K=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro v hv
      have hh : timeValue v.2 ≤ timeValue w.2 := hmax hv.2
      exact hv.1.not_ge (hh.trans (le_max_right _ _))
    rw [he,measure_empty]
  have hZero := actual_survivingHeat_contact_zero_ae hP ν hs hC hR hG hΩ hΩC hz hKsub hνK hPos hT hTime
  let G (w : SpaceTime n) := survivingHeatReal (elapsedExitMeasure P .forward Ω (originST n)) (timeValue w.2) w.1
  have hGm : Measurable G := by
    letI : IsFiniteMeasure (elapsedExitMeasure P .forward Ω (originST n)) := by unfold elapsedExitMeasure;infer_instance
    exact survivingHeatReal_joint_measurable
  let A := K∩{w | G w=0}
  have hA : MeasurableSet A := hK.isClosed.measurableSet.inter (measurableSet_eq_fun hGm measurable_const)
  have hνA : ∀ᵐ w ∂ν,w∈A := by
    have hK' : ∀ᵐ w ∂ν,w∈K := ae_iff.mpr hνK
    filter_upwards [hK',hZero] with w hw hg
    exact ⟨hw,hg⟩
  have hνmass : ν A=ν univ := by
    have h := congrArg (fun m : Measure (SpaceTime n)=>m univ) (Measure.restrict_eq_self_of_ae_mem hνA)
    simpa [Measure.restrict_apply MeasurableSet.univ] using h
  have hmA : 0<μ A := by
    have h₁ : ν A=μ A := by
      rw [show ν=μ.restrict K from rfl,Measure.restrict_apply hA,inter_eq_left.mpr inter_subset_left]
    have h₂ : ν univ=μ K := by simp [ν,Measure.restrict_apply MeasurableSet.univ]
    rw [←h₁,hνmass,h₂]
    exact hKm
  obtain ⟨F,hFA,hF,hFmass⟩ := hA.exists_lt_isCompact_of_ne_top (measure_ne_top μ A) hmA
  refine ⟨F,N,hFA.trans (inter_subset_left.trans (hKU.trans inter_subset_right)),
    hFA.trans (inter_subset_left.trans (hKU.trans inter_subset_left)),hF,hFmass,?_,?_⟩
  · intro w hFw r hr hr'
    exact hmass w (hFA hFw).1 r hr hr'
  · intro w hw
    exact (hFA hw).2

end Caloric.Actual
