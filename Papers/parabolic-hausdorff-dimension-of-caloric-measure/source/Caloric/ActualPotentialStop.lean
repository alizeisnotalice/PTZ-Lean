import Caloric.ActualPotentialGridStop

/-! True first-exit stopping identity for the future potential,
obtained from interior exhaustion and finite-grid estimates. The
terminal horizon may be beyond all source times; paths surviving to
that horizon contribute exactly zero. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory ProbabilityTheory

theorem actualPotential_capped_stop {n : ℕ} {P : Measure (SpatialPath n)} (hP : WienerLaw P)
    (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ] {s : ℝ} (hs : (n:ℝ)<s)
    {C : ℝ≥0∞} (hC : C≠∞) {R : ℝ} (hR : 0<R) (hG : uniformMassGrowth μ s C R)
    {Ω K : Set (SpaceTime n)} (hΩ : IsOpen Ω) (hΩC : Ωᶜ.Nonempty)
    (hK : K⊆Ωᶜ) (hμK : μ Kᶜ=0) {T : ℝ≥0} (hT : 0<T) :
    actualPotentialReal μ (originST n)=
      ∫ p : SpatialPath n,actualPotentialPath μ (cappedExitTime .forward Ω (originST n) p T) p ∂P := by
  letI := hP.probability
  let D (j : ℕ) := innerDistanceDomain Ω (interiorScale j)
  let A (j : ℕ) (p : SpatialPath n) := cappedExitTime .forward (D j) (originST n) p T
  let S (p : SpatialPath n) := cappedExitTime .forward Ω (originST n) p T
  obtain ⟨M,hM,hI⟩ := heatSource_integrable_uniform μ hs hC hR hG
  have hBound (p : SpatialPath n) (t : ℝ≥0) : ‖actualPotentialPath μ t p‖≤M := by
    have h := hI (paraMake (physicalPos (0:Spatial n) t p,(t:ℝ)))
    unfold actualPotentialPath
    rw [Real.norm_of_nonneg h.2.1]
    exact h.2.2
  let F (j : ℕ) := ∫ p : SpatialPath n,actualPotentialPath μ (A j p) p ∂P
  have hConv : Tendsto F atTop (𝓝 (∫ p,actualPotentialPath μ (S p) p ∂P)) := by
    unfold F
    apply tendsto_integral_filter_of_dominated_convergence (fun _=>M)
    · exact Eventually.of_forall (fun j=>(potentialPath_variable_measurable μ hs hC hR hG
        (cappedExitTime_measurable (innerDistanceDomain_open Ω _) (originST n) T)).aestronglyMeasurable)
    · exact Eventually.of_forall (fun j=>ae_of_all _ fun p=>hBound p (A j p))
    · exact integrable_const _
    · exact ae_of_all _ fun p=>(potentialPath_time_continuous μ hs hC hR hG p).continuousAt.tendsto.comp
        (cappedExitTime_inner_tendsto hΩ hΩC (originST n) p T)
  have hEq : F=fun _=>actualPotentialReal μ (originST n) := by
    funext j
    exact (actualPotential_inner_capped_stop hP μ hs hC hR hG hΩC hK hμK (interiorScale_pos j) hT).symm
  rw [hEq] at hConv
  exact tendsto_nhds_unique tendsto_const_nhds hConv

/-- If no source is later than t₀, the actual future potential at
and beyond that time is zero even when the source has a time atom. -/
theorem actualPotential_zero_after {n : ℕ} (μ : Measure (SpaceTime n))
    {t0 : ℝ} (hTime : μ {w | t0<timeValue w.2}=0) (z : SpaceTime n)
    (hz : t0≤timeValue z.2) : actualPotentialReal μ z=0 := by
  have ha : ∀ᵐ w ∂μ,¬t0<timeValue w.2 := ae_iff.mpr (by simpa only [not_not] using hTime)
  have hE : heatSourceKernel z=ᵐ[μ] (fun _=>0) := by
    filter_upwards [ha] with w hw
    have hlag : ¬0<timeValue w.2-timeValue z.2 := by linarith [le_of_not_gt hw]
    simp [heatSourceKernel,heatKernel,hlag]
  unfold actualPotentialReal
  rw [integral_congr_ae hE,integral_zero]

/-- Actual potential stopping at the real caloric exit distribution;
finite horizon beyond all source times can be removed exactly.
This is the potential identity used for G=0 on the positive compact
carrier of Lemma 1 and for the packing construction's hit bound.
No optional-stopping premise remains. -/
theorem actualPotential_stop_exit {n : ℕ} {P : Measure (SpatialPath n)} (hP : WienerLaw P)
    (ν : Measure (SpaceTime n)) [IsFiniteMeasure ν] {s : ℝ} (hs : (n:ℝ)<s)
    {C : ℝ≥0∞} (hC : C≠∞) {R : ℝ} (hR : 0<R) (hG : uniformMassGrowth ν s C R)
    {Ω K : Set (SpaceTime n)} (hΩ : IsOpen Ω) (hΩC : Ωᶜ.Nonempty)
    (hK : K⊆Ωᶜ) (hνK : ν Kᶜ=0) {T : ℝ≥0} (hT : 0<T)
    (hTime : ν {w | (T:ℝ)<timeValue w.2}=0) :
    actualPotentialReal ν (originST n)=
      ∫ w,actualPotentialReal ν w ∂caloricMeasure P .forward Ω (originST n) := by
  letI := hP.probability
  let z := originST n
  let A := finiteExitSet .forward Ω z
  let F (p : SpatialPath n) := actualPotentialPath ν (cappedExitTime .forward Ω z p T) p
  let V (p : SpatialPath n) := actualPotentialReal ν (exitPoint .forward Ω z p)
  have h := actualPotential_capped_stop hP ν hs hC hR hG hΩ hΩC hK hνK hT
  change actualPotentialReal ν z=∫ p,F p ∂P at h
  rw [h]
  unfold caloricMeasure
  rw [integral_map (exitPoint_measurable hΩ z).aemeasurable
    (actualPotential_continuous ν hs hC hR hG).measurable.aestronglyMeasurable]
  change (∫ p,F p ∂P)=∫ p in A,V p ∂P
  rw [←integral_indicator (finiteExitSet_measurable hΩ z)]
  apply integral_congr_ae
  exact ae_of_all _ (fun p=>by
    by_cases hf:p∈A
    · rw [indicator_of_mem hf]
      by_cases he : exitTime .forward Ω z p≤(T:ℝ≥0∞)
      · have hc : cappedExitTime .forward Ω z p T=(exitTime .forward Ω z p).toNNReal := by
          unfold cappedExitTime
          rw [min_eq_left he]
        unfold F V
        rw [hc]
        unfold exitPoint actualPotentialPath
        exact congrArg (actualPotentialReal ν) (trajectory_origin_forward p _).symm
      · have hc : cappedExitTime .forward Ω z p T=T := by
          unfold cappedExitTime
          rw [min_eq_right (le_of_not_ge he),ENNReal.toNNReal_coe]
        have hτ : (T:ℝ)≤(exitTime .forward Ω z p).toReal := by
          exact (by simpa using ENNReal.toReal_mono hf (le_of_not_ge he))
        have hV : V p=0 := by
          unfold V exitPoint
          rw [trajectory_origin_forward]
          exact actualPotential_zero_after ν hTime _ (by simpa [paraMake,ENNReal.coe_toNNReal_eq_toReal] using hτ)
        unfold F actualPotentialPath
        rw [hc,hV]
        exact actualPotential_zero_after ν hTime _ (by simp [paraMake])
    · rw [indicator_of_notMem hf]
      have htop : exitTime .forward Ω z p=∞ := by
        by_contra! htop
        exact hf htop
      have hc : cappedExitTime .forward Ω z p T=T := by
        unfold cappedExitTime
        rw [htop,min_eq_right le_top,ENNReal.toNNReal_coe]
      unfold F actualPotentialPath
      rw [hc]
      exact actualPotential_zero_after ν hTime _ (by simp [paraMake]))

end Caloric.Actual
