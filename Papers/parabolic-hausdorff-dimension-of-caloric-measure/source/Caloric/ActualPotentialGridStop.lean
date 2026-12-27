import Caloric.ActualGridPotentialStep

/-! Genuine finite-grid optional stopping with vanishing aggregate
source defect, then pathwise capped first-exit convergence and DCT.
No assumed caloric martingale/Itô formula. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory ProbabilityTheory

theorem potentialPath_variable_measurable {n : ℕ} (μ : Measure (SpaceTime n))
    [IsFiniteMeasure μ] {s : ℝ} (hs : (n:ℝ)<s) {C : ℝ≥0∞} (hC : C≠∞)
    {R : ℝ} (hR : 0<R) (hG : uniformMassGrowth μ s C R)
    {T : SpatialPath n→ℝ≥0} (hT : Measurable T) :
    Measurable (fun p=>actualPotentialPath μ (T p) p) := by
  let A (p : SpatialPath n) := (physicalPos 0 (T p) p,(T p:ℝ))
  have hA : Measurable A := (physicalPos_variable_measurable _ hT).prodMk
    (NNReal.continuous_coe.measurable.comp hT)
  let F (z : Spatial n×ℝ) := actualPotentialReal μ (paraMake z)
  have hF : Measurable F := (actualPotential_continuous μ hs hC hR hG).measurable.comp continuous_paraMake.measurable
  change Measurable (F∘A)
  exact hF.comp hA

theorem potentialPath_time_continuous {n : ℕ} (μ : Measure (SpaceTime n))
    [IsFiniteMeasure μ] {s : ℝ} (hs : (n:ℝ)<s) {C : ℝ≥0∞} (hC : C≠∞)
    {R : ℝ} (hR : 0<R) (hG : uniformMassGrowth μ s C R) (p : SpatialPath n) :
    Continuous (fun t=>actualPotentialPath μ t p) := by
  let A (t : ℝ≥0) := (physicalPos 0 t p,(t:ℝ))
  have hA : Continuous A := by
    unfold A physicalPos
    exact (continuous_const.add (p.continuous.const_smul (√(2:ℝ)))).prodMk NNReal.continuous_coe
  let F (z : Spatial n×ℝ) := actualPotentialReal μ (paraMake z)
  have hF : Continuous F := (actualPotential_continuous μ hs hC hR hG).comp continuous_paraMake
  change Continuous (F∘A)
  exact hF.comp hA

/-- Actual optional-stopping identity at every finite horizon and
true first exit from a positive-distance interior. The finite-grid
errors go to zero; continuity and the actual capped-exit convergence
pass to the exact random time. -/
theorem actualPotential_inner_capped_stop {n : ℕ} {P : Measure (SpatialPath n)} (hP : WienerLaw P)
    (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ] {s : ℝ} (hs : (n:ℝ)<s)
    {C : ℝ≥0∞} (hC : C≠∞) {R : ℝ} (hR : 0<R) (hG : uniformMassGrowth μ s C R)
    {Ω K : Set (SpaceTime n)} (hΩC : Ωᶜ.Nonempty) (hK : K⊆Ωᶜ) (hμK : μ Kᶜ=0)
    {δ : ℝ} (hδ : 0<δ) {T : ℝ≥0} (hT : 0<T) :
    actualPotentialReal μ (originST n)=
      ∫ p : SpatialPath n,actualPotentialPath μ
        (cappedExitTime .forward (innerDistanceDomain Ω δ) (originST n) p T) p ∂P := by
  letI := hP.probability
  let D := innerDistanceDomain Ω δ
  have hD : IsOpen D := innerDistanceDomain_open Ω δ
  let A (N : ℕ) (p : SpatialPath n) := exitGridApprox .forward D (originST n) T N p
  let F (N : ℕ) (p : SpatialPath n) := actualPotentialPath μ (A N p) p
  let S (p : SpatialPath n) := cappedExitTime .forward D (originST n) p T
  let U (p : SpatialPath n) := actualPotentialPath μ (S p) p
  let U₀ := actualPotentialReal μ (originST n)
  obtain ⟨M,hM,hI⟩ := heatSource_integrable_uniform μ hs hC hR hG
  have hBound (p : SpatialPath n) (t : ℝ≥0) : ‖actualPotentialPath μ t p‖≤M := by
    have h := hI (paraMake (physicalPos (0:Spatial n) t p,(t:ℝ)))
    unfold actualPotentialPath
    rw [Real.norm_of_nonneg h.2.1]
    exact h.2.2
  have hInt (L : SpatialPath n→ℝ≥0) (hm : Measurable L) : Integrable (fun p=>actualPotentialPath μ (L p) p) P :=
    Integrable.of_bound (potentialPath_variable_measurable μ hs hC hR hG hm).aestronglyMeasurable M
      (ae_of_all _ fun p=>hBound p (L p))
  have hConv : Tendsto (fun N=>∫ p,F N p ∂P) atTop (𝓝 (∫ p,U p ∂P)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _=>M)
    · exact Eventually.of_forall (fun N=>(potentialPath_variable_measurable μ hs hC hR hG
        (exitGridApprox_measurable hD (originST n) T N)).aestronglyMeasurable)
    · exact Eventually.of_forall (fun N=>ae_of_all _ (fun p=>hBound p (A N p)))
    · exact integrable_const _
    · exact ae_of_all _ fun p=>(potentialPath_time_continuous μ hs hC hR hG p).continuousAt.tendsto.comp
        (exitGridApprox_tendsto_capped hT p)
  have h0 : (∫ p : SpatialPath n,actualPotentialPath μ 0 p ∂P)=U₀ := by
    have hAE : (fun p=>actualPotentialPath μ 0 p)=ᵐ[P] (fun _=>U₀) := by
      filter_upwards [wiener_zero_ae hP] with p hp
      simp [actualPotentialPath,physicalPos,hp,U₀,originST]
    rw [integral_congr_ae hAE,integral_const]
    simp
  let J (N j : ℕ) (p : SpatialPath n) :=
    (preExitEvent D (exitGridTime T N j)).indicator
      (fun p=>actualPotentialPath μ (exitGridTime T N j) p-
        actualPotentialPath μ (exitGridTime T N (j+1)) p) p
  have hJInt (N j : ℕ) : Integrable (J N j) P :=
    ((hInt _ measurable_const).sub (hInt _ measurable_const)).indicator
      (preExitEvent_measurable hD _)
  have hTel (N : ℕ) (p : SpatialPath n) :
      (∑ j∈Finset.range (N+1),J N j p)=actualPotentialPath μ 0 p-F N p := by
    let k := exitGridIndex .forward D (originST n) T N p
    have hk := exitGridIndex_le_cap .forward D (originST n) T N p
    have he := grid_telescope (fun j=>-actualPotentialPath μ (exitGridTime T N j) p) (N+1) k hk
    calc
      _=∑ j∈Finset.range (N+1),if j<k then
          -actualPotentialPath μ (exitGridTime T N (j+1)) p+
            actualPotentialPath μ (exitGridTime T N j) p else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        have hj' : j≤N := by have hh := Finset.mem_range.mp hj;omega
        have hbefore := exitGrid_before_index (c:=.forward) (Ω:=D) (z:=originST n) hT hj' p
        by_cases h:j<k
        · rw [if_pos h]
          have hm : p∈preExitEvent D (exitGridTime T N j) := hbefore.mp h
          unfold J
          rw [indicator_of_mem hm]
          ring
        · rw [if_neg h]
          have hm : p∉preExitEvent D (exitGridTime T N j) := fun hp=>h (hbefore.mpr hp)
          unfold J
          rw [indicator_of_notMem hm]
      _=actualPotentialPath μ 0 p-F N p := by
        have h' : (∑ j∈Finset.range (N+1),if j<k then
          -actualPotentialPath μ (exitGridTime T N (j+1)) p+
            actualPotentialPath μ (exitGridTime T N j) p else 0)=
            -actualPotentialPath μ (exitGridTime T N k) p-(-actualPotentialPath μ (exitGridTime T N 0) p) := by
          simpa only [sub_neg_eq_add] using he
        rw [h',exitGridTime_zero]
        unfold F A exitGridApprox k
        ring
  have hsum (N : ℕ) : (∑ j∈Finset.range (N+1),∫ p,J N j p ∂P)=U₀-∫ p,F N p ∂P := by
    rw [←integral_finsetSum _ (fun j _=>hJInt N j)]
    simp_rw [hTel]
    rw [integral_sub (hInt _ measurable_const) (hInt _ (exitGridApprox_measurable hD (originST n) T N)),h0]
  let B (N : ℕ) := ((N:ℝ)+1)*((heatTailConstant n*(√(gridStep T N:ℝ))^3/δ^(n+3))*(μ univ).toReal)
  have hsmall : ∀ᶠ N in atTop,√(gridStep T N:ℝ)<δ := by
    have h := (Real.continuous_sqrt.continuousAt : ContinuousAt Real.sqrt 0).tendsto.comp (gridStep_tendsto T)
    simpa using h.eventually_lt_const (by simpa using hδ)
  have hbound : ∀ᶠ N in atTop,0≤U₀-∫ p,F N p ∂P ∧ U₀-∫ p,F N p ∂P≤B N := by
    filter_upwards [hsmall] with N hsmallN
    have hh := gridStep_pos hT N
    have hsums (j : ℕ) : 0≤(∫ p,J N j p ∂P) ∧ (∫ p,J N j p ∂P)≤
        (heatTailConstant n*(√(gridStep T N:ℝ))^3/δ^(n+3))*(μ univ).toReal := by
      unfold J
      rw [integral_indicator (preExitEvent_measurable hD _),←gridTime_add_step]
      exact actualPotential_preExit_step hP μ hs hC hR hG hΩC hK hμK hδ (exitGridTime T N j) hh hsmallN
    rw [←hsum]
    constructor
    · exact Finset.sum_nonneg (fun j _=>(hsums j).1)
    · refine (Finset.sum_le_sum (fun j hj=>(hsums j).2)).trans_eq ?_
      simp [B,nsmul_eq_mul]
  have hB : Tendsto B atTop (𝓝 0) := by
    have hE : B=(fun N : ℕ=>((N:ℝ)+1)*(√(gridStep T N:ℝ))^3*
        (heatTailConstant n/δ^(n+3)*(μ univ).toReal)) := by
      funext N
      unfold B
      ring
    rw [hE]
    simpa using (gridStep_cubic_total_tendsto T).mul_const (heatTailConstant n/δ^(n+3)*(μ univ).toReal)
  have hDiff : Tendsto (fun N=>U₀-∫ p,F N p ∂P) atTop (𝓝 0) :=
    squeeze_zero' (hbound.mono fun _ h=>h.1) (hbound.mono fun _ h=>h.2) hB
  have hh := tendsto_nhds_unique (tendsto_const_nhds.sub hConv) hDiff
  exact sub_eq_zero.mp hh

end Caloric.Actual
