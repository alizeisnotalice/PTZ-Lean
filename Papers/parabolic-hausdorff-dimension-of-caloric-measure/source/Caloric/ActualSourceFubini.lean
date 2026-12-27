import Caloric.ActualHeatWindow

/-! Genuine source integration identity for the literal Green
function, on positive-time compact tests. The source is the actual
first-exit finite measure, not an independently assigned density.
Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory InnerProductSpace
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory

theorem actual_heat_source_joint_integrable {n : ℕ} (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ]
    {q : Spatial n×ℝ→ℝ} (hq : Continuous q) (hqc : HasCompactSupport q) :
    Integrable (fun p : SpaceTime n×(Spatial n×ℝ)=>
      shiftedPhysicalHeat (paraValue p.1) p.2*q p.2) (μ.prod volume) := by
  obtain ⟨a,b,M,hM,hBound,hSupp⟩ := physical_heat_test_window hq hqc
  let F (p : SpaceTime n×(Spatial n×ℝ)) := shiftedPhysicalHeat (paraValue p.1) p.2*q p.2
  have hF : Measurable F := (shiftedPhysicalHeat_joint_measurable.comp
    ((continuous_paraValue.measurable.comp measurable_fst).prodMk measurable_snd)).mul
    (hq.measurable.comp measurable_snd)
  have hB : ENNReal.ofReal M*volume (Icc a b)≠∞ := by rw [Real.volume_Icc];finiteness
  refine ⟨hF.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hm : Measurable (fun p=>ENNReal.ofReal ‖F p‖) := ENNReal.measurable_ofReal.comp hF.norm
  change (∫⁻ p,ENNReal.ofReal ‖F p‖ ∂μ.prod volume)<∞
  rw [lintegral_prod _ hm.aemeasurable]
  have hbound : (∫⁻ y,∫⁻ z,ENNReal.ofReal ‖F (y,z)‖ ∂volume ∂μ)≤
      (ENNReal.ofReal M*volume (Icc a b))*μ univ := by
    calc
      _≤∫⁻ _ : SpaceTime n,ENNReal.ofReal M*volume (Icc a b) ∂μ :=
        lintegral_mono (fun y=>physical_heat_window_bound (paraValue y) hM q hq.measurable hBound hSupp)
      _=_ := by simp
  exact hbound.trans_lt (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top hB (measure_ne_top _ _)))

theorem actual_exitConvolution_test_fubini {n : ℕ}
    {P : Measure (SpatialPath n)} (hP : WienerLaw P) {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hΩC : Ωᶜ.Nonempty) (hz : originST n∈Ω)
    {q : Spatial n×ℝ→ℝ} (hq : Continuous q) (hqc : HasCompactSupport q)
    (hqt : ∀ z,z.2≤0 → q z=0) :
    let μ:=elapsedExitMeasure P .forward Ω (originST n)
    Integrable (fun z=>(exitConvolution μ z.2 z.1).toReal*q z) ∧
      (∫ z,(exitConvolution μ z.2 z.1).toReal*q z)=
        ∫ y,∫ z,shiftedPhysicalHeat (paraValue y) z*q z ∂volume ∂μ := by
  letI := hP.probability
  let μ := elapsedExitMeasure P .forward Ω (originST n)
  letI : IsFiniteMeasure μ := by unfold μ elapsedExitMeasure;infer_instance
  let F (p : SpaceTime n×(Spatial n×ℝ)) := shiftedPhysicalHeat (paraValue p.1) p.2*q p.2
  have hFi : Integrable F (μ.prod volume) := actual_heat_source_joint_integrable μ hq hqc
  have he (z : Spatial n×ℝ) : (∫ y,F (y,z) ∂μ)= (exitConvolution μ z.2 z.1).toReal*q z := by
    by_cases ht:0<z.2
    · let t : ℝ≥0 := ⟨z.2,ht.le⟩
      have hC : exitConvolution μ z.2 z.1≠∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (exitConvolution_le_heatWeight hP (c:=.forward) hΩ hΩC hz (t:=t) ht z.1)
      change (∫ y,pastHeat (paraMake z) y*q z ∂μ)=_
      rw [integral_mul_const,pastHeat_integral_eq_convolution μ (paraMake z) hC]
      rfl
    · have hqz := hqt z (le_of_not_gt ht)
      simp [F,hqz]
  have hfun : (fun z=>∫ y,F (y,z) ∂μ)=(fun z=>(exitConvolution μ z.2 z.1).toReal*q z) :=
    funext he
  have hI := hFi.integral_prod_right
  rw [hfun] at hI
  refine ⟨hI,?_⟩
  rw [←hfun,←integral_prod_symm F hFi,integral_prod F hFi]

theorem actual_G_test_subtraction {n : ℕ}
    {P : Measure (SpatialPath n)} (hP : WienerLaw P) {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hΩC : Ωᶜ.Nonempty) (hz : originST n∈Ω)
    {q : Spatial n×ℝ→ℝ} (hq : Continuous q) (hqc : HasCompactSupport q)
    (hqt : ∀ z,z.2≤0 → q z=0) :
    let μ:=elapsedExitMeasure P .forward Ω (originST n)
    Integrable (fun z=>actualG μ (paraMake z)*q z) ∧
      (∫ z,actualG μ (paraMake z)*q z)=
        (∫ z,shiftedPhysicalHeat (0,0) z*q z)-
        (∫ y,∫ z,shiftedPhysicalHeat (paraValue y) z*q z ∂volume ∂μ) := by
  let μ := elapsedExitMeasure P .forward Ω (originST n)
  have hW := physical_heat_compact_integrable ((0,0):Spatial n×ℝ) hq hqc
  have hC := actual_exitConvolution_test_fubini hP hΩ hΩC hz hq hqc hqt
  have he : (fun z=>actualG μ (paraMake z)*q z) =
      (fun z=>shiftedPhysicalHeat (0,0) z*q z - (exitConvolution μ z.2 z.1).toReal*q z) := by
    funext z
    simp [actualG,survivingHeatReal,paraMake,shiftedPhysicalHeat]
    ring
  change Integrable (fun z=>actualG μ (paraMake z)*q z) ∧
    (∫ z,actualG μ (paraMake z)*q z)=(∫ z,shiftedPhysicalHeat (0,0) z*q z)-
      (∫ y,∫ z,shiftedPhysicalHeat (paraValue y) z*q z ∂volume ∂μ)
  rw [he]
  refine ⟨hW.sub hC.1,?_⟩
  rw [integral_sub hW hC.1,hC.2]

end Caloric.Actual
