import Caloric.ActualSmoothHalfspace

/-! Uniform actual finite-scale source rate estimates directly from
the proved contact inequalities, a genuine positive-time cutoff,
and the finite mass of first-exit measure. The only geometric
cutoff conditions are explicit support/plateau and small excess
mass, to be obtained by compactness and regularity. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory

theorem actual_contact_rate_receiver {n : ℕ}
    {P : Measure (SpatialPath n)} (hP : WienerLaw P) {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hΩC : Ωᶜ.Nonempty) (hz : originST n∈Ω)
    {F U : Set (SpaceTime n)} (hF : MeasurableSet F) (hU : MeasurableSet U) (hFU : F⊆U)
    {s C₀ r₀ T η : ℝ} (hs₁ : ((n+1:ℕ):ℝ)<s) (hs₂ : s<((n+2:ℕ):ℝ))
    (hC₀ : 0<C₀) (hr₀ : 0<r₀) (hT : 0<T) (hη : 0≤η)
    (hSmall : ((elapsedExitMeasure P .forward Ω (originST n)) (U\F)).toReal≤η)
    (hMass : ∀ y∈F,∀ r : ℝ,0<r → r<r₀ →
      elapsedExitMeasure P .forward Ω (originST n) (ball y r)≤ENNReal.ofReal (C₀*r^s))
    (hGreen : ∀ y∈F,∀ r : ℝ,0<r → r<r₀ → ∀ w∈ball y r,
      actualG (elapsedExitMeasure P .forward Ω (originST n)) w≤C₀*r^(s-(n:ℝ)))
    {ψ : Spatial n×ℝ→ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hψrange : ∀ z,0≤ψ z ∧ ψ z≤1)
    (hψTime : ∀ z,ψ z≠0 → T≤z.2) :
    ∃ C V₀ : ℝ,1≤C ∧ 1≤V₀ ∧
    ∀ ε : ℝ,0<ε → ε≤1 → 2*ε<r₀ → ε^2≤T/2 →
    (∀ y∈F,∀ z,sourceKernel ε y z≠0 → ψ z=1) →
    (∀ y∉U,∀ z,sourceKernel ε y z≠0 → ψ z=0) →
    let μ:=elapsedExitMeasure P .forward Ω (originST n)
    let d:=((n+2:ℕ):ℝ)-s
    let α:=s-(n:ℝ)
    (μ F).toReal≤smoothMass μ ε ψ ∧ smoothMass μ ε ψ≤1 ∧
    smoothEntropy μ ε ψ≤(log C+d*log ε⁻¹)*(μ F).toReal+
      (log C+((n+2:ℕ):ℝ)*log ε⁻¹)*η ∧
    (α*log ε⁻¹-log C)*(μ F).toReal-log V₀*η≤smoothNegativeLogV μ ε ψ := by
  letI := hP.probability
  let μ := elapsedExitMeasure P .forward Ω (originST n)
  letI : IsFiniteMeasure μ := by unfold μ elapsedExitMeasure;infer_instance
  let d := ((n+2:ℕ):ℝ)-s
  let α := s-(n:ℝ)
  have hd : 0≤d := sub_nonneg.mpr hs₂.le
  have hα : 0<α := by unfold α;push_cast at hs₁;linarith
  have hα4 : α≤4 := by unfold α;push_cast at hs₂;linarith
  obtain ⟨K,hK,hKernel⟩ := actualMollifier_bound n
  let C := max 1 (max K (max (K*C₀*(2:ℝ)^s) (C₀*(2:ℝ)^α+1)))
  let V₀ := (4*π*(T/2))^(-(n:ℝ)/2)+1
  have hC : 1≤C := le_max_left _ _
  have hV₀ : 1≤V₀ := by unfold V₀;linarith [Real.rpow_nonneg (by positivity : 0≤4*π*(T/2)) (-(n:ℝ)/2)]
  refine ⟨C,V₀,hC,hV₀,?_⟩
  intro ε hε he1 heR heT hψF hψU
  have hG := ordinaryGreen_locallyIntegrable hP hΩ hΩC hz
  have hVpos := actualSmoothV_positive μ hε (fun z=>(ordinaryGreen_bounds hP hΩ hΩC hz z).1)
  have hVcont := (actualSmoothV_contDiff hε μ hG).continuous
  have hμ : (μ univ).toReal≤1 := by
    have h := ENNReal.toReal_mono ENNReal.one_ne_top (elapsedExitMeasure_univ_le_one hP hΩ .forward (originST n))
    simpa [μ] using h
  have hFglobal (z : Spatial n×ℝ) : actualSmoothF μ ε z≤C*ε^(-((n+2:ℕ):ℝ)) := by
    have h := actualSmoothF_global_bound μ hε hK (hKernel ε hε) z
    have hK' : K≤C := (le_max_left _ _).trans (le_max_right _ _)
    have hpow : (ε^(n+2))⁻¹=ε^(-((n+2:ℕ):ℝ)) := by rw [Real.rpow_neg hε.le,Real.rpow_natCast]
    rw [←hpow]
    exact h.trans ((mul_le_mul_of_nonneg_right hμ (by positivity)).trans
      (by rw [one_mul];exact mul_le_mul_of_nonneg_right hK' (by positivity)))
  have hFband (y : SpaceTime n) (hy : y∈F) (z : Spatial n×ℝ) (hker : sourceKernel ε y z≠0) :
      actualSmoothF μ ε z≤C*ε^(-d) := by
    have hdist := actualMollifier_source_support hε z y hker
    have h := actualSmoothF_contact_band μ hε hK hC₀ (hKernel ε hε) y z hdist
      (hMass y hy (2*ε) (by positivity) heR)
    have hC' : K*C₀*(2:ℝ)^s≤C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have he : -d=s-((n+2:ℕ):ℝ) := by unfold d;ring
    rw [he]
    exact h.trans (mul_le_mul_of_nonneg_right hC' (by positivity))
  have hVband (y : SpaceTime n) (hy : y∈F) (z : Spatial n×ℝ) (hker : sourceKernel ε y z≠0) :
      actualSmoothV μ ε z≤C*ε^α := by
    have hdist := actualMollifier_source_support hε z y hker
    have h := actualSmoothV_contact_band μ hε he1 hα hα4 hC₀.le hG y z hdist (by
      intro w hw
      by_cases ht:0<timeValue w.2
      · simpa [ordinaryGreen,paraValue,ht,actualG,paraMake] using hGreen y hy (2*ε) (by positivity) heR w hw
      · simp [ordinaryGreen,paraValue,ht]
        positivity)
    have hC' : C₀*(2:ℝ)^α+1≤C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    exact h.trans (mul_le_mul_of_nonneg_right hC' (by positivity))
  have hVglobal : ∀ z,ψ z≠0 → actualSmoothV μ ε z≤V₀ := by
    intro z hp
    exact actualSmoothV_positive_halfspace hP hΩ hΩC hz hε he1 hT heT z (hψTime z hp)
  have hM := actual_smooth_mass_bounds μ hε hψ hψc hψrange hF hψF
  have hH := actual_smooth_entropy_finite_bound μ hε he1 hd hC hη hψ hψc hψrange
    hF hU hFU hSmall hFband hFglobal hψU
  have hJ := actual_smooth_negative_logV_finite_bound μ hε he1 hα.le hC hV₀ hη
    hψ hψc hψrange hF hU hFU hSmall hVcont hVpos hVband hVglobal hψF hψU
  exact ⟨hM.1,hM.2.trans hμ,hH,hJ⟩

end Caloric.Actual
