import R193.ActualFullBodyGeometry

/-! The manuscript's Theorem 1.1 stated directly for actual classes,
including the joint Banach-target least constants (scalar witnesses
are members of those classes). Upper bounds are universe-polymorphic. -/
namespace R193.Actual
open Set MeasureTheory
open scoped ENNReal
noncomputable section

def UniformLogConcaveBanachBound (k : ℕ) (r C : ℝ) : Prop :=
  ∀ (n : ℕ) (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V],
    ∀ (μ : Measure (RealCoords n)), IsProbabilityMeasure μ → LogConcaveMeasure μ →
    ∀ P : VectorPolynomial n V, vpDegreeLE P k → ∀ u>0,
    Integrable (fun x=>(vpSize P x)^r) μ → 0<momentNorm μ (vpSize P) r →
    μ.real {x | vpSize P x≤u} ≤ C*(u/momentNorm μ (vpSize P) r)^(1/(k:ℝ))

def UniformBodyBanachBound (n k : ℕ) (r C : ℝ) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V],
    ∀ K : Set (RealCoords n), IsConvexBody K →
    ∀ P : VectorPolynomial n V, vpDegreeLE P k → ∀ u>0,
    Integrable (fun x=>(vpSize P x)^r) (normalizedVolume K) →
    0<momentNorm (normalizedVolume K) (vpSize P) r →
    (normalizedVolume K).real {x | vpSize P x≤u} ≤
      C*(u/momentNorm (normalizedVolume K) (vpSize P) r)^(1/(k:ℝ))

theorem actual_logConcave_Banach_isLeast {k : ℕ} (hk : 1≤k) {r : ℝ} (hr : 0<r) :
    IsLeast {C : ℝ | UniformLogConcaveBanachBound k r C} (C_kr k r (expMoment ((k:ℝ)*r))) := by
  constructor
  · intro n V _ _ _ μ hμ hlog P hP u hu hPi hN
    letI := hμ
    exact actual_logConcave_polynomial_upper_unconditional μ hlog P hk hP hr hu hPi hN
  · intro C hC
    apply actual_logconcave_least_constant hk hr
    intro n μ hμ hlog P hP u hu hPi hN
    exact hC n ℝ μ hμ hlog P hP u hu hPi hN

theorem actual_body_Banach_isLeast {n k : ℕ} (hn : 1≤n) (hk : 1≤k)
    {r : ℝ} (hr : 0<r) :
    IsLeast {C : ℝ | UniformBodyBanachBound n k r C} (C_kr k r (simplexMoment n ((k:ℝ)*r))) := by
  constructor
  · intro V _ _ _ K hK P hP u hu hPi hN
    exact actual_polynomial_body_upper_unconditional hn hK P hk hP hr hu hPi hN
  · intro C hC
    apply actual_fixed_dimension_least_constant hn hk hr
    intro K hK P hP u hu hPi hN
    exact hC ℝ K hK P hP u hu hPi hN

/-- The log-concave coefficient, including removal of the max at k=1
as stated in the abstract. -/
theorem actual_logConcave_constant_formula {k : ℕ} (hk : 1≤k) {r : ℝ} (hr : 0<r) :
    C_kr k r (expMoment ((k:ℝ)*r)) =
      (2:ℝ)^(2-1/(k:ℝ))*Real.Gamma (1+(k:ℝ)*r)^(1/((k:ℝ)*r)) := by
  by_cases h : k=1
  · subst k
    rw [C_kr_one]
    simp only [Nat.cast_one,one_mul,div_one,show (2:ℝ)-1=1 by norm_num,Real.rpow_one]
    rw [C_affine,max_eq_right (two_mul_expMoment_rpow_ge_one hr),expMoment]
  · rw [C_kr_of_ge_two (by omega),C_high,expMoment]

/-- Full original sharp-constant theorem in the scalar and joint
Banach-valued classes, both distributions. -/
theorem actual_theorem_1_1 {n k : ℕ} (hn : 1≤n) (hk : 1≤k) {r : ℝ} (hr : 0<r) :
    IsLeast {C : ℝ | UniformLogConcaveScalarBound k r C} (C_kr k r (expMoment ((k:ℝ)*r))) ∧
    IsLeast {C : ℝ | UniformLogConcaveBanachBound k r C} (C_kr k r (expMoment ((k:ℝ)*r))) ∧
    IsLeast {C : ℝ | UniformBodyScalarBound n k r C} (C_kr k r (simplexMoment n ((k:ℝ)*r))) ∧
    IsLeast {C : ℝ | UniformBodyBanachBound n k r C} (C_kr k r (simplexMoment n ((k:ℝ)*r))) :=
  ⟨actual_logConcave_polynomial_isLeast hk hr,actual_logConcave_Banach_isLeast hk hr,
    actual_fixed_dimension_isLeast_unconditional hn hk hr,actual_body_Banach_isLeast hn hk hr⟩

end
end R193.Actual
