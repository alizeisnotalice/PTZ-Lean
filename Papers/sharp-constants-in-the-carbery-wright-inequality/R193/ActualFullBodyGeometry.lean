import R193.ActualFullPowerGeometry

/-! The actual fixed-dimensional part of the manuscript's Theorem 1.1.
Every positive integer dimension, true normalized convex-body volume,
all polynomial degrees and arbitrary real Banach-valued polynomials. -/
namespace R193.Actual
open Set MeasureTheory Filter Topology
open scoped ENNReal Pointwise
noncomputable section
set_option maxHeartbeats 6000000
universe v

theorem actual_FradeliziBodyBridge :
    FradeliziBodyBridge.{v} := by
  intro n E _ _ _ hn K hK P k hk hP u hu
  by_cases hn1 : n=1
  · subst n
    exact actual_body_one_simplex_bridge hK P hk hP hu
  have hn2 : 2≤n := by omega
  have hnr : 1<(n:ℝ) := by exact_mod_cast (show 1<n by omega)
  have hn0 : 0<(n:ℝ) := by linarith
  have hσ : 0<1/(n:ℝ) := by positivity
  have hσ1 : 1/(n:ℝ)<1 := (div_lt_one hn0).2 hnr
  intro t ht hmass d hd
  let μ := normalizedVolume K
  letI : IsProbabilityMeasure μ := normalizedVolume_probability hK
  letI : IsProbabilityMeasure (simplexLaw n) := simplexLaw_probability hn
  let F : Set (RealCoords n) := {z | vpSize P z≤u}
  have hclosed : IsClosed F := isClosed_le (vpEval_continuous P).norm continuous_const
  have hcompl : μ.real Fᶜ=(simplexLaw n).real (Ioi t) := by
    have H := measureReal_add_measureReal_compl (μ:=μ) hclosed.measurableSet
    have H' := measureReal_add_measureReal_compl (μ:=simplexLaw n) (s:=Iic t) measurableSet_Iic
    rw [compl_Iic,measureReal_univ_eq_one] at H'
    rw [measureReal_univ_eq_one,show μ.real F=(simplexLaw n).real (Iic t) from hmass] at H
    linarith
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top (simplexLaw n) _)).1
  change μ.real {x | u*(chebT k).eval d < vpSize P x}≤(simplexLaw n).real (Ioi ((1+d)*t/2))
  rcases eq_or_lt_of_le hd with rfl|hd
  · have heq : {z | u*(chebT k).eval 1 < vpSize P z}=Fᶜ := by ext z; simp [F,chebT_eval_one,not_le]
    rw [heq,hcompl,show (1+1)*t/2=t by ring]
  · have H := actual_powerConcave_polynomial_tail hσ hσ1 (normalizedVolume_powerConcave hn hK) hk hP hu.le hd
    have hH' : μ.real {x | u*(chebT k).eval d<vpSize P x}≤
      (max (1-(1+d)/2+(1+d)/2*(μ.real Fᶜ)^(1/(n:ℝ))) 0)^n := by
      have he : {x | u<vpSize P x}=Fᶜ := by ext x; simp [F,not_le]
      rw [he,positiveTailClock,show 1/(1/(n:ℝ))=(n:ℝ) by field_simp,Real.rpow_natCast] at H
      exact H
    calc
      μ.real {x | u*(chebT k).eval d < vpSize P x}≤
        (max (1-(1+d)/2+(1+d)/2*(μ.real Fᶜ)^(1/(n:ℝ))) 0)^n := hH'
      _=(simplexLaw n).real (Ioi ((1+d)*t/2)) := by
        rw [hcompl,simplexLaw_survival hn,simplexLaw_survival hn,
          simplexSurv_eq ht.le,simplexSurv_eq (by positivity),
          max_comm 0 (1-t/(n:ℝ)), max_comm 0 (1-(1+d)*t/2/(n:ℝ))]
        have hn0ne : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
        have hroot : ((max (1-t/(n:ℝ)) 0)^n)^(1/(n:ℝ))=max (1-t/(n:ℝ)) 0 := by
          rw [←Real.rpow_natCast,←Real.rpow_mul (le_max_right _ _),
            show (n:ℝ)*(1/(n:ℝ))=1 by field_simp,Real.rpow_one]
        rw [hroot]
        congr 1
        by_cases h : 0≤1-t/(n:ℝ)
        · rw [max_eq_left h]
          congr 1
          ring
        · rw [max_eq_right (le_of_not_ge h),mul_zero,add_zero,max_eq_right (by linarith)]
          symm
          apply max_eq_right
          have htn : 1≤t/(n:ℝ) := by linarith
          have hprod:=mul_le_mul_of_nonneg_left htn (show 0≤(1+d)/2 by positivity)
          rw [show (1+d)*t/2/(n:ℝ)=(1+d)/2*(t/(n:ℝ)) by ring]
          linarith

/-- Actual normalized convex-body upper inequality, with all geometric
inputs now proved in this project rather than imposed as premises. -/
theorem actual_polynomial_body_upper_unconditional
    {n : ℕ} (hn : 1≤n) {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set (RealCoords n)} (hK : IsConvexBody K)
    (P : VectorPolynomial n E) {k : ℕ} (hk : 1≤k) (hP : vpDegreeLE P k)
    {r u : ℝ} (hr : 0<r) (hu : 0<u)
    (hPi : Integrable (fun x => (vpSize P x)^r) (normalizedVolume K))
    (hN : 0<momentNorm (normalizedVolume K) (vpSize P) r) :
    (normalizedVolume K).real {x | vpSize P x≤u}≤
      C_kr k r (simplexMoment n ((k:ℝ)*r)) *
      (u/momentNorm (normalizedVolume K) (vpSize P) r)^(1/(k:ℝ)) :=
  actual_polynomial_body_upper actual_FradeliziBodyBridge hn hK P hk hP hr hu hPi hN

/-- True fixed-dimensional least constant, all original dimensions and
degrees. The necessity witness is an actual scalar polynomial on a body. -/
theorem actual_fixed_dimension_isLeast_unconditional {n k : ℕ}
    (hn : 1≤n) (hk : 1≤k) {r : ℝ} (hr : 0<r) :
    IsLeast {C : ℝ | UniformBodyScalarBound n k r C}
      (C_kr k r (simplexMoment n ((k:ℝ)*r))) :=
  actual_fixed_dimension_isLeast actual_FradeliziBodyBridge hn hk hr

end
end R193.Actual
