import R193.ActualRemez1D

/-! Separate the actual geometric localization theorem (not yet formalized)
from the polynomial-specific transfer, which is proved in this module. -/
namespace R193.Actual
open Set MeasureTheory
open scoped ENNReal
noncomputable section

/-- Fradelizi's strict line-segment dilation.  All interval measures here
are genuine one-dimensional Lebesgue measures; nonzero direction required.
Parameter length ratio is (1+d)/2, not d. -/
def actualDilation {n : ℕ} (F : Set (RealCoords n)) (d : ℝ) : Set (RealCoords n) :=
  {z | ∃ (a b : RealCoords n) (l r x : ℝ), b≠0 ∧ l<r ∧ x∈Icc l r ∧ z=vpLine a b x ∧
    r-l < (1+d)/2 * volume.real (Icc l r∩(vpLine a b ⁻¹' F))}

/-- Polynomial-specific inclusion, with an actual line Remez proof rather
than an assumption that the polynomial already has the desired tail. -/
theorem actualDilation_subset {n k : ℕ} (hk : 0<k) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {P : VectorPolynomial n E}
    (hP : vpDegreeLE P k) {u d : ℝ} (hu : 0≤u) (hd : 1<d) :
    actualDilation {z | vpSize P z≤u} d ⊆ {z | vpSize P z≤u*(chebT k).eval d} := by
  rintro z ⟨a,b,l,r,x,hb,hlr,hx,rfl,hfrac⟩
  let t := (1+d)/2
  have ht : 1≤t := by dsimp [t]; linarith
  have ht0 : 0<t := by linarith
  have h := (div_le_iff₀ ht0).2 (by
    simpa [t,mul_comm] using hfrac.le :
    r-l≤volume.real (Icc l r∩{z | vpSize P (vpLine a b z)≤u})*t)
  have H := actual_Remez_vector_sublevel_line hk hP a b hlr ht hu hx h
  have he : 2*t-1=d := by dsimp [t]; ring
  simpa only [he,mem_setOf_eq] using H

/-- Remaining geometric input, exact closed-set log-concave specialization
of Fradelizi's Theorem 1.  It does not mention polynomials. -/
def LogConcaveClosedDilation : Prop :=
  ∀ (n : ℕ) (μ : Measure (RealCoords n)), IsProbabilityMeasure μ → LogConcaveMeasure μ →
    ∀ (F : Set (RealCoords n)), IsClosed F → ∀ d>1,
      μ.real (actualDilation F d)ᶜ ≤ (μ.real Fᶜ)^((1+d)/2)

/-- Remaining geometric input for normalized volume on a convex body.
This is the s=1/n version with the nonnegative truncation incorporated,
also covering the case that the dilation contains the full measure. -/
def BodyClosedDilation : Prop :=
  ∀ (n : ℕ), 1≤n → ∀ (K : Set (RealCoords n)), IsConvexBody K →
    ∀ (F : Set (RealCoords n)), IsClosed F → ∀ d>1,
    (normalizedVolume K).real (actualDilation F d)ᶜ ≤
      (max (1-(1+d)/2+(1+d)/2*((normalizedVolume K).real Fᶜ)^(1/(n:ℝ))) 0)^n

universe v

/-- Actual proof of the former R193 geometric exponential bridge from
the purely geometric dilation theorem, separating the only missing input. -/
theorem expBridge_of_closedDilation (hD : LogConcaveClosedDilation) :
    FradeliziExpBridge.{v} := by
  intro n E _ _ _ μ hμ hlog P k hk hP u hu t ht hmass d hd
  letI := hμ
  let F : Set (RealCoords n) := {z | vpSize P z≤u}
  have hclosed : IsClosed F := isClosed_le (vpEval_continuous P).norm continuous_const
  have hcompl : μ.real Fᶜ=exponentialLaw.real (Ioi t) := by
    have H := measureReal_add_measureReal_compl (μ:=μ) hclosed.measurableSet
    have H' := measureReal_add_measureReal_compl (μ:=exponentialLaw) (s:=Iic t) measurableSet_Iic
    rw [compl_Iic,measureReal_univ_eq_one] at H'
    rw [measureReal_univ_eq_one,show μ.real F=exponentialLaw.real (Iic t) from hmass] at H
    linarith
  apply (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top exponentialLaw _)).1
  change μ.real {x | u*(chebT k).eval d < vpSize P x}≤exponentialLaw.real (Ioi ((1+d)*t/2))
  rcases eq_or_lt_of_le hd with rfl|hd
  · have heq : {z | u*(chebT k).eval 1 < vpSize P z}=Fᶜ := by ext z; simp [F,chebT_eval_one,not_le]
    rw [heq,hcompl,show (1+1)*t/2=t by ring]
  · have hinc : {x | u*(chebT k).eval d < vpSize P x} ⊆ (actualDilation F d)ᶜ := by
      intro x hx hx'
      exact not_le_of_gt (show u*(chebT k).eval d < vpSize P x from hx)
        (show vpSize P x ≤ u*(chebT k).eval d from actualDilation_subset hk hP hu.le hd hx')
    calc
      μ.real {x | u*(chebT k).eval d < vpSize P x}≤μ.real (actualDilation F d)ᶜ :=
        measureReal_mono hinc
      _≤(μ.real Fᶜ)^((1+d)/2) := hD n μ hμ hlog F hclosed d hd
      _=exponentialLaw.real (Ioi ((1+d)*t/2)) := by
        rw [hcompl,exponentialLaw_survival,exponentialLaw_survival,expSurv_eq ht.le,
          expSurv_eq (by positivity),Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
        congr 1
        ring

theorem bodyBridge_of_closedDilation (hD : BodyClosedDilation) :
    FradeliziBodyBridge.{v} := by
  intro n E _ _ _ hn K hK P k hk hP u hu t ht hmass d hd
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
  · have hinc : {x | u*(chebT k).eval d < vpSize P x} ⊆ (actualDilation F d)ᶜ := by
      intro x hx hx'
      exact not_le_of_gt (show u*(chebT k).eval d < vpSize P x from hx)
        (show vpSize P x ≤ u*(chebT k).eval d from actualDilation_subset hk hP hu.le hd hx')
    calc
      μ.real {x | u*(chebT k).eval d < vpSize P x}≤μ.real (actualDilation F d)ᶜ :=
        measureReal_mono hinc
      _≤(max (1-(1+d)/2+(1+d)/2*(μ.real Fᶜ)^(1/(n:ℝ))) 0)^n :=
        hD n hn K hK F hclosed d hd
      _=(simplexLaw n).real (Ioi ((1+d)*t/2)) := by
        rw [hcompl,simplexLaw_survival hn,simplexLaw_survival hn,
          simplexSurv_eq ht.le,simplexSurv_eq (by positivity),
          max_comm 0 (1-t/(n:ℝ)), max_comm 0 (1-(1+d)*t/2/(n:ℝ))]
        have hn0 : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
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
end
end R193.Actual
