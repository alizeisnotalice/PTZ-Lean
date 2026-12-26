import R193

open R193 R193.Actual MeasureTheory Set Real
open scoped ENNReal

-- Independent explicit public-v3 interpretation. The displayed density is
-- a genuine positive-support density on Lebesgue measure for every theta.
example (θ : ℝ) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    modelMeasure θ = ((volume.restrict (if θ=0 then Ioi 0 else Ioo 0 (1/θ))).withDensity
      (fun w => ENNReal.ofReal (if θ=0 then Real.exp (-w) else (max 0 (1-θ*w))^(1/θ-1)))) :=
  modelMeasure_eq_density hθ hθ'

example (θ r : ℝ) (hθ : 0≤θ) (hθ' : θ≤1) (hr : 0<r) :
    (⨆ t:{t:ℝ // 0<t ∧ (θ=0 ∨ t<1/θ)},
      ∫ w,((1-(if t.1≤0 then 1 else if θ=0 then Real.exp (-t.1) else (max 0 (1-θ*t.1))^(1/θ)))*
        (if w≤t.1 then 1 else 2*w/t.1-1))^r ∂modelMeasure θ) =
      max 1 ((2:ℝ)^r*∫ w,w^r ∂modelMeasure θ) :=
  actual_public_proposition_4_1 hθ hθ' hr

#check actual_theorem_1_1
#check actual_lemma_2_1_logConcave
#check actual_lemma_2_1_body
#check actual_lemma_2_1_logConcave_at
#check actual_lemma_2_1_body_at
#check actual_public_proposition_4_1
#print axioms actual_theorem_1_1
#print axioms actual_logConcave_constant_formula
#print axioms actual_lemma_2_1_logConcave
#print axioms actual_lemma_2_1_body
#print axioms actual_lemma_2_1_logConcave_at
#print axioms actual_lemma_2_1_body_at
#print axioms actual_public_proposition_4_1
#print axioms actual_proposition_4_1
#print axioms actual_envelope_tail_all
#print axioms modelMeasure_zero_eq
#print axioms modelMeasure_inv_nat_eq
#print axioms modelMeasure_affine_actualMoment
#print axioms modelMeasure_eq_density
#print axioms modelMeasure_stein
#print axioms modelMeasure_affine_envelope_clock
#print axioms modelMeasure_affine_upper
#print axioms thetaCDF_ratio_limit
#print axioms theta_clockP_limits
#print axioms theta_conditional_law
#print axioms thetaSurv_cond_mul
#print axioms modelMeasure_survival
#print axioms modelMeasure_positive_moments
#print axioms actual_FradeliziExpBridge
#print axioms actual_FradeliziBodyBridge
