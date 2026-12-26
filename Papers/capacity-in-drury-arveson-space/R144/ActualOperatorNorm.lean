import R144.ActualAttainment

/-! Actual continuous evaluation embedding into L² for finite embedding
constant, with exact identification of its operator norm square with
the supremum used in the comparison theorem. -/
namespace R144.Actual
open MeasureTheory Set Complex
open scoped BigOperators InnerProductSpace ENNReal ComplexConjugate
noncomputable section
set_option maxHeartbeats 1500000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [MeasurableSpace H] [BorelSpace H] [TopologicalSpace.SeparableSpace H]
local instance lpTwoFact : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩

lemma eLpNorm_two_eval (μ : Measure (Ball H)) (f : DruryHilbert H) :
    eLpNorm (druryEval f) 2 μ =
      (∫⁻ x,ENNReal.ofReal (‖druryEval f x‖^2) ∂μ)^(1/2:ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by simp)]
  norm_num
  congr 1
  apply lintegral_congr
  intro x
  rw [←ofReal_norm,ENNReal.ofReal_pow (norm_nonneg _) 2]

lemma eval_memLp {μ : Measure (Ball H)} {C : ℝ} (h : actualEmbeddingBound μ C)
    (f : DruryHilbert H) : MemLp (druryEval f) 2 μ := by
  refine ⟨(druryEval_continuous f).aestronglyMeasurable,?_⟩
  rw [eLpNorm_two_eval]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    ((h f).trans_lt ENNReal.ofReal_lt_top).ne

lemma eval_Lp_norm_sq {μ : Measure (Ball H)} {C : ℝ} (h : actualEmbeddingBound μ C)
    (f : DruryHilbert H) :
    ‖(eval_memLp h f).toLp (druryEval f)‖^2 =
      (∫⁻ x,ENNReal.ofReal (‖druryEval f x‖^2) ∂μ).toReal := by
  rw [Lp.norm_toLp,eLpNorm_two_eval,←ENNReal.toReal_rpow,←Real.sqrt_eq_rpow,Real.sq_sqrt ENNReal.toReal_nonneg]

def actualEmbeddingLinear {μ : Measure (Ball H)} {C : ℝ} (h : actualEmbeddingBound μ C) :
    DruryHilbert H →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := (eval_memLp h f).toLp (druryEval f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(eval_memLp h (f+g)).coeFn_toLp,(eval_memLp h f).coeFn_toLp,
      (eval_memLp h g).coeFn_toLp,
      Lp.coeFn_add ((eval_memLp h f).toLp (druryEval f)) ((eval_memLp h g).toLp (druryEval g))] with x hfg hf hg ha
    rw [hfg,ha]
    simp only [Pi.add_apply,hf,hg,druryEval,inner_add_right]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [(eval_memLp h (a•f)).coeFn_toLp,(eval_memLp h f).coeFn_toLp,
      Lp.coeFn_smul a ((eval_memLp h f).toLp (druryEval f))] with x haf hf ha
    rw [RingHom.id_apply,haf,ha]
    simp only [Pi.smul_apply,hf,druryEval,inner_smul_right]
    rfl

/-- Actual bounded complex-linear evaluation embedding into L²(μ). -/
def actualEmbeddingMap {μ : Measure (Ball H)} {C : ℝ} (hC : 0≤C)
    (h : actualEmbeddingBound μ C) : DruryHilbert H →L[ℂ] Lp ℂ 2 μ :=
  (actualEmbeddingLinear h).mkContinuous (Real.sqrt C) (fun f=>by
    apply nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [←pow_two,←pow_two,mul_pow,Real.sq_sqrt hC]
    change ‖(eval_memLp h f).toLp (druryEval f)‖^2≤_
    rw [eval_Lp_norm_sq h]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h f)).trans_eq (ENNReal.toReal_ofReal (mul_nonneg hC (sq_nonneg _))))

theorem actualEmbeddingMap_ae_eval {μ : Measure (Ball H)} {C : ℝ} (hC : 0≤C)
    (h : actualEmbeddingBound μ C) (f : DruryHilbert H) :
    (actualEmbeddingMap hC h f : Ball H→ℂ)=ᶠ[ae μ] druryEval f :=
  (eval_memLp h f).coeFn_toLp

theorem actualEmbeddingMap_norm_sq {μ : Measure (Ball H)} {C : ℝ} (hC : 0≤C)
    (h : actualEmbeddingBound μ C) :
    ENNReal.ofReal (‖actualEmbeddingMap hC h‖^2)=embeddingNormSq μ := by
  let J := actualEmbeddingMap hC h
  have h2 : ∀ f,‖J f‖^2=(∫⁻ x,ENNReal.ofReal (‖druryEval f x‖^2) ∂μ).toReal :=
    eval_Lp_norm_sq h
  have hfin : ∀ f,(∫⁻ x,ENNReal.ofReal (‖druryEval f x‖^2) ∂μ)≠⊤ :=
    fun f=>(h f).trans_lt ENNReal.ofReal_lt_top |>.ne
  have he : embeddingNormSq μ≠⊤ :=
    ((embeddingBound_iff μ hC).mp h).trans_lt ENNReal.ofReal_lt_top |>.ne
  have hbound : actualEmbeddingBound μ (‖J‖^2) := by
    intro f
    rw [←ENNReal.ofReal_toReal (hfin f),←h2]
    apply ENNReal.ofReal_le_ofReal
    have hh := pow_le_pow_left₀ (norm_nonneg _) (J.le_opNorm f) 2
    rwa [mul_pow] at hh
  have hh := (embeddingBound_iff μ (sq_nonneg ‖J‖)).mp hbound
  apply le_antisymm ?_ hh
  let D := (embeddingNormSq μ).toReal
  have hD : 0≤D := ENNReal.toReal_nonneg
  have hdEq : ENNReal.ofReal D=embeddingNormSq μ := ENNReal.ofReal_toReal he
  have hDbound := (embeddingBound_iff μ hD).mpr hdEq.ge
  have hJ : ‖J‖≤Real.sqrt D := by
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro f
    apply nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [←pow_two,←pow_two,mul_pow,Real.sq_sqrt hD,h2]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hDbound f)).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hD (sq_nonneg _)))
  rw [←hdEq]
  apply ENNReal.ofReal_le_ofReal
  have hJ2 := pow_le_pow_left₀ (norm_nonneg _) hJ 2
  rwa [Real.sq_sqrt hD] at hJ2

/-- The paper uses inner product linear in its first argument, whereas
Lean is linear in the second. Conjugating the displayed evaluations gives
that convention's kernel, with exactly the same capacity and norm ratio. -/
theorem paper_orientation_kernel (x y : Ball H) :
    conj (druryEval (kernelVector y) x)=K y.val x.val := by
  rw [druryEval_kernelVector,K_conj_symm]

theorem paper_orientation_norm (μ : Measure (Ball H)) :
    (⨆ f : DruryHilbert H,(∫⁻ x,ENNReal.ofReal (‖conj (druryEval f x)‖^2) ∂μ)/
      ENNReal.ofReal (‖f‖^2))=embeddingNormSq μ := by
  unfold embeddingNormSq
  simp

end
end R144.Actual
