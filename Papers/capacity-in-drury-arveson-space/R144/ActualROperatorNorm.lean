import R144.ActualRComparison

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
local instance rLpTwoFact : Fact ((1:ℝ≥0∞)≤2) := ⟨by norm_num⟩

lemma eLpNorm_two_rEval (μ : Measure (Ball H)) (f : RealKernelHilbert H) :
    eLpNorm (rKernelEval f) 2 μ =
      (∫⁻ x,ENNReal.ofReal (‖rKernelEval f x‖^2) ∂μ)^(1/2:ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by simp)]
  norm_num
  congr 1
  apply lintegral_congr
  intro x
  rw [←ofReal_norm,ENNReal.ofReal_pow (norm_nonneg _) 2]

lemma rEval_memLp {μ : Measure (Ball H)} {C : ℝ} (h : rEmbeddingBound μ C)
    (f : RealKernelHilbert H) : MemLp (rKernelEval f) 2 μ := by
  refine ⟨(rKernelEval_continuous f).aestronglyMeasurable,?_⟩
  rw [eLpNorm_two_rEval]
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    ((h f).trans_lt ENNReal.ofReal_lt_top).ne

lemma rEval_Lp_norm_sq {μ : Measure (Ball H)} {C : ℝ} (h : rEmbeddingBound μ C)
    (f : RealKernelHilbert H) :
    ‖(rEval_memLp h f).toLp (rKernelEval f)‖^2 =
      (∫⁻ x,ENNReal.ofReal (‖rKernelEval f x‖^2) ∂μ).toReal := by
  rw [Lp.norm_toLp,eLpNorm_two_rEval,←ENNReal.toReal_rpow,←Real.sqrt_eq_rpow,Real.sq_sqrt ENNReal.toReal_nonneg]

def rEmbeddingLinear {μ : Measure (Ball H)} {C : ℝ} (h : rEmbeddingBound μ C) :
    RealKernelHilbert H →ₗ[ℂ] Lp ℂ 2 μ where
  toFun f := (rEval_memLp h f).toLp (rKernelEval f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(rEval_memLp h (f+g)).coeFn_toLp,(rEval_memLp h f).coeFn_toLp,
      (rEval_memLp h g).coeFn_toLp,
      Lp.coeFn_add ((rEval_memLp h f).toLp (rKernelEval f)) ((rEval_memLp h g).toLp (rKernelEval g))] with x hfg hf hg ha
    rw [hfg,ha]
    simp only [Pi.add_apply,hf,hg,rKernelEval,inner_add_right]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [(rEval_memLp h (a•f)).coeFn_toLp,(rEval_memLp h f).coeFn_toLp,
      Lp.coeFn_smul a ((rEval_memLp h f).toLp (rKernelEval f))] with x haf hf ha
    rw [RingHom.id_apply,haf,ha]
    simp only [Pi.smul_apply,hf,rKernelEval,inner_smul_right]
    rfl

/-- Actual bounded complex-linear evaluation embedding into L²(μ). -/
def rEmbeddingMap {μ : Measure (Ball H)} {C : ℝ} (hC : 0≤C)
    (h : rEmbeddingBound μ C) : RealKernelHilbert H →L[ℂ] Lp ℂ 2 μ :=
  (rEmbeddingLinear h).mkContinuous (Real.sqrt C) (fun f=>by
    apply nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [←pow_two,←pow_two,mul_pow,Real.sq_sqrt hC]
    change ‖(rEval_memLp h f).toLp (rKernelEval f)‖^2≤_
    rw [rEval_Lp_norm_sq h]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h f)).trans_eq (ENNReal.toReal_ofReal (mul_nonneg hC (sq_nonneg _))))

theorem rEmbeddingMap_ae_eval {μ : Measure (Ball H)} {C : ℝ} (hC : 0≤C)
    (h : rEmbeddingBound μ C) (f : RealKernelHilbert H) :
    (rEmbeddingMap hC h f : Ball H→ℂ)=ᶠ[ae μ] rKernelEval f :=
  (rEval_memLp h f).coeFn_toLp

theorem rEmbeddingMap_norm_sq {μ : Measure (Ball H)} {C : ℝ} (hC : 0≤C)
    (h : rEmbeddingBound μ C) :
    ENNReal.ofReal (‖rEmbeddingMap hC h‖^2)=rEmbeddingNormSq μ := by
  let J := rEmbeddingMap hC h
  have h2 : ∀ f,‖J f‖^2=(∫⁻ x,ENNReal.ofReal (‖rKernelEval f x‖^2) ∂μ).toReal :=
    rEval_Lp_norm_sq h
  have hfin : ∀ f,(∫⁻ x,ENNReal.ofReal (‖rKernelEval f x‖^2) ∂μ)≠⊤ :=
    fun f=>(h f).trans_lt ENNReal.ofReal_lt_top |>.ne
  have he : rEmbeddingNormSq μ≠⊤ :=
    ((rEmbeddingBound_iff μ hC).mp h).trans_lt ENNReal.ofReal_lt_top |>.ne
  have hbound : rEmbeddingBound μ (‖J‖^2) := by
    intro f
    rw [←ENNReal.ofReal_toReal (hfin f),←h2]
    apply ENNReal.ofReal_le_ofReal
    have hh := pow_le_pow_left₀ (norm_nonneg _) (J.le_opNorm f) 2
    rwa [mul_pow] at hh
  have hh := (rEmbeddingBound_iff μ (sq_nonneg ‖J‖)).mp hbound
  apply le_antisymm ?_ hh
  let D := (rEmbeddingNormSq μ).toReal
  have hD : 0≤D := ENNReal.toReal_nonneg
  have hdEq : ENNReal.ofReal D=rEmbeddingNormSq μ := ENNReal.ofReal_toReal he
  have hDbound := (rEmbeddingBound_iff μ hD).mpr hdEq.ge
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


end
end R144.Actual
