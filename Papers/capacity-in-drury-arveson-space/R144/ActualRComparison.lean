import R144.ActualRComparisonMaps

namespace R144.Actual
open Complex MeasureTheory Set
open scoped BigOperators ComplexConjugate InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 1500000
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [TopologicalSpace.SeparableSpace H]

def rEmbeddingNormSq (μ:Measure (Ball H)):ℝ≥0∞:=
  ⨆ f:RealKernelHilbert H,(∫⁻ x,ENNReal.ofReal (‖rKernelEval f x‖^2) ∂μ)/ENNReal.ofReal (‖f‖^2)

def rEmbeddingBound (μ:Measure (Ball H)) (C:ℝ):Prop:=
  ∀ f:RealKernelHilbert H,(∫⁻ x,ENNReal.ofReal (‖rKernelEval f x‖^2) ∂μ)≤ENNReal.ofReal (C*‖f‖^2)

lemma rEmbeddingBound_iff (μ:Measure (Ball H)) {C:ℝ} (hC:0≤C):
    rEmbeddingBound μ C↔rEmbeddingNormSq μ≤ENNReal.ofReal C:=by
  unfold rEmbeddingBound rEmbeddingNormSq
  constructor
  · intro h
    apply iSup_le
    intro f
    by_cases hf:f=0
    · subst f
      simp [rKernelEval]
    have hp:0<‖f‖^2:=sq_pos_of_pos (norm_pos_iff.mpr hf)
    have H:=h f
    rw [ENNReal.ofReal_mul hC] at H
    exact (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mpr H
  · intro h f
    by_cases hf:f=0
    · subst f
      simp [rKernelEval]
    have hp:0<‖f‖^2:=sq_pos_of_pos (norm_pos_iff.mpr hf)
    rw [ENNReal.ofReal_mul hC]
    exact (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
      ((le_iSup _ f).trans h)

lemma complex_average_norm_sq (z w:ℂ):‖(z+conj w)/2‖^2≤(‖z‖^2+‖w‖^2)/2:=by
  rw [norm_div,show ‖(2:ℂ)‖=2 by norm_num]
  have h:=norm_add_le z (conj w)
  rw [Complex.norm_conj] at h
  have hs:=pow_le_pow_left₀ (norm_nonneg _) h 2
  nlinarith [sq_nonneg (‖z‖-‖w‖)]

theorem actual_R_bound_from_D (μ:Measure (Ball H)) {C:ℝ} (hC:0≤C)
    (h:actualEmbeddingBound μ C):rEmbeddingBound μ C:=by
  intro f
  let a:=uExt f
  let b:=vExt f
  let A:=fun x:Ball H=>ENNReal.ofReal (‖druryEval a x‖^2)
  let B:=fun x:Ball H=>ENNReal.ofReal (‖druryEval b x‖^2)
  have hA:Measurable A:=ENNReal.measurable_ofReal.comp ((druryEval_continuous a).norm.pow 2).measurable
  have hB:Measurable B:=ENNReal.measurable_ofReal.comp ((druryEval_continuous b).norm.pow 2).measurable
  have hhalf:ENNReal.ofReal (1/2:ℝ)=(1/2:ℝ≥0∞):=by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hpoint:∀ x,ENNReal.ofReal (‖rKernelEval f x‖^2)≤(1/2:ℝ≥0∞)*(A x+B x):=by
    intro x
    rw [rKernelEval_average]
    apply (ENNReal.ofReal_le_ofReal (complex_average_norm_sq _ _)).trans_eq
    rw [show (‖druryEval a x‖^2+‖druryEval b x‖^2)/2=(1/2)*(‖druryEval a x‖^2+‖druryEval b x‖^2) by ring,
      ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    rw [hhalf]
  calc
    _ ≤ ∫⁻ x,(1/2:ℝ≥0∞)*(A x+B x) ∂μ:=lintegral_mono hpoint
    _=(1/2:ℝ≥0∞)*((∫⁻ x,A x ∂μ)+(∫⁻ x,B x ∂μ)):=by
      rw [lintegral_const_mul'' _ (hA.add hB).aemeasurable,lintegral_add_left hA]
    _≤(1/2:ℝ≥0∞)*(ENNReal.ofReal (C*‖a‖^2)+ENNReal.ofReal (C*‖b‖^2)):=
      mul_le_mul_left' (add_le_add (h a) (h b)) _
    _=_:=by
      rw [←ENNReal.ofReal_add (by positivity) (by positivity)]
      rw [←hhalf,←ENNReal.ofReal_mul (by norm_num)]
      congr 1
      have H:=rKernel_norm_identity f
      dsimp [a,b]
      calc
        (1/2:ℝ)*(C*‖uExt f‖^2+C*‖vExt f‖^2)=C/2*(‖uExt f‖^2+‖vExt f‖^2):=by ring
        _=C*‖f‖^2:=by rw [H];ring

theorem actual_D_bound_from_R (μ:Measure (Ball H)) {C:ℝ} (hC:0≤C)
    (h:rEmbeddingBound μ C):actualEmbeddingBound μ (2*C):=by
  intro f
  have hn:‖uMap.adjoint f‖≤Real.sqrt 2*‖f‖:=by
    have H:=uMap.adjoint.le_opNorm f
    rw [ContinuousLinearMap.adjoint.norm_map] at H
    exact H.trans (mul_le_mul_of_nonneg_right uMap_norm_bound (norm_nonneg _))
  have hs:‖uMap.adjoint f‖^2≤2*‖f‖^2:=by
    have H:=pow_le_pow_left₀ (norm_nonneg _) hn 2
    rw [mul_pow,Real.sq_sqrt (by norm_num)] at H
    exact H
  have H:=h (uMap.adjoint f)
  simp_rw [rKernelEval_adjoint] at H
  exact H.trans (ENNReal.ofReal_le_ofReal (by nlinarith [mul_le_mul_of_nonneg_left hs hC]))

/-- All clauses of the public real-kernel lemma: genuine complex
positive definiteness, pointwise half bound, and actual extended-norm comparison. -/
theorem actual_lemma_2_1 (μ:Measure (Ball H)):
    (∀ {ι:Type} [Fintype ι] (x:ι→Ball H) (c:ι→ℂ),0≤(∑ i,∑ j,conj (c i)*c j*RK (x i) (x j)).re) ∧
    (∀ x y:Ball H,(1/2:ℝ)≤R x.val y.val) ∧
    rEmbeddingNormSq μ≤embeddingNormSq μ ∧ embeddingNormSq μ≤2*rEmbeddingNormSq μ:=by
  refine ⟨fun x c=>R_quadratic_real_nonneg x c,fun x y=>half_le_R x.property y.property,?_,?_⟩
  · by_cases he:embeddingNormSq μ=⊤
    · simp [he]
    let C:=(embeddingNormSq μ).toReal
    have heq:ENNReal.ofReal C=embeddingNormSq μ:=ENNReal.ofReal_toReal he
    have hc:0≤C:=ENNReal.toReal_nonneg
    rw [←heq]
    exact (rEmbeddingBound_iff μ hc).mp (actual_R_bound_from_D μ hc ((embeddingBound_iff μ hc).mpr heq.ge))
  · by_cases he:rEmbeddingNormSq μ=⊤
    · simp [he]
    let C:=(rEmbeddingNormSq μ).toReal
    have heq:ENNReal.ofReal C=rEmbeddingNormSq μ:=ENNReal.ofReal_toReal he
    have hc:0≤C:=ENNReal.toReal_nonneg
    have H:embeddingNormSq μ≤ENNReal.ofReal (2*C):=
      (embeddingBound_iff μ (by positivity)).mp
        (actual_D_bound_from_R μ hc ((rEmbeddingBound_iff μ hc).mpr heq.ge))
    simpa [ENNReal.ofReal_mul (show (0:ℝ)≤2 by norm_num),heq] using H

end
end R144.Actual
