import R493.PaperStatement
namespace R493
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

lemma actualL2_norm_sq_energy {n : ℕ} (f : ActualL2 n) :
    ENNReal.ofReal (‖f‖^2) = ∫⁻ x : DVec n, ‖f x‖ₑ^2 := by
  rw [Lp.norm_def, ← ENNReal.toReal_pow,
    ENNReal.ofReal_toReal (ENNReal.pow_ne_top (Lp.eLpNorm_ne_top f))]
  rw [eLpNorm_eq_eLpNorm' (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num : (2:ℝ≥0∞) ≠ ⊤)]
  simp only [eLpNorm',ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
  norm_num


abbrev ActualLinearChange (n : ℕ) := DVec n ≃L[ℝ] DVec n

lemma actualLinearChange_det_ne_zero {n : ℕ} (A : ActualLinearChange n) :
    LinearMap.det A.toLinearEquiv.toLinearMap≠0 := by
  let L := A.toLinearEquiv.toLinearMap
  let M := A.symm.toLinearEquiv.toLinearMap
  have H : L.comp M = LinearMap.id := by
    apply LinearMap.ext
    intro x
    exact A.apply_symm_apply x
  intro h
  have HD := congrArg LinearMap.det H
  rw [LinearMap.det_comp,LinearMap.det_id] at HD
  change LinearMap.det L=0 at h
  rw [h,zero_mul] at HD
  norm_num at HD

def actualJacobianFactor {n : ℕ} (A : ActualLinearChange n) : ℝ :=
  |(LinearMap.det A.toLinearEquiv.toLinearMap)⁻¹|

lemma actualJacobianFactor_pos {n : ℕ} (A : ActualLinearChange n) :
    0<actualJacobianFactor A := abs_pos.mpr (inv_ne_zero (actualLinearChange_det_ne_zero A))

lemma actualLinearChange_map {n : ℕ} (A : ActualLinearChange n) :
    Measure.map A (volume:Measure (DVec n))=ENNReal.ofReal (actualJacobianFactor A) • volume :=
  Measure.map_linearMap_addHaar_eq_smul_addHaar volume (actualLinearChange_det_ne_zero A)

lemma actualLinearChange_qmp {n : ℕ} (A : ActualLinearChange n) :
    Measure.QuasiMeasurePreserving A (volume:Measure (DVec n)) volume :=
  ⟨A.continuous.measurable,by rw [actualLinearChange_map]; exact Measure.smul_absolutelyContinuous⟩

lemma actualLinearChange_measurePreserving {n : ℕ} (A : ActualLinearChange n) :
    MeasurePreserving A (volume:Measure (DVec n)) (ENNReal.ofReal (actualJacobianFactor A) • volume) :=
  ⟨A.continuous.measurable,actualLinearChange_map A⟩

lemma actualPullback_memLp {n : ℕ} (A : ActualLinearChange n) (u : ActualL2 n) :
    MemLp (fun x=>u (A x)) 2 volume :=
  ((Lp.memLp u).smul_measure ENNReal.ofReal_ne_top).comp_measurePreserving (actualLinearChange_measurePreserving A)

def actualPullback {n : ℕ} (A : ActualLinearChange n) (u : ActualL2 n) : ActualL2 n :=
  (actualPullback_memLp A u).toLp (fun x=>u (A x))

lemma actualPullback_ae {n : ℕ} (A : ActualLinearChange n) (u : ActualL2 n) :
    (actualPullback A u : DVec n→ℂ)=ᵐ[volume] fun x=>u (A x) :=
  (actualPullback_memLp A u).coeFn_toLp

lemma actualPullback_norm_sq {n : ℕ} (A : ActualLinearChange n) (u : ActualL2 n) :
    ‖actualPullback A u‖^2=actualJacobianFactor A*‖u‖^2 := by
  have H : ENNReal.ofReal (‖actualPullback A u‖^2)=ENNReal.ofReal (actualJacobianFactor A*‖u‖^2) := by
    rw [actualL2_norm_sq_energy,ENNReal.ofReal_mul (actualJacobianFactor_pos A).le,actualL2_norm_sq_energy]
    have HE : (∫⁻ x,‖actualPullback A u x‖ₑ^2) = ∫⁻ x,‖u (A x)‖ₑ^2 := by
      apply lintegral_congr_ae
      filter_upwards [actualPullback_ae A u] with x hx
      rw [hx]
    rw [HE,← lintegral_map ((Lp.stronglyMeasurable u).measurable.enorm.pow_const 2) A.continuous.measurable,
      actualLinearChange_map,lintegral_smul_measure,smul_eq_mul]
  have H' := congrArg ENNReal.toReal H
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _),ENNReal.toReal_ofReal (mul_nonneg (actualJacobianFactor_pos A).le (sq_nonneg _))] using H'

lemma actualPullback_norm {n : ℕ} (A : ActualLinearChange n) (u : ActualL2 n) :
    ‖actualPullback A u‖=Real.sqrt (actualJacobianFactor A)*‖u‖ := by
  have h := actualPullback_norm_sq A u
  have H : ‖actualPullback A u‖^2=(Real.sqrt (actualJacobianFactor A)*‖u‖)^2 := by
    rw [mul_pow,Real.sq_sqrt (actualJacobianFactor_pos A).le,h]
  have h1 := norm_nonneg (actualPullback A u)
  have h2 : 0≤Real.sqrt (actualJacobianFactor A)*‖u‖ := by positivity
  exact (sq_eq_sq₀ h1 h2).mp H

lemma actualPullback_sub {n : ℕ} (A : ActualLinearChange n) (u w : ActualL2 n) :
    actualPullback A (u-w)=actualPullback A u-actualPullback A w := by
  apply Lp.ext
  filter_upwards [actualPullback_ae A (u-w),actualPullback_ae A u,actualPullback_ae A w,
    Lp.coeFn_sub (actualPullback A u) (actualPullback A w),
    (actualLinearChange_qmp A).ae_eq (Lp.coeFn_sub u w)] with x h1 h2 h3 h4 h5
  rw [h1,h4,Pi.sub_apply,h2,h3]
  exact h5

lemma actualPullback_smul {n : ℕ} (A : ActualLinearChange n) (c : ℂ) (u : ActualL2 n) :
    actualPullback A (c•u)=c•actualPullback A u := by
  apply Lp.ext
  filter_upwards [actualPullback_ae A (c•u),actualPullback_ae A u,
    Lp.coeFn_smul c (actualPullback A u),
    (actualLinearChange_qmp A).ae_eq (Lp.coeFn_smul c u)] with x h1 h2 h3 h4
  rw [h1,h3,Pi.smul_apply,h2]
  exact h4

lemma actualPullback_continuous {n : ℕ} (A : ActualLinearChange n) :
    Continuous (actualPullback A) := by
  apply (show LipschitzWith (Real.toNNReal (Real.sqrt (actualJacobianFactor A))) (actualPullback A) from ?_).continuous
  rw [lipschitzWith_iff_dist_le_mul]
  intro u w
  rw [dist_eq_norm,dist_eq_norm,← actualPullback_sub,actualPullback_norm,Real.coe_toNNReal _ (Real.sqrt_nonneg _)]

lemma actualPullback_schwartz {n : ℕ} (A : ActualLinearChange n) (f : 𝓢(DVec n,ℂ)) :
    actualPullback A (schwartzEmbed n f)=schwartzEmbed n (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A f) := by
  apply Lp.ext
  filter_upwards [actualPullback_ae A (schwartzEmbed n f),
    (actualLinearChange_qmp A).ae_eq (f.coeFn_toLp 2 volume),
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A f).coeFn_toLp 2 volume] with x h1 h2 h3
  rw [h1]
  exact h2.trans h3.symm

lemma actualPullback_inverse {n : ℕ} (A : ActualLinearChange n) (u : ActualL2 n) :
    actualPullback A (actualPullback A.symm u)=u := by
  apply Lp.ext
  filter_upwards [actualPullback_ae A (actualPullback A.symm u),
    (actualLinearChange_qmp A).ae_eq (actualPullback_ae A.symm u)] with x h1 h2
  rw [h1]
  change actualPullback A.symm u (A x)=u (A.symm (A x)) at h2
  rw [h2,A.symm_apply_apply]

lemma actualAdjoint_left_inverse {n : ℕ} (A : ActualLinearChange n) :
    Function.LeftInverse (ContinuousLinearMap.adjoint (A.symm : DVec n→L[ℝ]DVec n))
      (ContinuousLinearMap.adjoint (A : DVec n→L[ℝ]DVec n)) := by
  have H : (A : DVec n→L[ℝ]DVec n).comp (A.symm : DVec n→L[ℝ]DVec n) =
      ContinuousLinearMap.id ℝ (DVec n) := by
    apply ContinuousLinearMap.ext
    intro x
    exact A.apply_symm_apply x
  have H' := congrArg ContinuousLinearMap.adjoint H
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_id] at H'
  intro x
  exact congrArg (fun T : DVec n→L[ℝ]DVec n=>T x) H'

/-- The real adjoint is again a genuine continuous-linear equivalence,
with inverse the adjoint of the inverse. -/
def actualAdjointChange {n : ℕ} (A : ActualLinearChange n) : ActualLinearChange n where
  toLinearEquiv := {
    toLinearMap := (ContinuousLinearMap.adjoint (A : DVec n→L[ℝ]DVec n)).toLinearMap
    invFun := ContinuousLinearMap.adjoint (A.symm : DVec n→L[ℝ]DVec n)
    left_inv := actualAdjoint_left_inverse A
    right_inv := by simpa using actualAdjoint_left_inverse A.symm }
  continuous_toFun := (ContinuousLinearMap.adjoint (A : DVec n→L[ℝ]DVec n)).continuous
  continuous_invFun := (ContinuousLinearMap.adjoint (A.symm : DVec n→L[ℝ]DVec n)).continuous

def actualDualChange {n : ℕ} (A : ActualLinearChange n) : ActualLinearChange n :=
  actualAdjointChange A.symm

lemma actualDualChange_pair {n : ℕ} (A : ActualLinearChange n) (y ξ : DVec n) :
    inner ℝ (A.symm y) ξ=inner ℝ y (actualDualChange A ξ) :=
  (ContinuousLinearMap.adjoint_inner_right (A.symm : DVec n→L[ℝ]DVec n) y ξ).symm

lemma actualDualChange_pair_apply {n : ℕ} (A : ActualLinearChange n) (x ξ : DVec n) :
    inner ℝ x ξ=inner ℝ (A x) (actualDualChange A ξ) := by
  have H := actualDualChange_pair A (A x) ξ
  rwa [A.symm_apply_apply] at H

/-- The actual Jacobian change of variables for the ordinary Fourier
integral, with the inverse transpose in the original Hilbert pairing. -/
theorem fourier_comp_actualLinearChange {n : ℕ} (A : ActualLinearChange n)
    (f : 𝓢(DVec n,ℂ)) (ξ : DVec n) :
    𝓕 (fun x=>f (A x)) ξ=(actualJacobianFactor A:ℂ)*𝓕 (⇑f) (actualDualChange A ξ) := by
  rw [Real.fourierIntegral_eq',Real.fourierIntegral_eq']
  simp only [smul_eq_mul]
  let g (y : DVec n) := Complex.exp ((-2*Real.pi*inner ℝ y (actualDualChange A ξ):ℝ)*Complex.I)*f y
  have Hg : Measurable g := by unfold g; fun_prop
  have HE : (fun x : DVec n=>Complex.exp ((-2*Real.pi*inner ℝ x ξ:ℝ)*Complex.I)*f (A x)) = fun x=>g (A x) := by
    funext x
    unfold g
    rw [actualDualChange_pair_apply A x ξ]
  rw [HE,← integral_map A.continuous.measurable.aemeasurable Hg.aestronglyMeasurable,
    actualLinearChange_map,integral_smul_measure,ENNReal.toReal_ofReal (actualJacobianFactor_pos A).le]
  rfl

lemma actualFourierL2_pullback_schwartz {n : ℕ} (A : ActualLinearChange n) (f : 𝓢(DVec n,ℂ)) :
    actualFourierL2 n (actualPullback A (schwartzEmbed n f)) =
      (actualJacobianFactor A:ℂ)•actualPullback (actualDualChange A) (actualFourierL2 n (schwartzEmbed n f)) := by
  rw [actualPullback_schwartz,actualFourierL2_on_schwartz,actualFourierL2_on_schwartz]
  let F := SchwartzMap.fourierTransformCLM ℂ f
  let G := SchwartzMap.fourierTransformCLM ℂ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A f)
  change schwartzEmbed n G = (actualJacobianFactor A:ℂ)•actualPullback (actualDualChange A) (schwartzEmbed n F)
  apply Lp.ext
  filter_upwards [G.coeFn_toLp 2 volume,
    Lp.coeFn_smul (actualJacobianFactor A:ℂ) (actualPullback (actualDualChange A) (schwartzEmbed n F)),
    actualPullback_ae (actualDualChange A) (schwartzEmbed n F),
    (actualLinearChange_qmp (actualDualChange A)).ae_eq (F.coeFn_toLp 2 volume)] with ξ h1 h2 h3 h4
  change schwartzEmbed n G ξ=G ξ at h1
  rw [h1,h2,Pi.smul_apply,h3]
  change G ξ=(actualJacobianFactor A:ℂ)*schwartzEmbed n F (actualDualChange A ξ)
  change schwartzEmbed n F (actualDualChange A ξ)=F (actualDualChange A ξ) at h4
  rw [h4]
  change 𝓕 (fun x=>f (A x)) ξ=(actualJacobianFactor A:ℂ)*𝓕 (⇑f) (actualDualChange A ξ)
  exact fourier_comp_actualLinearChange A f ξ

/-- Completed Fourier L² change of variables proved by density and true
physical pullback continuity, for every actual L² input. -/
theorem actualFourierL2_pullback {n : ℕ} (A : ActualLinearChange n) (u : ActualL2 n) :
    actualFourierL2 n (actualPullback A u)=
      (actualJacobianFactor A:ℂ)•actualPullback (actualDualChange A) (actualFourierL2 n u) := by
  refine (actualSchwartz_dense (n:=n)).induction_on
    (p:=fun u=>actualFourierL2 n (actualPullback A u)=
      (actualJacobianFactor A:ℂ)•actualPullback (actualDualChange A) (actualFourierL2 n u)) u ?_ ?_
  · exact isClosed_eq ((actualFourierL2 n).continuous.comp (actualPullback_continuous A))
      (((actualPullback_continuous (actualDualChange A)).comp (actualFourierL2 n).continuous).const_smul _)
  · exact actualFourierL2_pullback_schwartz A

end
end R493
