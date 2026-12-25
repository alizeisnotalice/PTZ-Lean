import R366.EntireSampling
namespace R366
open Set Filter Complex MeasureTheory
open scoped Classical Topology ENNReal ComplexConjugate
noncomputable section
set_option maxHeartbeats 600000

def localizedEntire (δ:ℝ)(F:ℂ→ℂ)(z0:ℂ)(w:ℂ):ℂ:=
    cexp ((δ:ℂ)*(2*w*conj z0-(‖z0‖^2:ℝ)))*F w

lemma localizedEntire_entire {δ:ℝ}{F:ℂ→ℂ}(hF:Differentiable ℂ F)(z:ℂ):
    Differentiable ℂ (localizedEntire δ F z):=by unfold localizedEntire;exact (by fun_prop : Differentiable ℂ (fun w:ℂ=>cexp ((δ:ℂ)*(2*w*conj z-(‖z‖^2:ℝ))))).mul hF

lemma localized_weight (A δ:ℝ)(F:ℂ→ℂ)(z w:ℂ):
    weightedValue (A+δ) (localizedEntire δ F z) w=
      weightedValue A F w*Real.exp (-δ*‖w-z‖^2):=by
  unfold weightedValue localizedEntire
  rw [norm_mul,Complex.norm_exp]
  have hE:((δ:ℂ)*(2*w*conj z-(‖z‖^2:ℝ))).re+(-(A+δ)*‖w‖^2)= -A*‖w‖^2 + -δ*‖w-z‖^2:=by
    simp only [Complex.sq_norm,Complex.normSq_apply,ofReal_neg,ofReal_mul,ofReal_add,ofReal_pow,ofReal_re,ofReal_im,mul_re,mul_im,neg_re,neg_im,add_re,add_im,sub_re,sub_im,conj_re,conj_im]
    norm_num;ring
  rw [mul_comm (Real.exp _),mul_assoc,←Real.exp_add,hE,Real.exp_add]
  ring

lemma localized_finite_growth {A δ:ℝ}(hδ:0≤δ){F:ℂ→ℂ}(hF:finiteGrowth A F)(z:ℂ):
    finiteGrowth (A+δ) (localizedEntire δ F z):=by
  refine ⟨weightedSup A F,?_⟩
  rintro _ ⟨w,rfl⟩
  rw [localized_weight]
  exact (mul_le_of_le_one_right (weightedValue_nonneg _ _ _) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) (sq_nonneg _)))).trans (weightedValue_le_sup hF _)

def latticePoint (τ:ℂ)(k:ℤ×ℤ):ℂ:=(k.1:ℂ)+(k.2:ℂ)*τ
def samplingValue (τ:ℂ)(A:ℝ)(F:ℂ→ℂ)(k:ℤ×ℤ):ℝ :=weightedValue A F (latticePoint τ k)

def kernelSample (τ:ℂ)(A δ:ℝ)(F:ℂ→ℂ)(z:ℂ)(k:ℤ×ℤ):ℝ :=
    (samplingValue τ A F k)^2*Real.exp (-2*δ*‖latticePoint τ k-z‖^2)

lemma kernelSample_nonneg (τ:ℂ)(A δ:ℝ)(F:ℂ→ℂ)(z:ℂ)(k:ℤ×ℤ):0≤kernelSample τ A δ F z k:=by unfold kernelSample;positivity
lemma kernelSample_summable {τ:ℂ}{A δ:ℝ}(hδ:0≤δ){F:ℂ→ℂ}
    (hS:Summable (fun k=>(samplingValue τ A F k)^2))(z:ℂ):
    Summable (kernelSample τ A δ F z) := by
  apply Summable.of_nonneg_of_le (kernelSample_nonneg _ _ _ _ _)
    (fun k=>?_ ) hS
  unfold kernelSample
  exact mul_le_of_le_one_right (sq_nonneg _) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)))

/-- Pointwise local Gaussian weighted sampling with the exact square
sample budget, uniform in center and in the entire function. -/
theorem weighted_sampling_local {τ:ℂ}(hτ:0<τ.im){A δ:ℝ}(hA:0≤A)(hδ:0<δ)(hAB:A+δ<latticeWeight τ):
    ∃K>0,∀F:ℂ→ℂ,Differentiable ℂ F→finiteGrowth A F→
      Summable (fun k=>(samplingValue τ A F k)^2)→
      ∀z,(weightedValue A F z)^2≤K^2*(∑' k,kernelSample τ A δ F z k) := by
  obtain ⟨K,hK,hSam⟩:=weighted_lattice_sampling hτ (by linarith : 0≤A+δ) hAB
  refine ⟨K,hK,?_⟩
  intro F hF hB hS z
  let S:=∑' k,kernelSample τ A δ F z k
  have hS0:0≤S:=tsum_nonneg (kernelSample_nonneg _ _ _ _ _)
  have hval:∀m n:ℤ,weightedValue (A+δ) (localizedEntire δ F z) ((m:ℂ)+(n:ℂ)*τ)≤Real.sqrt S := by
    intro m n
    rw [localized_weight]
    have H:kernelSample τ A δ F z (m,n)≤S:=
      (kernelSample_summable hδ.le hS z).le_tsum (m,n) (fun k _=>kernelSample_nonneg τ A δ F z k)
    unfold kernelSample samplingValue latticePoint at H
    have he:(weightedValue A F ((m:ℂ)+(n:ℂ)*τ)*Real.exp (-δ*‖(m:ℂ)+(n:ℂ)*τ-z‖^2))^2=
        weightedValue A F ((m:ℂ)+(n:ℂ)*τ)^2*Real.exp (-2*δ*‖(m:ℂ)+(n:ℂ)*τ-z‖^2):=by
      rw [mul_pow,←Real.exp_nat_mul]
      congr 1
      congr 1
      push_cast;ring
    apply (Real.le_sqrt (mul_nonneg (weightedValue_nonneg _ _ _) (Real.exp_pos _).le) hS0).mpr
    rwa [he]
  have H:=hSam (localizedEntire δ F z) (localizedEntire_entire hF z) (localized_finite_growth hδ.le hB z) (Real.sqrt S) (Real.sqrt_nonneg _) hval z
  rw [localized_weight,sub_self,norm_zero,zero_pow (by decide:2≠0),mul_zero,Real.exp_zero,mul_one] at H
  have hi:=pow_le_pow_left₀ (weightedValue_nonneg _ _ _) H 2
  rwa [mul_pow,Real.sq_sqrt hS0] at hi

def gaussianKernel (δ:ℝ)(z:ℂ):ℝ:=Real.exp (-2*δ*‖z‖^2)
lemma gaussianKernel_integrable {δ:ℝ}(hδ:0<δ):Integrable (gaussianKernel δ) volume:=by
  have H:=GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b:=((2*δ:ℝ):ℂ)) (by simp;positivity) 0 (0:ℂ)
  have H' := H.norm
  change Integrable (fun z:ℂ=>Real.exp (-2*δ*‖z‖^2)) volume
  simpa [Complex.norm_exp,mul_re,pow_two,neg_mul] using H'

def gaussianMass (δ:ℝ):ℝ:=∫ z:ℂ,gaussianKernel δ z

lemma gaussianMass_pos {δ:ℝ}(hδ:0<δ):0<gaussianMass δ:=by
  apply (integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall (fun _=>le_of_lt (Real.exp_pos _))) (gaussianKernel_integrable hδ)).mpr
  have he:Function.support (gaussianKernel δ)=univ:=by ext z;simp [gaussianKernel,Real.exp_ne_zero]
  change 0 < volume (Function.support (gaussianKernel δ))
  rw [he]
  exact Measure.measure_univ_pos.mpr (NeZero.ne _)

/-- The genuine planar energy bound obtained by Tonelli on actual
Gaussian kernels, no assumed frame/density statement. -/
theorem weighted_sampling_energy {τ:ℂ}(hτ:0<τ.im){A δ:ℝ}(hA:0≤A)(hδ:0<δ)(hAB:A+δ<latticeWeight τ):
    ∃K>0,∀F:ℂ→ℂ,Differentiable ℂ F→finiteGrowth A F→
      Summable (fun k=>(samplingValue τ A F k)^2)→
      (∫⁻z:ℂ,ENNReal.ofReal ((weightedValue A F z)^2))≤
        ENNReal.ofReal K * ∑' k,ENNReal.ofReal ((samplingValue τ A F k)^2) :=by
  obtain ⟨K,hK,hLocal⟩:=weighted_sampling_local hτ hA hδ hAB
  refine ⟨K^2*gaussianMass δ,mul_pos (sq_pos_of_pos hK) (gaussianMass_pos hδ),?_⟩
  intro F hF hB hS
  let L(z:ℂ):ℝ≥0∞:=∑' k,ENNReal.ofReal (kernelSample τ A δ F z k)
  have hL:Measurable L:=by
    apply Measurable.ennreal_tsum
    intro k
    apply Measurable.ennreal_ofReal
    unfold kernelSample
    fun_prop
  have hP:∀z, ENNReal.ofReal ((weightedValue A F z)^2)≤ENNReal.ofReal (K^2)*L z:=by
    intro z
    have H:=ENNReal.ofReal_le_ofReal (hLocal F hF hB hS z)
    rwa [ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_tsum_of_nonneg (kernelSample_nonneg _ _ _ _ _) (kernelSample_summable hδ.le hS z)] at H
  have hKInt:∀k,(∫⁻z:ℂ,ENNReal.ofReal (kernelSample τ A δ F z k))=
    ENNReal.ofReal ((samplingValue τ A F k)^2)*ENNReal.ofReal (gaussianMass δ):=by
    intro k
    have hE:(fun z:ℂ=>kernelSample τ A δ F z k)=fun z=>((samplingValue τ A F k)^2)*gaussianKernel δ (z-latticePoint τ k):=by
      funext z
      unfold kernelSample gaussianKernel
      rw [norm_sub_rev]
    simp_rw [show ∀ z:ℂ,kernelSample τ A δ F z k=(samplingValue τ A F k)^2*gaussianKernel δ (z-latticePoint τ k) from congrFun hE]
    simp_rw [ENNReal.ofReal_mul (sq_nonneg _)]
    rw [lintegral_const_mul (ENNReal.ofReal _) (by unfold gaussianKernel;fun_prop)]
    rw [lintegral_sub_right_eq_self (fun z:ℂ=>ENNReal.ofReal (gaussianKernel δ z)) (latticePoint τ k)]
    rw [gaussianMass,ofReal_integral_eq_lintegral_ofReal (gaussianKernel_integrable hδ) (Eventually.of_forall (fun _=> (Real.exp_pos _).le))]
  calc
    _≤∫⁻ z:ℂ,ENNReal.ofReal (K^2)*L z:=lintegral_mono hP
    _=ENNReal.ofReal (K^2)*(∫⁻ z:ℂ,L z):=lintegral_const_mul _ hL
    _=ENNReal.ofReal (K^2)*(∑' k,∫⁻z:ℂ,ENNReal.ofReal (kernelSample τ A δ F z k)):=by
      unfold L
      rw [lintegral_tsum (fun k=>?_)]
      exact (by unfold kernelSample;fun_prop : Measurable (fun z:ℂ=>ENNReal.ofReal (kernelSample τ A δ F z k))).aemeasurable
    _=_:=by
      simp_rw [hKInt]
      rw [ENNReal.tsum_mul_right,ENNReal.ofReal_mul (sq_nonneg _)]
      ring

end
end R366
