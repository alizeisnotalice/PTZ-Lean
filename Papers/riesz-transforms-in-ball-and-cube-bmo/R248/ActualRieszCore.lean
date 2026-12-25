import R493.FourierCore

/-! The genuine Euclidean Riesz transforms on complex Lebesgue L²,
built from the actual Fourier isometry (2π convention) and actual
bounded coordinate multipliers. -/
namespace R248.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 2500000
abbrev Space (d:ℕ):=R493.DVec d
abbrev L2Space (d:ℕ):=R493.ActualL2 d

def multiplier {d:ℕ} (j:Fin d) (ξ:Space d):ℂ:=
  -(Complex.I)*((ξ j/‖ξ‖:ℝ):ℂ)

theorem multiplier_measurable {d:ℕ} (j:Fin d):Measurable (multiplier j):=by
  exact measurable_const.mul (Complex.measurable_ofReal.comp
    ((EuclideanSpace.proj j).measurable.div continuous_norm.measurable))

theorem multiplier_norm {d:ℕ} (j:Fin d) (ξ:Space d):
    ‖multiplier j ξ‖=‖ξ j‖/‖ξ‖:=by
  simp [multiplier,norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_nonneg (norm_nonneg ξ)]

theorem multiplier_norm_le_one {d:ℕ} (j:Fin d) (ξ:Space d):‖multiplier j ξ‖≤1:=by
  rw [multiplier_norm]
  by_cases h:‖ξ‖=0
  · simp [h]
  · exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg ξ) (Ne.symm h))).mpr (by simpa using PiLp.norm_apply_le ξ j)

theorem multiplier_conj {d:ℕ} (j:Fin d) (ξ:Space d):
    star (multiplier j ξ)= -multiplier j ξ:=by
  simp [multiplier]

theorem multiplier_vector_sq_le {d:ℕ} (ξ:Space d):∑ j:Fin d,‖multiplier j ξ‖^2≤1:=by
  simp only [multiplier_norm,div_pow,←Finset.sum_div]
  rw [←PiLp.norm_sq_eq_of_L2 (fun _:Fin d=>ℝ) ξ]
  by_cases h:‖ξ‖=0
  · simp [h]
  · rw [div_self (pow_ne_zero _ h)]

def multiplyMemLp {d:ℕ} {m:Space d→ℂ} (hm:Measurable m) (hbd:∀ ξ,‖m ξ‖≤1)
    (f:L2Space d):MemLp (fun ξ=>m ξ*f ξ) 2 volume :=
  (Lp.memLp f).mono (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun ξ=>by rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) (hbd ξ))

def frequencyMultiply {d:ℕ} (m:Space d→ℂ) (hm:Measurable m) (hbd:∀ ξ,‖m ξ‖≤1)
    (f:L2Space d):L2Space d :=
  (multiplyMemLp hm hbd f).toLp (fun ξ=>m ξ*f ξ)

theorem frequencyMultiply_ae {d:ℕ} (m:Space d→ℂ) (hm:Measurable m) (hbd:∀ ξ,‖m ξ‖≤1)
    (f:L2Space d):frequencyMultiply m hm hbd f=ᵐ[volume] fun ξ=>m ξ*f ξ:=
  (multiplyMemLp hm hbd f).coeFn_toLp

theorem frequencyMultiply_norm_le {d:ℕ} (m:Space d→ℂ) (hm:Measurable m) (hbd:∀ ξ,‖m ξ‖≤1)
    (f:L2Space d):‖frequencyMultiply m hm hbd f‖≤‖f‖:=by
  rw [←one_mul ‖f‖]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [frequencyMultiply_ae m hm hbd f] with ξ hx
  rw [hx,norm_mul,one_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hbd ξ)

def frequencyMultiplyLinear {d:ℕ} (m:Space d→ℂ) (hm:Measurable m) (hbd:∀ ξ,‖m ξ‖≤1):
    L2Space d →ₗ[ℂ] L2Space d where
  toFun:=frequencyMultiply m hm hbd
  map_add' f g:=by
    apply Lp.ext
    filter_upwards [frequencyMultiply_ae m hm hbd (f+g),Lp.coeFn_add f g,
      frequencyMultiply_ae m hm hbd f,frequencyMultiply_ae m hm hbd g,
      Lp.coeFn_add (frequencyMultiply m hm hbd f) (frequencyMultiply m hm hbd g)] with x h1 h2 h3 h4 h5
    rw [h1,h5,h2,Pi.add_apply,Pi.add_apply,h3,h4,mul_add]
  map_smul' c f:=by
    apply Lp.ext
    filter_upwards [frequencyMultiply_ae m hm hbd (c • f),Lp.coeFn_smul c f,
      frequencyMultiply_ae m hm hbd f,Lp.coeFn_smul c (frequencyMultiply m hm hbd f)] with x h1 h2 h3 h4
    change frequencyMultiply m hm hbd (c • f) x=(c • frequencyMultiply m hm hbd f) x
    rw [h1,h4,h2,Pi.smul_apply,Pi.smul_apply,h3,smul_eq_mul,smul_eq_mul]
    ring

def frequencyMultiplyCLM {d:ℕ} (m:Space d→ℂ) (hm:Measurable m) (hbd:∀ ξ,‖m ξ‖≤1):
    L2Space d →L[ℂ] L2Space d:=
  (frequencyMultiplyLinear m hm hbd).mkContinuous 1 (fun f=>by simpa using frequencyMultiply_norm_le m hm hbd f)

def rieszCLM {d:ℕ} (j:Fin d):L2Space d →L[ℂ] L2Space d:=
  ((R493.actualFourierL2 d).symm.toLinearIsometry.toContinuousLinearMap).comp
    ((frequencyMultiplyCLM (multiplier j) (multiplier_measurable j) (multiplier_norm_le_one j)).comp
      (R493.actualFourierL2 d).toLinearIsometry.toContinuousLinearMap)

def riesz {d:ℕ} (j:Fin d) (f:L2Space d):L2Space d:=rieszCLM j f

theorem riesz_fourier {d:ℕ} (j:Fin d) (f:L2Space d):
    R493.actualFourierL2 d (riesz j f)=frequencyMultiply (multiplier j) (multiplier_measurable j) (multiplier_norm_le_one j)
      (R493.actualFourierL2 d f):=by
  change R493.actualFourierL2 d ((R493.actualFourierL2 d).symm _)=_
  exact LinearIsometryEquiv.apply_symm_apply _ _

theorem riesz_norm_le {d:ℕ} (j:Fin d) (f:L2Space d):‖riesz j f‖≤‖f‖:=by
  rw [←(R493.actualFourierL2 d).norm_map (riesz j f),riesz_fourier,←(R493.actualFourierL2 d).norm_map f]
  exact frequencyMultiply_norm_le _ _ _ _

theorem riesz_skew_adjoint {d:ℕ} (j:Fin d) (f g:L2Space d):
    inner ℂ (riesz j f) g= -inner ℂ f (riesz j g):=by
  rw [←(R493.actualFourierL2 d).inner_map_map (riesz j f) g,
    ←(R493.actualFourierL2 d).inner_map_map f (riesz j g),riesz_fourier,riesz_fourier,
    L2.inner_def,L2.inner_def,←integral_neg]
  apply integral_congr_ae
  filter_upwards [frequencyMultiply_ae (multiplier j) (multiplier_measurable j) (multiplier_norm_le_one j)
      (R493.actualFourierL2 d f),
    frequencyMultiply_ae (multiplier j) (multiplier_measurable j) (multiplier_norm_le_one j)
      (R493.actualFourierL2 d g)] with x h1 h2
  rw [h1,h2,RCLike.inner_apply,RCLike.inner_apply,map_mul]
  have H:starRingEnd ℂ (multiplier j x)= -multiplier j x:=multiplier_conj j x
  rw [H]
  ring

theorem l2_norm_sq_integral {d:ℕ} (f:L2Space d):‖f‖^2=∫ x,‖f x‖^2:=by
  rw [norm_sq_eq_re_inner (𝕜:=ℂ),L2.inner_def,←integral_re (L2.integrable_inner (𝕜:=ℂ) f f)]
  apply integral_congr_ae
  exact Eventually.of_forall fun x=>by change RCLike.re (inner ℂ (f x) (f x))=‖f x‖^2;rw [inner_self_eq_norm_sq_to_K];change ((↑‖f x‖:ℂ)^2).re=‖f x‖^2;rw [←Complex.ofReal_pow,Complex.ofReal_re]

theorem l2_norm_sq_integrable {d:ℕ} (f:L2Space d):Integrable (fun x=>‖f x‖^2):=by
  apply ((L2.integrable_inner (𝕜:=ℂ) f f).re).congr
  exact Eventually.of_forall fun x=>by change RCLike.re (inner ℂ (f x) (f x))=‖f x‖^2;rw [inner_self_eq_norm_sq_to_K];change ((↑‖f x‖:ℂ)^2).re=‖f x‖^2;rw [←Complex.ofReal_pow,Complex.ofReal_re]

theorem finite_l2_vector_energy {d:ℕ} {ι:Type*} [Fintype ι] (f:ι→L2Space d):
    ∑ i,‖f i‖^2=∫ x,∑ i,‖f i x‖^2:=by
  classical
  rw [integral_finset_sum _ (fun i _=>l2_norm_sq_integrable (f i))]
  exact Finset.sum_congr rfl (fun i _=>l2_norm_sq_integral (f i))

theorem riesz_vector_energy_le {d:ℕ} (f:L2Space d):∑ j:Fin d,‖riesz j f‖^2≤‖f‖^2:=by
  classical
  let F:=R493.actualFourierL2 d f
  let u:Fin d→L2Space d:=fun j=>frequencyMultiply (multiplier j) (multiplier_measurable j) (multiplier_norm_le_one j) F
  have he:∀ j,‖riesz j f‖=‖u j‖:=by
    intro j
    rw [←(R493.actualFourierL2 d).norm_map (riesz j f),riesz_fourier]
  have hF:‖f‖=‖F‖:=(R493.actualFourierL2 d).norm_map f |>.symm
  simp only [he,hF]
  rw [finite_l2_vector_energy,l2_norm_sq_integral]
  apply integral_mono_ae (integrable_finset_sum _ (fun _ _=>l2_norm_sq_integrable _)) (l2_norm_sq_integrable F)
  have hAE:∀ᵐ x ∂(volume:Measure (Space d)),∀ j,u j x=multiplier j x*F x:=by
    rw [ae_all_iff]
    exact fun j=>frequencyMultiply_ae _ _ _ _
  filter_upwards [hAE] with x hx
  simp only [hx,norm_mul,mul_pow,←Finset.sum_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) (multiplier_vector_sq_le x)

end
end R248.Actual
