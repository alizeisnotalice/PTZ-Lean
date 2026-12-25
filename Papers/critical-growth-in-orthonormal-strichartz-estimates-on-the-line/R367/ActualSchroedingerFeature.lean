import R367.ActualTensor
import R367.DualTesting
import R367.FourierInverse
namespace R367
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical FourierTransform
noncomputable section
set_option maxHeartbeats 1600000

abbrev LineL2 := Lp ℂ 2 (volume : Measure ℝ)
abbrev ST := ℝ×ℝ

/-- Fourier-convention phase of the inverse heat-regularized Schrödinger
evaluation vector. Its conjugate against frequency input is
exp(-δξ²) exp(-4π²itξ²+2πixξ). -/
def timePhase (z : ST) (ξ : ℝ) : ℝ :=
  (4*Real.pi^2*z.1)*ξ^2 - (2*Real.pi*z.2)*ξ

def schrFeature (δ : ℝ) (z : ST) (ξ : ℝ) : ℂ :=
  Complex.exp ((-(δ*ξ^2):ℝ) + Complex.I*(timePhase z ξ : ℂ))

lemma feature_continuous (δ : ℝ) : Continuous (fun x:ST×ℝ=>schrFeature δ x.1 x.2) := by
  unfold schrFeature timePhase
  fun_prop

lemma feature_norm (δ : ℝ) (z : ST) (ξ : ℝ) :
    ‖schrFeature δ z ξ‖ = Real.exp (-δ*ξ^2) := by
  rw [schrFeature,Complex.norm_exp]
  simp [neg_mul,pow_two,Complex.mul_re]

lemma feature_mem (δ : ℝ) (hδ : 0<δ) (z : ST) : MemLp (schrFeature δ z) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm ((feature_continuous δ).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).2
  change Integrable (fun ξ:ℝ=>‖schrFeature δ z ξ‖^2)
  convert integrable_exp_neg_mul_sq (b:=2*δ) (by positivity : (0:ℝ)<2*δ) using 1
  funext ξ
  rw [feature_norm,← Real.exp_nat_mul]
  congr 1; push_cast; ring

def featureLp (δ : ℝ) (hδ : 0<δ) (z : ST) : LineL2 :=
  (feature_mem δ hδ z).toLp (schrFeature δ z)

lemma feature_norm_sq (δ : ℝ) (hδ : 0<δ) (z : ST) :
    ‖featureLp δ hδ z‖^2 = ∫ ξ : ℝ, Real.exp (-(2*δ)*ξ^2) := by
  unfold featureLp
  rw [lp_sq_norm]
  have hI := integrable_exp_neg_mul_sq (b:=2*δ) (by positivity)
  have he : (fun ξ:ℝ=>‖schrFeature δ z ξ‖ₑ^2) =
      (fun ξ=> ENNReal.ofReal (Real.exp (-(2*δ)*ξ^2))) := by
    funext ξ
    rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _),feature_norm,← Real.exp_nat_mul]
    congr 2; push_cast; ring
  rw [he,← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>Real.exp_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _=>by positivity)]

lemma featureLp_continuous (δ : ℝ) (hδ : 0<δ) : Continuous (featureLp δ hδ) := by
  rw [continuous_iff_continuousAt]
  intro z
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  have he (t:ST) : ‖featureLp δ hδ t-featureLp δ hδ z‖^2 =
      ∫ ξ:ℝ, ‖schrFeature δ t ξ-schrFeature δ z ξ‖^2 := by
    let f := schrFeature δ t
    let g := schrFeature δ z
    have hm : MemLp (f-g) 2 volume := (feature_mem δ hδ t).sub (feature_mem δ hδ z)
    have heq : featureLp δ hδ t-featureLp δ hδ z=hm.toLp (f-g) := by
      apply Lp.ext
      filter_upwards [Lp.coeFn_sub (featureLp δ hδ t) (featureLp δ hδ z),hm.coeFn_toLp,
        (feature_mem δ hδ t).coeFn_toLp,(feature_mem δ hδ z).coeFn_toLp] with ξ h1 h2 h3 h4
      simp [featureLp] at h1 h3 h4 ⊢ 
      rw [h1,h2,h3,h4]; rfl
    rw [heq,lp_sq_norm]
    have hI := (memLp_two_iff_integrable_sq_norm hm.1).1 hm
    have hnn : ∀ᵐ x:ℝ ∂volume, 0 ≤ ‖(f-g) x‖^2 := Eventually.of_forall (fun x:ℝ=>sq_nonneg ‖(f-g) x‖)
    simp_rw [← ofReal_norm,← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hI hnn,ENNReal.toReal_ofReal (integral_nonneg fun _=>sq_nonneg _)]
    rfl
  have hI := (integrable_exp_neg_mul_sq (b:=2*δ) (by positivity : (0:ℝ)<2*δ)).const_mul 4
  have hlim : Tendsto (fun t:ST=>∫ ξ:ℝ,‖schrFeature δ t ξ-schrFeature δ z ξ‖^2) (𝓝 z) (𝓝 0) := by
    have hh := tendsto_integral_filter_of_dominated_convergence (l:=𝓝 z)
      (μ:=volume) (F:=fun t:ST=>fun ξ:ℝ=>‖schrFeature δ t ξ-schrFeature δ z ξ‖^2)
      (f:=fun _ : ℝ=>0) (fun ξ:ℝ=>4*Real.exp (-(2*δ)*ξ^2))
      (Eventually.of_forall fun t=>((((feature_continuous δ).comp (continuous_const.prodMk continuous_id)).sub
       ((feature_continuous δ).comp (continuous_const.prodMk continuous_id))).norm.pow 2).aestronglyMeasurable)
      (Eventually.of_forall fun t=>Eventually.of_forall fun ξ=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        have hh := norm_sub_le (schrFeature δ t ξ) (schrFeature δ z ξ)
        rw [feature_norm,feature_norm] at hh
        have hpow := pow_le_pow_left₀ (norm_nonneg _) hh 2
        have he : Real.exp (-(2*δ)*ξ^2)=(Real.exp (-δ*ξ^2))^2 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
        change ‖schrFeature δ t ξ-schrFeature δ z ξ‖^2 ≤ 4*Real.exp (-(2*δ)*ξ^2)
        rw [he]
        nlinarith) hI
      (Eventually.of_forall fun ξ=>by
        have hC : Continuous (fun t:ST=>‖schrFeature δ t ξ-schrFeature δ z ξ‖^2) :=
          ((((feature_continuous δ).comp (continuous_id.prodMk continuous_const)).sub continuous_const).norm.pow 2)
        simpa using hC.continuousAt.tendsto (x:=z))
    simpa using hh
  have h := (Real.continuous_sqrt.tendsto 0).comp hlim
  simp only [Real.sqrt_zero] at h
  convert h using 1
  funext t
  change ‖featureLp δ hδ t-featureLp δ hδ z‖ = Real.sqrt (∫ ξ:ℝ, ‖schrFeature δ t ξ-schrFeature δ z ξ‖^2)
  rw [← he,Real.sqrt_sq (norm_nonneg _)]

/-- Positive-time regularizer against arbitrary actual frequency L² data. -/
def regularEvolution (δ : ℝ) (hδ : 0<δ) (f : LineL2) (z : ST) : ℂ :=
  inner ℂ (featureLp δ hδ z) f

lemma regularEvolution_continuous (δ : ℝ) (hδ : 0<δ) (f : LineL2) :
    Continuous (regularEvolution δ hδ f) := (featureLp_continuous δ hδ).inner continuous_const

/-- The true Gaussian kernel on the product of space-time evaluation points. -/
def featureKernel (δ : ℝ) (hδ : 0<δ) (z : ST×ST) : ℂ :=
  inner ℂ (featureLp δ hδ z.1) (featureLp δ hδ z.2)

lemma featureKernel_continuous (δ : ℝ) (hδ : 0<δ) :
    Continuous (featureKernel δ hδ) :=
  ((featureLp_continuous δ hδ).comp continuous_fst).inner ((featureLp_continuous δ hδ).comp continuous_snd)

def kernelD : ℝ := Real.sqrt ((4*Real.pi)⁻¹)

theorem featureKernel_bound (δ : ℝ) (hδ : 0<δ) (z : ST×ST) (hts : z.1.1 ≠ z.2.1) :
    ‖featureKernel δ hδ z‖^2 ≤ kernelD^2*|z.2.1-z.1.1|⁻¹ := by
  let τ := 4*Real.pi^2*(z.1.1-z.2.1)
  let r := 2*Real.pi*(z.1.2-z.2.2)
  let b : ℂ := (2*δ:ℝ)+Complex.I*(τ:ℂ)
  have hb : 0<b.re := by simp [b]; positivity
  have hτ : 0 < |τ| := abs_pos.2 (mul_ne_zero (by positivity) (sub_ne_zero.2 hts))
  unfold featureKernel featureLp
  rw [lp_inner_integral]
  have he : (fun ξ:ℝ=>schrFeature δ z.2 ξ*star (schrFeature δ z.1 ξ)) =
      (fun ξ:ℝ=>Complex.exp (Complex.I*(r:ℂ)*ξ)*Complex.exp (-b*(ξ:ℂ)^2)) := by
    funext ξ
    unfold schrFeature
    change Complex.exp _ * (starRingEnd ℂ) (Complex.exp _) = _
    rw [← Complex.exp_conj,← Complex.exp_add,← Complex.exp_add]
    congr 1
    simp [b,τ,r,timePhase,Complex.conj_I,map_ofNat]
    push_cast
    ring
  rw [he,fourierIntegral_gaussian hb]
  have hnorm : ‖Complex.exp (-(r:ℂ)^2/(4*b))‖ ≤ 1 := by
    have h := gaussian_factor_norm_le_one (δ:=2*δ) (τ:=τ) (r:=r) (by positivity)
    rw [Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg (Complex.exp (-(r:ℂ)^2/(4*b)))]
  have hb0 : b ≠ 0 := by intro h; rw [h] at hb; simp at hb
  have hbpos : 0<‖b‖ := norm_pos_iff.2 hb0
  have hbτ : |τ| ≤ ‖b‖ := by
    have h := Complex.abs_im_le_norm b
    simpa [b] using h
  rw [norm_mul,mul_pow,show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,
    Complex.norm_cpow_real,← Real.rpow_natCast _ (2:ℕ),← Real.rpow_mul (norm_nonneg _)]
  norm_num only [Nat.cast_ofNat,one_div,mul_inv_cancel₀,OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true,Real.rpow_one]
  have hsq : ‖Complex.exp (-(r:ℂ)^2/(4*b))‖^2 ≤ 1 := by nlinarith [norm_nonneg (Complex.exp (-(r:ℂ)^2/(4*b)))]
  calc
    _ ≤ ‖(Real.pi:ℂ)/b‖*1 := mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
    _ ≤ Real.pi/|τ| := by rw [mul_one,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]; exact div_le_div_of_nonneg_left Real.pi_pos.le hτ hbτ
    _ = _ := by
      unfold kernelD τ
      rw [Real.sq_sqrt (by positivity),abs_mul,abs_of_pos (by positivity : (0:ℝ)<4*Real.pi^2),abs_sub_comm]
      field_simp [Real.pi_ne_zero,ne_of_gt (abs_pos.2 (sub_ne_zero.2 hts.symm))]
      ring

end
end R367
