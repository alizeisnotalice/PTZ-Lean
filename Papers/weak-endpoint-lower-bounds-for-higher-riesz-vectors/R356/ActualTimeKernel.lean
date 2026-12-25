import R356.ActualGammaIntegral
import R356.ActualRieszKernel
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 2800000

def timeWeight (d k:ℕ) (t:ℝ):ℝ:=t^(((d:ℝ)+(k:ℝ))/2-1)/(Real.pi^((d:ℝ)/2)*Real.Gamma ((k:ℝ)/2))

def timeGaussian {d:ℕ} (f:Space d→ℝ) (t:ℝ) (x:Space d):ℂ:=
  (f x:ℂ)*Complex.exp (-(t:ℂ)*(‖x‖:ℂ)^2)

def timeCore {d:ℕ} (k:ℕ) (f:Space d→ℝ) (t:ℝ) (x:Space d):ℂ:=
  (timeWeight d k t:ℂ)*timeGaussian f t x

def timeKernel {d:ℕ} (k:ℕ) (f:Space d→ℝ) (n:ℕ) (x:Space d):ℂ:=
  ∫ t in timeCut n,timeCore k f t x

lemma timeWeight_nonneg {d k:ℕ} (hk:0<k) {t:ℝ} (ht:0<t):
    0≤timeWeight d k t:=by
  unfold timeWeight
  positivity

lemma timeWeight_int (d k n:ℕ):IntegrableOn (timeWeight d k) (timeCut n):=by
  apply ContinuousOn.integrableOn_compact (isCompact_Icc)
  unfold timeWeight
  exact (continuous_id.continuousOn.rpow_const (fun t ht=>Or.inl (timeCut_subset n ht).out.ne')).div_const _

lemma timeCore_continuous_measurable {d:ℕ} (k:ℕ) {f:Space d→ℝ} (hf:Continuous f):
    Measurable (fun p:ℝ×Space d=>timeCore k f p.1 p.2):=by
  unfold timeCore timeGaussian timeWeight
  have hT:Measurable (fun t:ℝ=>t^(((d:ℝ)+(k:ℝ))/2-1)/(Real.pi^((d:ℝ)/2)*Real.Gamma ((k:ℝ)/2))):= (measurable_id.pow_const _).div measurable_const
  exact ((Complex.continuous_ofReal.measurable.comp (hT.comp measurable_fst)).mul
    ((Complex.continuous_ofReal.measurable.comp (hf.measurable.comp measurable_snd)).mul (by fun_prop)))

theorem timeCore_product_integrable {d k:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:SphereHom k f) (n:ℕ):
    Integrable (fun p:ℝ×Space d=>timeCore k f p.1 p.2) ((volume.restrict (timeCut n)).prod volume):=by
  let a:ℝ:=1/((n:ℝ)+1)
  have ha:0<a:=by unfold a;positivity
  let H:=fun x:Space d=>Real.exp (-a*‖x‖^2)*|f x|
  have hH:Integrable H:=by
    have h:=shifted_gaussian_integrable hd hf 0 ha
    simp only [zero_add] at h
    apply h.norm.congr
    exact Eventually.of_forall (fun x=>by change ‖Real.exp (-a*‖x‖^2)*f x‖=H x;unfold H;rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)])
  have hI:Integrable (fun p:ℝ×Space d=>‖timeWeight d k p.1‖*H p.2) ((volume.restrict (timeCut n)).prod volume):=
    (timeWeight_int d k n).norm.mul_prod hH
  refine hI.mono' (timeCore_continuous_measurable k hf.smooth.continuous).aestronglyMeasurable ?_
  have hA:∀ᵐ p:ℝ×Space d ∂((volume.restrict (timeCut n)).prod volume),p.1∈timeCut n:=by
    rw [Measure.ae_prod_iff_ae_ae (show MeasurableSet {p:ℝ×Space d|p.1∈timeCut n} from measurable_fst (timeCut_measurable n))]
    filter_upwards [ae_restrict_mem (timeCut_measurable n)] with t ht
    exact Eventually.of_forall (fun _=>ht)
  filter_upwards [hA] with p hp
  have ht:a≤p.1:=hp.1
  unfold timeCore timeGaussian H
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp]
  have he: (-(p.1:ℂ)*(‖p.2‖:ℂ)^2).re= -p.1*‖p.2‖^2:=by
    rw [show -(p.1:ℂ)*(‖p.2‖:ℂ)^2=(((-p.1)*‖p.2‖^2:ℝ):ℂ) by push_cast;ring,Complex.ofReal_re]
  rw [he]
  have hE:Real.exp (-p.1*‖p.2‖^2)≤Real.exp (-a*‖p.2‖^2):=by
    rw [Real.exp_le_exp];nlinarith [mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg ‖p.2‖)]
  calc
    _≤|timeWeight d k p.1| * (|f p.2| * Real.exp (-a*‖p.2‖^2)):=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE (abs_nonneg _)) (abs_nonneg _)
    _=_:=by ring

lemma timeKernel_integrable {d k:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:SphereHom k f) (n:ℕ):
    Integrable (timeKernel k f n):=(timeCore_product_integrable hd hf n).integral_prod_right

/-- Fubini on actual compact positive time cutoffs of the harmonic kernel. -/
theorem timeKernel_fourier_integral {d k:ℕ} (hd:0<d) {f:Space d→ℝ} (hf:SphereHarmonic k f) (n:ℕ)
    (w:Space d):
    𝓕 (timeKernel k f n) w =
      ∫ t in timeCut n,(timeWeight d k t:ℂ)*𝓕 (timeGaussian f t) w:=by
  let phase:=fun x:Space d=>Complex.exp (↑(-2*Real.pi*⟪x,w⟫_ℝ)*Complex.I)
  have hPhase:Continuous phase:=by unfold phase;fun_prop
  have hPN (x:Space d):‖phase x‖=1:=by
    unfold phase
    rw [Complex.norm_exp]
    simp
  have hI:Integrable (fun p:ℝ×Space d=>phase p.2*timeCore k f p.1 p.2) ((volume.restrict (timeCut n)).prod volume):=by
    refine (timeCore_product_integrable hd hf.1 n).norm.mono'
      ((hPhase.measurable.comp measurable_snd).mul (timeCore_continuous_measurable k hf.1.smooth.continuous)).aestronglyMeasurable ?_
    exact Eventually.of_forall (fun p=>by rw [norm_mul,hPN,one_mul])
  rw [Real.fourierIntegral_eq']
  have hL:(∫ x:Space d,Complex.exp (↑(-2*Real.pi*⟪x,w⟫_ℝ)*Complex.I) • timeKernel k f n x)=
      ∫ x:Space d,∫ t in timeCut n,phase x*timeCore k f t x:=by
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change phase x*(∫ t in timeCut n,timeCore k f t x)=(∫ t in timeCut n,phase x*timeCore k f t x)
    rw [integral_const_mul]
  rw [hL,←integral_prod_symm _ hI,integral_prod _ hI]
  apply setIntegral_congr_fun (timeCut_measurable n)
  intro t ht
  change (∫ x:Space d,phase x*timeCore k f t x)=(timeWeight d k t:ℂ)*𝓕 (timeGaussian f t) w
  rw [Real.fourierIntegral_eq']
  change (∫ x:Space d,phase x*((timeWeight d k t:ℂ)*timeGaussian f t x))=
    (timeWeight d k t:ℂ)*(∫ x:Space d,phase x*timeGaussian f t x)
  rw [←integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall (fun _=>by ring)

end
end R356.Actual
