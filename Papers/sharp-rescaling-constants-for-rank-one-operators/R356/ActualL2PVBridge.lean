import R356.ActualHigherL2
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace FourierTransform
noncomputable section
set_option maxHeartbeats 2900000

/-- Pointwise convergence of a uniformly bounded sequence of symbols yields
strong convergence on actual Euclidean L². -/
theorem multiplier_strong_tendsto {d:ℕ} (m:ℕ→Space d→ℂ) (M:Space d→ℂ)
    (hm:∀ n,Measurable (m n)) (hM:Measurable M)
    (hb:∀ n x,‖m n x‖≤1) (hB:∀ x,‖M x‖≤1)
    (hT:∀ x,Tendsto (fun n=>m n x) atTop (𝓝 (M x))) (F:L2Space d):
    Tendsto (fun n=>frequencyMultiply (m n) (hm n) (hb n) F) atTop
      (𝓝 (frequencyMultiply M hM hB F)):=by
  let U:=fun n=>frequencyMultiply (m n) (hm n) (hb n) F
  let V:=frequencyMultiply M hM hB F
  have hNorm (n:ℕ):‖U n-V‖^2=∫ x:Space d,‖(m n x-M x)*F x‖^2:=by
    rw [l2_norm_sq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (U n) V,frequencyMultiply_ae (m n) (hm n) (hb n) F,
      frequencyMultiply_ae M hM hB F] with x h1 h2 h3
    rw [h1,Pi.sub_apply,h2,h3,sub_mul]
  have hG:Integrable (fun x:Space d=>4*‖F x‖^2):=(l2_norm_sq_integrable F).const_mul _
  have hI:Tendsto (fun n=>∫ x:Space d,‖(m n x-M x)*F x‖^2) atTop (𝓝 0):=by
    have h:=tendsto_integral_of_dominated_convergence (μ:=volume) (F:=fun n x=>‖(m n x-M x)*F x‖^2)
      (f:=fun _=>0) (fun x=>4*‖F x‖^2)
      (fun n=>(((hm n).sub hM).aestronglyMeasurable.mul (Lp.aestronglyMeasurable F)).norm.pow 2)
      hG (fun n=>Eventually.of_forall (fun x=>by
        change |‖(m n x-M x)*F x‖^2|≤4*‖F x‖^2
        rw [abs_of_nonneg (sq_nonneg _),norm_mul]
        have h:‖m n x-M x‖≤2:=(norm_sub_le _ _).trans (by linarith [hb n x,hB x])
        calc
          _≤(2*‖F x‖)^2:=pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h (norm_nonneg _)) _
          _=_:=by ring))
      (Eventually.of_forall (fun x=>by simpa using ((((hT x).sub (tendsto_const_nhds : Tendsto (fun _:ℕ=>M x) atTop (𝓝 (M x)))).mul_const (F x)).norm).pow 2))
    simpa using h
  have hPow:Tendsto (fun n=>‖U n-V‖^2) atTop (𝓝 0):=hI.congr (fun n=>(hNorm n).symm)
  have hS:=Real.continuous_sqrt.continuousAt.tendsto.comp hPow
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using hS

lemma bounded_input_convolution_memLp {d:ℕ} {k f:Space d→ℂ}
    (hk:Integrable k) (hkM:Measurable k) (hf:Integrable f) (hfM:Measurable f)
    {C:ℝ} (hC:∀ x,‖f x‖≤C):MemLp (convolution k f) 2 volume:=by
  have hI:=convolution_integrable hk hkM hf hfM
  have hBound (x:Space d):‖convolution k f x‖≤C*(∫ z,‖k z‖):=by
    unfold R248.Actual.convolution
    rw [←integral_const_mul]
    apply norm_integral_le_of_norm_le (hk.norm.const_mul _)
    exact Eventually.of_forall (fun z=>by rw [norm_mul,mul_comm C];exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
  rw [memLp_two_iff_integrable_sq_norm hI.aestronglyMeasurable]
  apply (hI.norm.const_mul (C*∫ z,‖k z‖)).mono' (hI.aestronglyMeasurable.norm.pow 2)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),pow_two]
  exact mul_le_mul_of_nonneg_right (hBound x) (norm_nonneg _)

theorem physicalPV_eq_actualL2 {d k:ℕ} (hd:0<d) (hk:0<k) {P:Space d→ℝ} (hP:SphereHarmonic k P)
    (hbd:∀ x,‖harmonicMultiplier k P x‖≤1) {f:Space d→ℂ} (hf:ContDiff ℝ 1 f)
    (hI:Integrable f) (hF:MemLp f 2 volume) (hBound:∃ C:ℝ,∀ y,‖f y‖≤C):
    (higherScalarCLM k P hP.1.smooth.continuous hbd (hF.toLp f))=ᵐ[volume] physicalScalarPV k P f:=by
  obtain ⟨C,hC⟩:=hBound
  let kn:=fun n=>timeKernel k P n
  have hknI (n:ℕ):Integrable (kn n):=timeKernel_integrable hd hP.1 n
  have hknM (n:ℕ):Measurable (kn n):=timeKernel_measurable k hP.1.smooth.continuous n
  have hconv (n:ℕ):MemLp (convolution (kn n) f) 2 volume:=
    bounded_input_convolution_memLp (hknI n) (hknM n) hI hf.continuous.measurable hC
  let U:=fun n=>(hconv n).toLp (convolution (kn n) f)
  let F:=R493.actualFourierL2 d (hF.toLp f)
  let M:=harmonicMultiplier k P
  let m:=fun n=>𝓕 (kn n)
  have hm (n:ℕ):Measurable (m n):=
    (VectorFourier.fourierIntegral_continuous (L:=innerₗ (Space d)) Real.continuous_fourierChar continuous_inner
      (hknI n)).measurable
  have hb (n:ℕ) (x:Space d):‖m n x‖≤1:=(timeKernel_fourier_norm_le hd hk hP n x).trans (hbd x)
  have hEq (n:ℕ):R493.actualFourierL2 d (U n)=frequencyMultiply (m n) (hm n) (hb n) F:=by
    apply Lp.ext
    filter_upwards [actualFourier_forward_ae (convolution_integrable (hknI n) (hknM n) hI hf.continuous.measurable)
          (hconv n),actualFourier_forward_ae hI hF,frequencyMultiply_ae (m n) (hm n) (hb n) F] with x h1 h2 h3
    rw [←h1,h3,←h2,convolution_fourier (hknI n) (hknM n) hI hf.continuous.measurable]
  have hT:=multiplier_strong_tendsto m M hm (harmonicMultiplier_measurable k hP.1.smooth.continuous)
    hb hbd (timeKernel_fourier_tendsto hd hk hP) F
  have hL:Tendsto U atTop (𝓝 (higherScalarCLM k P hP.1.smooth.continuous hbd (hF.toLp f))):=by
    have h:=((R493.actualFourierL2 d).symm.continuous.continuousAt.tendsto.comp hT)
    apply h.congr'
    exact Eventually.of_forall (fun n=>by change (R493.actualFourierL2 d).symm (frequencyMultiply (m n) (hm n) (hb n) F)=U n;rw [←hEq n,LinearIsometryEquiv.symm_apply_apply])
  obtain ⟨a,ha,hAE⟩:=(tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  have hAll:∀ᵐ x ∂(volume:Measure (Space d)),∀ n:ℕ,U (a n) x=convolution (kn (a n)) f x:=by
    rw [ae_all_iff]
    exact fun n=>(hconv (a n)).coeFn_toLp
  filter_upwards [hAE,hAll] with x hx hAllx
  simp_rw [hAllx] at hx
  have hPt:Tendsto (fun n=>convolution (kn (a n)) f x) atTop (𝓝 (physicalScalarPV k P f x)):=
    (timeKernel_conv_tendsto_PV hd hk hP hf hI ⟨C,hC⟩ x).comp ha.tendsto_atTop
  exact tendsto_nhds_unique hx hPt

#print axioms physicalPV_eq_actualL2
end
end R356.Actual
