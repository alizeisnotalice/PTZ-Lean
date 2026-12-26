import R356.ActualPVIntegrable
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2600000

def truncKernelScalar {d:ℕ} (k:ℕ) (P:Space d→ℝ) (ε:ℝ) (z:Space d):ℂ:=
  {z:Space d|ε<‖z‖}.indicator (kernelScalar k P) z

def physicalScalarTrunc {d:ℕ} (k:ℕ) (P:Space d→ℝ) (f:Space d→ℂ) (ε:ℝ) (x:Space d):ℂ:=
  ∫ z,truncKernelScalar k P ε z*f (x-z)

def physicalScalarPV {d:ℕ} (k:ℕ) (P:Space d→ℝ) (f:Space d→ℂ) (x:Space d):ℂ:=
  ∫ z,kernelScalar k P z*pvSub f x z

lemma truncKernel_measurable {d:ℕ} (k:ℕ) {P:Space d→ℝ} (hP:Continuous P) (ε:ℝ):
    Measurable (truncKernelScalar k P ε):=
  (kernelScalar_measurable k hP).indicator (measurableSet_lt measurable_const measurable_norm)

lemma truncKernel_le {d:ℕ} (k:ℕ) (P:Space d→ℝ) (ε:ℝ) (z:Space d):
    ‖truncKernelScalar k P ε z‖≤‖kernelScalar k P z‖:=by
  unfold truncKernelScalar
  by_cases h:ε<‖z‖
  · rw [indicator_of_mem (show z∈{z:Space d|ε<‖z‖} from h)]
  · rw [indicator_of_notMem (show z∉{z:Space d|ε<‖z‖} from h),norm_zero];positivity

lemma physicalScalarTrunc_integrable {d k:ℕ} (hd:0<d) (hk:0<k) {P:Space d→ℝ} (hP:SphereHom k P)
    {f:Space d→ℂ} (hf:Continuous f) (hI:Integrable f) {ε:ℝ} (hε:0<ε) (x:Space d):
    Integrable (fun z=>truncKernelScalar k P ε z*f (x-z)):=by
  obtain ⟨C,hC,hB⟩:=kernelScalar_bound hd hk hP
  refine ((hI.norm.comp_sub_left x).const_mul (C/ε^d)).mono'
    ((truncKernel_measurable k hP.smooth.continuous ε).mul (hf.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable ?_
  filter_upwards with z
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  unfold truncKernelScalar
  by_cases h:ε<‖z‖
  · rw [indicator_of_mem (show z∈{z:Space d|ε<‖z‖} from h)]
    exact (hB z).trans (div_le_div_of_nonneg_left hC.le (pow_pos hε _) (pow_le_pow_left₀ hε.le h.le _))
  · rw [indicator_of_notMem (show z∉{z:Space d|ε<‖z‖} from h),norm_zero];positivity

lemma physicalScalarTrunc_eq_sub {d k:ℕ} (hd:0<d) (hk:0<k) {P:Space d→ℝ} (hP:SphereHarmonic k P)
    {f:Space d→ℂ} (hf:Continuous f) (hI:Integrable f) {ε:ℝ} (hε:0<ε) (x:Space d):
    physicalScalarTrunc k P f ε x=∫ z,truncKernelScalar k P ε z*pvSub f x z:=by
  let S:Set (Space d):={z|ε<‖z‖ ∧ ‖z‖≤1}
  have hM:MeasurableSet S:=(measurableSet_lt measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
  have hF:(fun z=>truncKernelScalar k P ε z*pvSub f x z)=fun z=>
      truncKernelScalar k P ε z*f (x-z)-S.indicator (kernelScalar k P) z*f x:=by
    funext z
    unfold pvSub truncKernelScalar
    by_cases h1:ε<‖z‖ <;> by_cases h2:‖z‖≤1 <;>
      simp [S,h1,h2,mem_closedBall,dist_zero_right,mul_sub]
  rw [hF,integral_sub (physicalScalarTrunc_integrable hd hk hP.1 hf hI hε x)
    (((integrable_indicator_iff hM).mpr (truncated_kernel_integrable hd hk hP.1 hε)).mul_const _),
    integral_mul_const,integral_indicator hM,truncated_kernel_cancel hd hk hP hε,zero_mul,sub_zero]
  rfl

/-- The actual ε-truncations converge to the honest absolutely integrable
cancellation formula at every point for smooth integrable inputs. -/
theorem physicalScalarPV_tendsto {d k:ℕ} (hd:0<d) (hk:0<k) {P:Space d→ℝ} (hP:SphereHarmonic k P)
    {f:Space d→ℂ} (hf:ContDiff ℝ 1 f) (hI:Integrable f) (x:Space d):
    Tendsto (fun ε:ℝ=>physicalScalarTrunc k P f ε x) (𝓝[>] (0:ℝ)) (𝓝 (physicalScalarPV k P f x)):=by
  obtain ⟨B,hB,hBd⟩:=pvSub_dominating hd hk hP.1 hf hI x
  unfold physicalScalarPV
  have hA:Tendsto (fun ε:ℝ=>∫ z,truncKernelScalar k P ε z*pvSub f x z) (𝓝[>] (0:ℝ))
      (𝓝 (∫ z,kernelScalar k P z*pvSub f x z)):=by
    apply tendsto_integral_filter_of_dominated_convergence B
    · exact Eventually.of_forall (fun ε=>((truncKernel_measurable k hP.1.smooth.continuous ε).mul
        (pvSub_measurable hf.continuous x)).aestronglyMeasurable)
    · exact Eventually.of_forall (fun ε=>Eventually.of_forall (fun z=>by
        calc
          ‖truncKernelScalar k P ε z*pvSub f x z‖≤‖kernelScalar k P z*pvSub f x z‖:=by
            rw [norm_mul,norm_mul];exact mul_le_mul_of_nonneg_right (truncKernel_le k P ε z) (norm_nonneg _)
          _≤B z:=hBd z))
    · exact hB
    · exact Eventually.of_forall (fun z=>by
        by_cases hz:z=0
        · subst z
          have he:kernelScalar k P (0:Space d)=0:=by simp [kernelScalar,zero_pow (by omega:d+k≠0)]
          simp [truncKernelScalar,Set.indicator_apply,he,tendsto_const_nhds]
        · have hEv:∀ᶠ ε:ℝ in 𝓝[>] (0:ℝ),ε<‖z‖:=
            mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (norm_pos_iff.mpr hz))
          exact tendsto_const_nhds.congr' (hEv.mono (fun ε hε=>by change kernelScalar k P z*pvSub f x z=truncKernelScalar k P ε z*pvSub f x z;unfold truncKernelScalar;rw [indicator_of_mem (show z∈{z:Space d|ε<‖z‖} from hε)])))
  apply hA.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (physicalScalarTrunc_eq_sub hd hk hP hf.continuous hI hε x).symm

lemma timeKernel_conv_eq_sub {d k:ℕ} (hd:0<d) (hk:0<k) {P:Space d→ℝ} (hP:SphereHarmonic k P)
    {f:Space d→ℂ} (hf:Continuous f) (hBound:∃ C:ℝ,∀ y,‖f y‖≤C) (x:Space d) (n:ℕ):
    (∫ z,timeKernel k P n z*f (x-z))=∫ z,timeKernel k P n z*pvSub f x z:=by
  obtain ⟨C,hC⟩:=hBound
  have hI:=timeKernel_integrable hd hP.1 n
  have h1:Integrable (fun z=>timeKernel k P n z*f (x-z)):=
    (hI.norm.const_mul C).mono' ((timeKernel_measurable k hP.1.smooth.continuous n).mul (hf.measurable.comp
      (measurable_const.sub measurable_id))).aestronglyMeasurable
      (Eventually.of_forall (fun z=>by rw [norm_mul];simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hC (x-z)) (norm_nonneg (timeKernel k P n z))))
  have h2:Integrable (fun z=>(closedBall (0:Space d) 1).indicator (timeKernel k P n) z*f x):=
    (hI.indicator (show MeasurableSet (closedBall (0:Space d) 1) from measurableSet_closedBall)).mul_const _
  have he:(fun z=>timeKernel k P n z*pvSub f x z)=fun z=>
      timeKernel k P n z*f (x-z)-(closedBall (0:Space d) 1).indicator (timeKernel k P n) z*f x:=by
    funext z
    unfold pvSub
    by_cases hz:z∈closedBall (0:Space d) 1 <;> simp [hz,mul_sub]
  rw [he,integral_sub h1 h2,integral_mul_const,integral_indicator measurableSet_closedBall,timeKernel_cancel hd hk hP n,zero_mul,sub_zero]

/-- Gaussian time cutoffs and actual geometric principal values agree in
the pointwise limit. The proof uses the same integrable cancellation. -/
theorem timeKernel_conv_tendsto_PV {d k:ℕ} (hd:0<d) (hk:0<k) {P:Space d→ℝ} (hP:SphereHarmonic k P)
    {f:Space d→ℂ} (hf:ContDiff ℝ 1 f) (hI:Integrable f) (hBound:∃ C:ℝ,∀ y,‖f y‖≤C) (x:Space d):
    Tendsto (fun n=>∫ z,timeKernel k P n z*f (x-z)) atTop (𝓝 (physicalScalarPV k P f x)):=by
  simp_rw [timeKernel_conv_eq_sub hd hk hP hf.continuous hBound x]
  obtain ⟨B,hB,hBd⟩:=pvSub_dominating hd hk hP.1 hf hI x
  unfold physicalScalarPV
  apply tendsto_integral_of_dominated_convergence B
  · intro n
    exact ((timeKernel_measurable k hP.1.smooth.continuous n).mul (pvSub_measurable hf.continuous x)).aestronglyMeasurable
  · exact hB
  · intro n
    exact Eventually.of_forall (fun z=>by
      calc
        ‖timeKernel k P n z*pvSub f x z‖≤‖kernelScalar k P z*pvSub f x z‖:=by
          rw [norm_mul,norm_mul]
          exact mul_le_mul_of_nonneg_right (timeKernel_norm_le hd hk hP.1 n z) (norm_nonneg _)
        _≤B z:=hBd z)
  · exact Eventually.of_forall (fun z=>(timeKernel_tendsto hd hk hP.1 z).mul_const _)

end
end R356.Actual
