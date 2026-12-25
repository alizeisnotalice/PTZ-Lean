import R356.ActualTimeMultiplier
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2100000

lemma harmonic_sphere_mean_zero {d k:ℕ} (hd:0<d) (hk:0<k) {f:Space d→ℝ} (hf:SphereHarmonic k f):
    ∫ u:UnitSphere d,f u.1 ∂sphereSurface d=0:=by
  rw [sphereSurface_integral_eq hd]
  have h:=harmonic_mean_value hd hf 0 (r:=1) zero_le_one
  simp only [sphereMean,one_smul,zero_add,harmonic_zero_at_origin hk hf.1] at h
  rw [h,mul_zero]

theorem harmonic_radial_cancel {d k:ℕ} (hd:0<d) (hk:0<k) {f:Space d→ℝ} (hf:SphereHarmonic k f)
    (g:ℝ→ℝ) (hI:Integrable (fun x:Space d=>g ‖x‖*f x)):
    (∫ x:Space d,g ‖x‖*f x)=0:=by
  rw [sphere_polar_integral_radial_first hd hI]
  have hInt:(∫ r in Ioi (0:ℝ),r^(d-1)*(∫ u:UnitSphere d,g ‖r • u.1‖*f (r • u.1) ∂sphereSurface d))=
      ∫ r in Ioi (0:ℝ),(0:ℝ):=by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro r hr
    have hr':0<r:=hr
    change r^(d-1)*(∫ u:UnitSphere d,g ‖r • u.1‖*f (r • u.1) ∂sphereSurface d)=0
    simp only [norm_smul,sphere_unit_norm,mul_one,Real.norm_eq_abs,abs_of_pos hr',hf.1.scale r hr',←mul_assoc,integral_const_mul]
    rw [harmonic_sphere_mean_zero hd hk hf,mul_zero]
  rw [hInt,integral_zero]

lemma kernelScalar_measurable {d:ℕ} (k:ℕ) {f:Space d→ℝ} (hf:Continuous f):
    Measurable (kernelScalar k f):=by
  unfold kernelScalar
  exact Complex.continuous_ofReal.measurable.comp ((measurable_const.mul hf.measurable).div (continuous_norm.pow _).measurable)

lemma timeKernel_measurable {d:ℕ} (k:ℕ) {f:Space d→ℝ} (hf:Continuous f) (n:ℕ):
    Measurable (timeKernel k f n):=
  ((timeCore_continuous_measurable k hf).stronglyMeasurable.integral_prod_left').measurable

lemma kernelScalar_bound {d k:ℕ} (hd:0<d) (hk:0<k) {f:Space d→ℝ} (hf:SphereHom k f):
    ∃ C>0,∀ x:Space d,‖kernelScalar k f x‖≤C/‖x‖^d:=by
  obtain ⟨C,hC,hB⟩:=hom_global_bound hd hf
  refine ⟨R356.kernelConst d k*C,mul_pos (R356.kernelConst_pos hd hk) hC,?_⟩
  intro x
  unfold kernelScalar
  rw [Complex.norm_real,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (R356.kernelConst_pos hd hk),
    abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  by_cases hx:x=0
  · subst x
    simp [zero_pow hd.ne',zero_pow (by omega : d+k≠0)]
  · have hR:0<‖x‖:=norm_pos_iff.mpr hx
    calc
      _≤R356.kernelConst d k*(C*‖x‖^k)/‖x‖^(d+k):=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hB x) (R356.kernelConst_pos hd hk).le) (by positivity)
      _=_:=by rw [pow_add];field_simp [hR.ne'];ring

lemma radial_near_integrable {d:ℕ} (hd:0<d):
    Integrable (fun x:Space d=>(Ioc (0:ℝ) 1).indicator (fun r=>r^(-((d-1:ℕ):ℝ))) ‖x‖):=by
  let g:ℝ→ℝ:=(Ioc (0:ℝ) 1).indicator (fun r=>r^(-((d-1:ℕ):ℝ)))
  apply radial_integrable hd (g:=g) ((measurable_id.pow_const _).indicator measurableSet_Ioc)
  have hI:IntegrableOn ((Ioc (0:ℝ) 1).indicator (fun _=> (1:ℝ))) (Ioi 0):=by
    rw [←integrable_indicator_iff measurableSet_Ioi,indicator_indicator,inter_eq_right.mpr Ioc_subset_Ioi_self,
      integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const (measure_Ioc_lt_top.ne)
  apply hI.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  by_cases h:r∈Ioc (0:ℝ) 1
  · simp only [g,indicator_of_mem h]
    rw [←Real.rpow_natCast,←Real.rpow_add hr,add_neg_cancel,Real.rpow_zero]
  · simp [g,indicator_of_notMem h]

lemma truncated_kernel_integrable {d k:ℕ} (hd:0<d) (hk:0<k) {f:Space d→ℝ} (hf:SphereHom k f)
    {ε:ℝ} (hε:0<ε):
    IntegrableOn (kernelScalar k f) {x:Space d|ε<‖x‖ ∧ ‖x‖≤1}:=by
  obtain ⟨C,hC,hB⟩:=kernelScalar_bound hd hk hf
  let S: Set (Space d):={x|ε<‖x‖ ∧ ‖x‖≤1}
  have hSM:MeasurableSet S:=(measurableSet_lt measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
  have hI:IntegrableOn (fun _ :Space d=>C/ε^d) S:=
    integrableOn_const ((measure_mono (show S⊆closedBall 0 1 from fun _ hx=>by simpa [mem_closedBall,dist_zero_right] using hx.2)).trans_lt
      (isCompact_closedBall _ _).measure_lt_top).ne
  apply hI.mono' (kernelScalar_measurable k hf.smooth.continuous).aestronglyMeasurable
  filter_upwards [ae_restrict_mem hSM] with x hx
  exact (hB x).trans (div_le_div_of_nonneg_left hC.le (pow_pos hε _) (pow_le_pow_left₀ hε.le hx.1.le _))

/-- Actual shell cancellation of the singular kernel with positive inner radius. -/
theorem truncated_kernel_cancel {d k:ℕ} (hd:0<d) (hk:0<k) {f:Space d→ℝ} (hf:SphereHarmonic k f)
    {ε:ℝ} (hε:0<ε):
    ∫ x in {x:Space d|ε<‖x‖ ∧ ‖x‖≤1},kernelScalar k f x=0:=by
  let S:Set (Space d):={x|ε<‖x‖ ∧ ‖x‖≤1}
  have hSM:MeasurableSet S:=(measurableSet_lt measurable_const measurable_norm).inter (measurableSet_le measurable_norm measurable_const)
  let g:ℝ→ℝ:=(Ioc ε 1).indicator (fun r=>R356.kernelConst d k/r^(d+k))
  have he:S.indicator (kernelScalar k f) =fun x:Space d=>((g ‖x‖*f x:ℝ):ℂ):=by
    funext x
    by_cases hx:x∈S
    · have h:‖x‖∈Ioc ε 1:=hx
      rw [indicator_of_mem hx,kernelScalar]
      simp only [g,indicator_of_mem h]
      congr 1
      ring
    · have h:‖x‖∉Ioc ε 1:=hx
      simp [hx,g,h]
  have hI:Integrable (S.indicator (kernelScalar k f)):=(integrable_indicator_iff hSM).mpr (truncated_kernel_integrable hd hk hf.1 hε)
  have hR:Integrable (fun x:Space d=>g ‖x‖*f x):=by
    have H:=Complex.reCLM.integrable_comp hI
    rw [he] at H
    simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using H
  rw [←integral_indicator hSM,he,integral_complex_ofReal,harmonic_radial_cancel hd hk hf g hR,Complex.ofReal_zero]

lemma timeKernel_cancel {d k:ℕ} (hd:0<d) (hk:0<k) {f:Space d→ℝ} (hf:SphereHarmonic k f) (n:ℕ):
    ∫ x in closedBall (0:Space d) 1,timeKernel k f n x=0:=by
  let S:=closedBall (0:Space d) 1
  let g:ℝ→ℝ:=(Iic (1:ℝ)).indicator (fun r=>
    (Real.pi^((d:ℝ)/2)*Real.Gamma ((k:ℝ)/2))⁻¹*
      ∫ t in timeCut n,t^(((d:ℝ)+k)/2-1)*Real.exp (-r^2*t))
  have he:S.indicator (timeKernel k f n)=fun x=>((g ‖x‖*f x:ℝ):ℂ):=by
    funext x
    by_cases hx:x∈S
    · have h:‖x‖∈Iic (1:ℝ):=by simpa [S,mem_closedBall,dist_zero_right] using hx
      rw [indicator_of_mem hx,timeKernel_real]
      simp only [timeReal,g,indicator_of_mem h]
      congr 1;ring
    · have h:‖x‖∉Iic (1:ℝ):=by simpa [S,mem_closedBall,dist_zero_right] using hx
      simp [hx,g,h]
  have hI:Integrable (S.indicator (timeKernel k f n)):=(timeKernel_integrable hd hf.1 n).indicator measurableSet_closedBall
  have hR:Integrable (fun x:Space d=>g ‖x‖*f x):=by
    have H:=Complex.reCLM.integrable_comp hI
    rw [he] at H
    simpa only [Function.comp_def,Complex.reCLM_apply,Complex.ofReal_re] using H
  change (∫ x in S,timeKernel k f n x)=0
  rw [←integral_indicator measurableSet_closedBall,he,integral_complex_ofReal,harmonic_radial_cancel hd hk hf g hR,Complex.ofReal_zero]

end
end R356.Actual
