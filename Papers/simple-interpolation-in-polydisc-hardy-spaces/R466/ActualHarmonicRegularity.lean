import R466.ActualSeparatePoisson
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

theorem poissonKernel_center_continuousAt (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R) (ξ:Torus1):
    ContinuousAt (fun z:ℂ=>poissonKernel R z ξ) w:=by
  unfold poissonKernel cauchyKernel
  have H:ContinuousAt (fun z:ℂ=>(1-(z/(↑R:ℂ))*(starRingEnd ℂ) (circlePoint ξ))⁻¹) w:=
    (continuousAt_const.sub (continuousAt_id.div_const _ |>.mul continuousAt_const)).inv₀
      (cauchyKernel_den_ne_zero R hR w hw ξ)
  exact (continuousAt_const.mul (Complex.continuous_re.continuousAt.comp H)).sub continuousAt_const

theorem poissonKernel_norm_bound_on_smaller (R:ℝ) (hR:0<R) (t:ℝ) (htR:t<R)
    (w:ℂ) (hw:‖w‖≤t) (ξ:Torus1):
    ‖(↑(poissonKernel R w ξ):ℂ)‖≤2*(1/(1-t/R))+1:=by
  have hP:=poissonKernel_nonneg R hR w (hw.trans_lt htR) ξ
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hP]
  unfold poissonKernel
  have hK:=cauchyKernel_norm_bound R hR w t hw htR ξ
  linarith [Complex.re_le_norm (cauchyKernel R w ξ)]

theorem poisson_extension_continuous_on_smaller {d:ℕ} (f:(Fin d→ℂ)→ℂ)
    (R:HardyRadius) (hF:Integrable (fun ξ:Fin d→Torus1=>f (radialPoint R.val ξ)) (torusMeasure d))
    (t:ℝ) (htR:t<R.val):
    ContinuousOn (fun w:Fin d→ℂ=>∫ ξ:Fin d→Torus1,
      (∏ j,(↑(poissonKernel R.val (w j) (ξ j)):ℂ))*f (radialPoint R.val ξ) ∂torusMeasure d)
      (closedPolydisc d t):=by
  rw [continuousOn_iff_continuous_restrict,continuous_iff_seqContinuous]
  intro seq w hseq
  let K:ℝ:=2*(1/(1-t/R.val))+1
  have hK:0≤K:=by
    unfold K
    have hp:0<1-t/R.val:=sub_pos.mpr ((div_lt_one R.2.1).mpr htR)
    positivity
  let F:(closedPolydisc d t)→(Fin d→Torus1)→ℂ:=fun v ξ=>
    (∏ j,(↑(poissonKernel R.val (v.val j) (ξ j)):ℂ))*f (radialPoint R.val ξ)
  change Tendsto (fun n=>∫ ξ,F (seq n) ξ ∂torusMeasure d) atTop (nhds (∫ ξ,F w ξ ∂torusMeasure d))
  apply tendsto_integral_of_dominated_convergence (fun ξ=>K^d*‖f (radialPoint R.val ξ)‖)
  · intro n
    exact (product_poisson_complex_integrable f R hF (seq n).val (fun j=>((seq n).property j).trans_lt htR)).aestronglyMeasurable
  · exact hF.norm.const_mul _
  · intro n
    exact ae_of_all _ (fun ξ=>by
      unfold F
      rw [norm_mul,norm_prod]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      calc
        _≤∏ j:Fin d,K:=Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun j _=>
          poissonKernel_norm_bound_on_smaller R.val R.2.1 t htR _ ((seq n).property j) _)
        _=_:=by simp)
  · exact ae_of_all _ (fun ξ=>by
      unfold F
      apply Tendsto.mul_const
      apply tendsto_finset_prod
      intro j hj
      have H:=((continuous_apply j).comp continuous_subtype_val).continuousAt.tendsto.comp hseq
      have P:=((poissonKernel_center_continuousAt R.val R.2.1 (w.val j) ((w.property j).trans_lt htR) (ξ j)).tendsto.comp H)
      exact Complex.continuous_ofReal.continuousAt.tendsto.comp P)

theorem separate_harmonic_joint_continuous {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:SeparateDiskHarmonic f)
    (s:ℝ) (hs:1<s) (hfinite:hardyPowerIntegral d s f≠∞):ContinuousOn f (polydisc d 1):=by
  intro w hw
  obtain ⟨t,ht0,ht1,ht⟩:=polydisc_member_uniform_radius w hw
  let r:ℝ:=(1+t)/2
  have hr:t<r:=by unfold r;linarith
  have hr1:r<1:=by unfold r;linarith
  let R:HardyRadius:=⟨(1+r)/2,by constructor<;>linarith⟩
  have hrR:r<R.val:=by change r<(1+r)/2;linarith
  have hF:=separate_harmonic_radial_integrable f hf s hs hfinite R
  have hcont:=poisson_extension_continuous_on_smaller f R hF r hrR
  have hfCont:ContinuousOn f (closedPolydisc d r):=hcont.congr
    (fun v hv=>(actual_separate_product_poisson f hf R hF v (fun j=>(hv j).trans_lt hrR)).symm)
  have hnhds:closedPolydisc d r∈nhds w:=mem_of_superset
    ((polydisc_isOpen d r).mem_nhds (fun j=>(ht j).trans_lt hr))
    (fun v hv j=>(hv j).le)
  exact (hfCont.continuousAt hnhds).continuousWithinAt

/-- A genuine finite-norm separately harmonic function is automatically
jointly continuous, so the paper's original class requires no extra
regularity hypothesis. -/
theorem separate_harmonic_finite_norm_is_polydiscHarmonic {d:ℕ} (f:(Fin d→ℂ)→ℂ)
    (hf:SeparateDiskHarmonic f) (s:ℝ) (hs:1<s) (hfinite:hardyPowerIntegral d s f≠∞):
    PolydiscHarmonic f:=
  ⟨separate_harmonic_joint_continuous f hf s hs hfinite,fun z hz j=>(hf z hz j).2⟩
end
end R466
