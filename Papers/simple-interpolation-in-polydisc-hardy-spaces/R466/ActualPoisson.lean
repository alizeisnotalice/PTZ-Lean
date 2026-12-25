import R466.ActualHardyPackingFromSI
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

instance torus1_probability:IsProbabilityMeasure (volume:Measure Torus1):=
  ⟨by rw [AddCircle.measure_univ];norm_num⟩

def poissonKernel (R:ℝ) (w:ℂ) (ξ:Torus1):ℝ:=2*(cauchyKernel R w ξ).re-1

theorem poissonKernel_continuous (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R):
    Continuous (poissonKernel R w):=by
  unfold poissonKernel
  exact (continuous_const.mul (Complex.continuous_re.comp (cauchyKernel_continuous R hR w hw))).sub continuous_const

theorem poissonKernel_formula (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R) (ξ:Torus1):
    poissonKernel R w ξ=(1-(‖w‖/R)^2)/‖1-(w/(↑R:ℂ))*(starRingEnd ℂ) (circlePoint ξ)‖^2 :=by
  let v:ℂ:=(w/(↑R:ℂ))*(starRingEnd ℂ) (circlePoint ξ)
  have hv:‖v‖=‖w‖/R:=by unfold v;rw [norm_mul,Complex.norm_conj,circlePoint_norm,mul_one,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  have hden:1-v≠0:=cauchyKernel_den_ne_zero R hR w hw ξ
  have hD:0<Complex.normSq (1-v):=Complex.normSq_pos.mpr hden
  change 2*((1-v)⁻¹).re-1=(1-(‖w‖/R)^2)/‖1-v‖^2
  rw [Complex.inv_re,Complex.sq_norm,←hv]
  apply (eq_div_iff (ne_of_gt hD)).mpr
  rw [sub_mul,mul_assoc,div_mul_cancel₀ _ hD.ne',one_mul]
  have H:Complex.normSq (1-v)=1+‖v‖^2-2*v.re:=by
    rw [Complex.normSq_sub,Complex.normSq_one,Complex.normSq_eq_norm_sq,one_mul,Complex.conj_re]
  rw [H,Complex.sub_re,Complex.one_re]
  ring

theorem poissonKernel_nonneg (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R) (ξ:Torus1):
    0≤poissonKernel R w ξ:=by
  rw [poissonKernel_formula R hR w hw ξ]
  apply div_nonneg
  · have H:(‖w‖/R)<1:=(div_lt_one hR).mpr hw
    nlinarith [div_nonneg (norm_nonneg w) hR.le]
  · positivity

theorem poissonKernel_complex (R:ℝ) (w:ℂ) (ξ:Torus1):
    (↑(poissonKernel R w ξ):ℂ)=cauchyKernel R w ξ+(starRingEnd ℂ) (cauchyKernel R w ξ)-1:=by
  rw [Complex.add_conj,poissonKernel,Complex.ofReal_sub,Complex.ofReal_one]

theorem continuous_torus_integrable {E:Type*} [NormedAddCommGroup E] (f:Torus1→E) (hf:Continuous f):
    Integrable f volume:=by
  rw [←integrableOn_univ]
  exact hf.continuousOn.integrableOn_compact isCompact_univ

/-- Genuine Poisson representation of a holomorphic function inside
its radius-R disk. -/
theorem actual_poisson_holomorphic (f:ℂ→ℂ) (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R)
    (hf:DifferentiableOn ℂ f (closedBall 0 R)):
    (∫ ξ:Torus1,(↑(poissonKernel R w ξ):ℂ)*f ((↑R:ℂ)*circlePoint ξ))=f w:=by
  let F:Torus1→ℂ:=fun ξ=>f ((↑R:ℂ)*circlePoint ξ)
  let K:=cauchyKernel R w
  let g:ℂ→ℂ:=fun z=>(1-(starRingEnd ℂ) (w/(↑R:ℂ))*(z/(↑R:ℂ)))⁻¹*f z
  have hR0:(↑R:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hR.ne'
  have hg:DifferentiableOn ℂ g (closedBall 0 R):=by
    apply DifferentiableOn.mul _ hf
    apply DifferentiableOn.inv
    · exact (differentiableOn_const (1:ℂ)).sub ((differentiableOn_const _).mul (differentiableOn_id.div_const _))
    · intro z hz
      have hz':‖z‖≤R:=by simpa [Metric.mem_closedBall,dist_zero_right] using hz
      have H:‖(starRingEnd ℂ) (w/(↑R:ℂ))*(z/(↑R:ℂ))‖<1:=by
        rw [norm_mul,Complex.norm_conj,norm_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
        have H1:‖w‖/R<1:=(div_lt_one hR).mpr hw
        have H2:‖z‖/R≤1:=(div_le_one hR).mpr hz'
        calc
          _≤‖w‖/R*1:=mul_le_mul_of_nonneg_left H2 (div_nonneg (norm_nonneg _) hR.le)
          _<1:=by simpa using H1
      intro he
      have H':=(congrArg norm (sub_eq_zero.mp he))
      rw [norm_one] at H'
      linarith
  have hF:Continuous F:=hf.continuousOn.comp_continuous (continuous_const.mul circlePoint_continuous)
    (fun ξ=>by rw [mem_closedBall,dist_zero_right,norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR])
  have hK:Continuous K:=cauchyKernel_continuous R hR w hw
  have hConj:Continuous (fun ξ=>(starRingEnd ℂ) (K ξ)):=Complex.continuous_conj.comp hK
  have H0:(∫ ξ:Torus1,F ξ)=f 0:=by
    have H:=actual_cauchy_szego f R hR 0 (by simpa using hR) hf
    simpa [F] using H
  have H1:(∫ ξ:Torus1,K ξ*F ξ)=f w:=actual_cauchy_szego f R hR w hw hf
  have Hconj:∀ ξ:Torus1,(starRingEnd ℂ) (K ξ)*F ξ=g ((↑R:ℂ)*circlePoint ξ):=by
    intro ξ
    unfold K F cauchyKernel g
    rw [map_inv₀,map_sub,map_one,map_mul,Complex.conj_conj,mul_div_cancel_left₀ _ hR0]
  have H2:(∫ ξ:Torus1,(starRingEnd ℂ) (K ξ)*F ξ)=f 0:=by
    simp only [Hconj]
    have H:=actual_cauchy_szego g R hR 0 (by simpa using hR) hg
    simpa [g] using H
  change (∫ ξ:Torus1,(↑(poissonKernel R w ξ):ℂ)*F ξ)=_
  simp only [poissonKernel_complex,←show K=cauchyKernel R w from rfl,sub_mul,add_mul,one_mul]
  rw [integral_sub (continuous_torus_integrable _ ((hK.mul hF).add (hConj.mul hF))) (continuous_torus_integrable _ hF),
    integral_add (continuous_torus_integrable _ (hK.mul hF)) (continuous_torus_integrable _ (hConj.mul hF)),H0,H1,H2,add_sub_cancel_right]

theorem actual_poisson_mass (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R):
    (∫ ξ:Torus1,poissonKernel R w ξ)=1:=by
  have H:=actual_poisson_holomorphic (fun _:ℂ=>1) R hR w hw (differentiableOn_const _)
  have HI:=Complex.ofRealCLM.integral_comp_comm (continuous_torus_integrable _ (poissonKernel_continuous R hR w hw))
  change (∫ ξ:Torus1,(↑(poissonKernel R w ξ):ℂ))=(↑(∫ ξ:Torus1,poissonKernel R w ξ):ℂ) at HI
  apply Complex.ofReal_injective
  rw [←HI,Complex.ofReal_one]
  simpa only [mul_one] using H

theorem actual_poisson_realpart (f:ℂ→ℂ) (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R)
    (hf:DifferentiableOn ℂ f (closedBall 0 R)):
    (∫ ξ:Torus1,poissonKernel R w ξ*(f ((↑R:ℂ)*circlePoint ξ)).re)=(f w).re:=by
  have hF:Continuous (fun ξ:Torus1=>f ((↑R:ℂ)*circlePoint ξ)):=hf.continuousOn.comp_continuous (continuous_const.mul circlePoint_continuous)
    (fun ξ=>by rw [mem_closedBall,dist_zero_right,norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR])
  have hI:=Complex.reCLM.integral_comp_comm (continuous_torus_integrable
    (fun ξ:Torus1=>(↑(poissonKernel R w ξ):ℂ)*f ((↑R:ℂ)*circlePoint ξ))
    ((Complex.continuous_ofReal.comp (poissonKernel_continuous R hR w hw)).mul hF))
  change (∫ ξ:Torus1,((↑(poissonKernel R w ξ):ℂ)*f ((↑R:ℂ)*circlePoint ξ)).re)=
    (∫ ξ:Torus1,(↑(poissonKernel R w ξ):ℂ)*f ((↑R:ℂ)*circlePoint ξ)).re at hI
  rw [actual_poisson_holomorphic f R hR w hw hf] at hI
  simpa [Complex.mul_re] using hI
end
end R466
