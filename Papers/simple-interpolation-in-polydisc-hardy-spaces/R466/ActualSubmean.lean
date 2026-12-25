import R466.ActualOuterApprox
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

theorem radial_disk_continuous (f:ℂ→ℂ) (R:ℝ) (hR:0<R)
    (hf:DifferentiableOn ℂ f (closedBall 0 R)):
    Continuous (fun ξ:Torus1=>f ((↑R:ℂ)*circlePoint ξ)):=
  hf.continuousOn.comp_continuous (continuous_const.mul circlePoint_continuous)
    (fun ξ=>by rw [mem_closedBall,dist_zero_right,norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR])

/-- True log majorant with a positive regularizer, via actual outer approximants
and maximum modulus. No subharmonic or Poisson domination hypothesis. -/
theorem actual_poisson_log_majorant (f:ℂ→ℂ) (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R)
    (hf:DifferentiableOn ℂ f (closedBall 0 R)) (δ:ℝ) (hδ:0<δ):
    ‖f w‖≤Real.exp (∫ ξ:Torus1,poissonKernel R w ξ*Real.log (‖f ((↑R:ℂ)*circlePoint ξ)‖+δ)):=by
  let F:=fun ξ:Torus1=>f ((↑R:ℂ)*circlePoint ξ)
  let u:=fun ξ:Torus1=>Real.log (‖F ξ‖+δ)
  let K:=poissonKernel R w
  let A:=∫ ξ:Torus1,K ξ*u ξ
  have hF:Continuous F:=radial_disk_continuous f R hR hf
  have hu:Continuous u:=(hF.norm.add continuous_const).log (fun ξ=>ne_of_gt (add_pos_of_nonneg_of_pos (norm_nonneg _) hδ))
  have hK:Continuous K:=poissonKernel_continuous R hR w hw
  have hK0:∀ ξ,0≤K ξ:=poissonKernel_nonneg R hR w hw
  have hKI:Integrable K volume:=continuous_torus_integrable K hK
  have hKm:∫ ξ:Torus1,K ξ=1:=actual_poisson_mass R hR w hw
  have hApprox:∀ ε:ℝ,0<ε→‖f w‖≤Real.exp (A+2*ε):=by
    intro ε hε
    obtain ⟨P,hP,hPe⟩:=circle_realpart_approx R hR u hu ε hε
    let g:ℂ→ℂ:=fun z=>f z*Complex.exp (-P z)
    have hg:DifferentiableOn ℂ g (closedBall 0 R):=hf.mul ((hP.differentiableOn.neg).cexp)
    have hBoundary:∀ y∈sphere (0:ℂ) R,‖g y‖≤Real.exp ε:=by
      intro y hy
      obtain ⟨ξ,hξ⟩:=circle_angle_exists y
      have hy':‖y‖=R:=by simpa [mem_sphere,dist_zero_right] using hy
      rw [hy'] at hξ
      have H:=abs_lt.mp (hPe ξ)
      have Hexp:Real.exp (u ξ-(P ((↑R:ℂ)*circlePoint ξ)).re)≤Real.exp ε:=
        Real.exp_le_exp.mpr (by linarith [H.1])
      rw [Real.exp_sub,show Real.exp (u ξ)=‖F ξ‖+δ by unfold u;rw [Real.exp_log (add_pos_of_nonneg_of_pos (norm_nonneg _) hδ)]] at Hexp
      have Hdiv:‖F ξ‖/Real.exp (P ((↑R:ℂ)*circlePoint ξ)).re≤Real.exp ε:=
        (div_le_div_of_nonneg_right (by linarith : ‖F ξ‖≤‖F ξ‖+δ) (Real.exp_pos _).le).trans Hexp
      unfold g
      rw [hξ,norm_mul,Complex.norm_exp,Complex.neg_re,Real.exp_neg,←div_eq_mul_inv]
      exact Hdiv
    have hMax:‖g w‖≤Real.exp ε:=by
      apply Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
        ((hg.mono closure_ball_subset_closedBall).diffContOnCl)
      · rw [frontier_ball _ hR.ne']
        exact hBoundary
      · apply subset_closure
        simpa [mem_ball,dist_zero_right] using hw
    have hNorm:‖f w‖≤Real.exp (ε+(P w).re):=by
      unfold g at hMax
      rw [norm_mul,Complex.norm_exp,Complex.neg_re,Real.exp_neg,←div_eq_mul_inv] at hMax
      exact (div_le_iff₀ (Real.exp_pos _)).mp hMax |>.trans_eq (Real.exp_add _ _).symm
    have hPint:(P w).re≤A+ε:=by
      rw [←actual_poisson_realpart P R hR w hw hP.differentiableOn]
      calc
        _≤∫ ξ:Torus1,K ξ*(u ξ+ε):=by
          apply integral_mono
          · exact continuous_torus_integrable _ (hK.mul (Complex.continuous_re.comp (hP.continuous.comp (continuous_const.mul circlePoint_continuous))))
          · exact continuous_torus_integrable _ (hK.mul (hu.add continuous_const))
          · intro ξ
            exact mul_le_mul_of_nonneg_left (by linarith [(abs_lt.mp (hPe ξ)).2]) (hK0 ξ)
        _=A+ε:=by
          simp only [mul_add]
          rw [integral_add (continuous_torus_integrable _ (hK.mul hu)) (hKI.mul_const ε),integral_mul_const,hKm,one_mul]
    exact hNorm.trans (Real.exp_le_exp.mpr (by linarith))
  have H: Tendsto (fun n:ℕ=>Real.exp (A+2*(1/((n:ℝ)+1)))) atTop (nhds (Real.exp A)):=by
    have H' := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2:ℝ)).const_add A
    simpa using (Real.continuous_exp.continuousAt.tendsto.comp H')
  exact ge_of_tendsto H (Eventually.of_forall (fun n=>hApprox _ (one_div_pos.mpr (by positivity))))

/-- Jensen for exp in the actual Poisson probability weight; proof via tangent
inequality and actual integrals. -/
theorem poisson_exp_jensen (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R)
    (u:Torus1→ℝ) (hu:Continuous u) (s:ℝ):
    Real.exp (s*(∫ ξ:Torus1,poissonKernel R w ξ*u ξ))≤
      ∫ ξ:Torus1,poissonKernel R w ξ*Real.exp (s*u ξ):=by
  let K:=poissonKernel R w
  let A:=∫ ξ:Torus1,K ξ*u ξ
  have hK:Continuous K:=poissonKernel_continuous R hR w hw
  have hKI:Integrable K volume:=continuous_torus_integrable _ hK
  have hKm:∫ ξ:Torus1,K ξ=1:=actual_poisson_mass R hR w hw
  have hK0:∀ ξ,0≤K ξ:=poissonKernel_nonneg R hR w hw
  have hpoint:∀ ξ:Torus1,Real.exp (s*A)*(1+s*(u ξ-A))≤Real.exp (s*u ξ):=by
    intro ξ
    have H:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp (s*(u ξ-A))) (Real.exp_pos (s*A)).le
    rw [←Real.exp_add,show s*A+s*(u ξ-A)=s*u ξ by ring,add_comm (s*(u ξ-A)) 1] at H
    exact H
  have hInt:Integrable (fun ξ:Torus1=>K ξ*(u ξ-A)) volume:=
    continuous_torus_integrable _ (hK.mul (hu.sub continuous_const))
  have Hzero:(∫ ξ:Torus1,K ξ*(u ξ-A))=0:=by
    simp only [mul_sub]
    rw [integral_sub (continuous_torus_integrable _ (hK.mul hu)) (hKI.mul_const A),integral_mul_const,hKm,one_mul]
    exact sub_self A
  calc
    _=Real.exp (s*A)*(1+s*0):=by ring
    _=Real.exp (s*A)*(∫ ξ:Torus1,K ξ*(1+s*(u ξ-A))):=by
      rw [show (fun ξ:Torus1=>K ξ*(1+s*(u ξ-A)))=(fun ξ=>K ξ+s*(K ξ*(u ξ-A))) by funext ξ;ring,
        integral_add hKI (hInt.const_mul s),integral_const_mul,Hzero,hKm]
    _=(∫ ξ:Torus1,K ξ*(Real.exp (s*A)*(1+s*(u ξ-A)))):=by
      rw [←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with ξ
      ring
    _≤_:=by
      apply integral_mono
      · exact continuous_torus_integrable _ (hK.mul (continuous_const.mul
          (continuous_const.add (continuous_const.mul (hu.sub continuous_const)))))
      · exact continuous_torus_integrable _ (hK.mul (Real.continuous_exp.comp (continuous_const.mul hu)))
      · intro ξ
        exact mul_le_mul_of_nonneg_left (hpoint ξ) (hK0 ξ)

/-- The genuine pointwise submean/Poisson-majorant inequality for every
positive analytic exponent, including 0<s<1. -/
theorem actual_analytic_poisson_power (f:ℂ→ℂ) (R:ℝ) (hR:0<R) (w:ℂ) (hw:‖w‖<R)
    (hf:DifferentiableOn ℂ f (closedBall 0 R)) (s:ℝ) (hs:0<s):
    ‖f w‖^s≤∫ ξ:Torus1,poissonKernel R w ξ*‖f ((↑R:ℂ)*circlePoint ξ)‖^s:=by
  let F:=fun ξ:Torus1=>f ((↑R:ℂ)*circlePoint ξ)
  let K:=poissonKernel R w
  have hF:Continuous F:=radial_disk_continuous f R hR hf
  have hK:Continuous K:=poissonKernel_continuous R hR w hw
  have hK0:∀ ξ,0≤K ξ:=poissonKernel_nonneg R hR w hw
  have H:∀ δ:ℝ,0<δ→‖f w‖^s≤∫ ξ:Torus1,K ξ*(‖F ξ‖+δ)^s:=by
    intro δ hδ
    let u:=fun ξ:Torus1=>Real.log (‖F ξ‖+δ)
    let A:=∫ ξ:Torus1,K ξ*u ξ
    have hu:Continuous u:=(hF.norm.add continuous_const).log (fun ξ=>ne_of_gt (add_pos_of_nonneg_of_pos (norm_nonneg _) hδ))
    calc
      _≤(Real.exp A)^s:=Real.rpow_le_rpow (norm_nonneg _) (actual_poisson_log_majorant f R hR w hw hf δ hδ) hs.le
      _=Real.exp (s*A):=by rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,mul_comm]
      _≤∫ ξ:Torus1,K ξ*Real.exp (s*u ξ):=poisson_exp_jensen R hR w hw u hu s
      _=_:=by
        apply integral_congr_ae
        filter_upwards with ξ
        unfold u
        rw [Real.rpow_def_of_pos (add_pos_of_nonneg_of_pos (norm_nonneg _) hδ),mul_comm (s:ℝ)]
  have hlim:Tendsto (fun n:ℕ=>∫ ξ:Torus1,K ξ*(‖F ξ‖+1/((n:ℝ)+1))^s) atTop
      (nhds (∫ ξ:Torus1,K ξ*‖F ξ‖^s)):=by
    apply tendsto_integral_of_dominated_convergence (fun ξ=>K ξ*(‖F ξ‖+1)^s)
    · intro n
      exact (hK.mul ((hF.norm.add continuous_const).rpow_const (fun _=>Or.inr hs.le))).aestronglyMeasurable
    · exact continuous_torus_integrable _ (hK.mul ((hF.norm.add continuous_const).rpow_const (fun _=>Or.inr hs.le)))
    · intro n
      exact ae_of_all _ (fun ξ=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hK0 ξ) (Real.rpow_nonneg (by positivity) _))]
        apply mul_le_mul_of_nonneg_left _ (hK0 ξ)
        apply Real.rpow_le_rpow (by positivity) _ hs.le
        have Hn:1/((n:ℝ)+1)≤1:=(div_le_one (by positivity)).mpr (by linarith [(Nat.cast_nonneg n:0≤(n:ℝ))])
        linarith)
    · exact ae_of_all _ (fun ξ=>by
        have T: Tendsto (fun n:ℕ=>‖F ξ‖+1/((n:ℝ)+1)) atTop (nhds ‖F ξ‖):=by
          simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add ‖F ξ‖
        exact (T.rpow_const (Or.inr hs.le)).const_mul _)
  exact ge_of_tendsto hlim (Eventually.of_forall (fun n=>H _ (one_div_pos.mpr (by positivity))))
end
end R466
