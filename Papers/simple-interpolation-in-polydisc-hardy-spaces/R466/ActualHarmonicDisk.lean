import R466.ActualUniversalInterpolation
namespace R466
open MeasureTheory Set Metric Filter Complex
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

/-- Real harmonicity in its usual local mean-value formulation, on actual
Euclidean circles strictly contained in the disk. No Poisson identity is
included as a premise. -/
def DiskMeanValue (R:ℝ) (u:ℂ→ℝ):Prop:=
  ∀ z:ℂ,∀ r:ℝ,0<r→‖z‖+r<R→u z=∫ ξ:Torus1,u (z+(↑r:ℂ)*circlePoint ξ)

theorem radial_translated_norm_le (z:ℂ) (r:ℝ) (hr:0≤r) (ξ:Torus1):
    ‖z+(↑r:ℂ)*circlePoint ξ‖≤‖z‖+r:=by
  apply (norm_add_le _ _).trans_eq
  rw [norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]

theorem mean_realpart_entire (P:ℂ→ℂ) (hP:Differentiable ℂ P) (z:ℂ) (r:ℝ) (hr:0<r):
    (∫ ξ:Torus1,(P (z+(↑r:ℂ)*circlePoint ξ)).re)=(P z).re:=by
  let g:ℂ→ℂ:=fun w=>P (z+w)
  have hg:Differentiable ℂ g:=hP.comp ((differentiable_const z).add differentiable_id)
  have H:=actual_cauchy_szego g r hr 0 (by simpa using hr) hg.differentiableOn
  simp only [zero_div,zero_mul,sub_zero,inv_one,one_mul,g,add_zero] at H
  have HI:=Complex.reCLM.integral_comp_comm
    (continuous_torus_integrable (fun ξ:Torus1=>P (z+(↑r:ℂ)*circlePoint ξ))
      (hP.continuous.comp (continuous_const.add (continuous_const.mul circlePoint_continuous))))
  change (∫ ξ:Torus1,(P (z+(↑r:ℂ)*circlePoint ξ)).re)=
    (∫ ξ:Torus1,P (z+(↑r:ℂ)*circlePoint ξ)).re at HI
  rw [H] at HI
  exact HI

theorem mean_square_norm (z:ℂ) (r:ℝ) (hr:0<r):
    (∫ ξ:Torus1,‖z+(↑r:ℂ)*circlePoint ξ‖^2)=‖z‖^2+r^2:=by
  let P:ℂ→ℂ:=fun w=>(starRingEnd ℂ) z*w
  have hP:Differentiable ℂ P:=(differentiable_const ((starRingEnd ℂ) z)).mul differentiable_id
  have H:=mean_realpart_entire P hP z r hr
  have he:∀ ξ:Torus1,‖z+(↑r:ℂ)*circlePoint ξ‖^2=2*(P (z+(↑r:ℂ)*circlePoint ξ)).re-‖z‖^2+r^2:=by
    intro ξ
    let v:ℂ:=(↑r:ℂ)*circlePoint ξ
    have hv:‖v‖=r:=by unfold v;rw [norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
    change ‖z+v‖^2=2*(P (z+v)).re-‖z‖^2+r^2
    rw [Complex.sq_norm,Complex.normSq_add,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,hv]
    unfold P
    rw [mul_add,Complex.add_re,Complex.conj_mul',←Complex.ofReal_pow,Complex.ofReal_re]
    have He:(z*(starRingEnd ℂ) v).re=((starRingEnd ℂ) z*v).re:=by
      rw [←Complex.conj_re (z*(starRingEnd ℂ) v),map_mul,Complex.conj_conj]
    rw [He]
    ring
  simp only [he]
  have hC:Continuous (fun ξ:Torus1=>(P (z+(↑r:ℂ)*circlePoint ξ)).re):=
    Complex.continuous_re.comp (hP.continuous.comp (continuous_const.add (continuous_const.mul circlePoint_continuous)))
  have hI:=continuous_torus_integrable _ hC
  have hI1:Integrable (fun ξ:Torus1=>2*(P (z+(↑r:ℂ)*circlePoint ξ)).re) volume:=hI.const_mul 2
  have hI2:Integrable (fun ξ:Torus1=>2*(P (z+(↑r:ℂ)*circlePoint ξ)).re-‖z‖^2) volume:=hI1.sub (integrable_const _)
  rw [integral_add hI2 (integrable_const (r^2)),integral_sub hI1 (integrable_const (‖z‖^2)),integral_const_mul,H]
  simp [P,Complex.conj_mul',Measure.real,AddCircle.measure_univ,←Complex.ofReal_pow]
  ring

theorem DiskMeanValue.sub_entire_realpart {u:ℂ→ℝ} {R:ℝ} (hu:DiskMeanValue R u)
    (hc:ContinuousOn u (closedBall 0 R)) (P:ℂ→ℂ) (hP:Differentiable ℂ P):
    DiskMeanValue R (fun z=>u z-(P z).re):=by
  intro z r hr hzr
  dsimp only
  rw [hu z r hr hzr,←mean_realpart_entire P hP z r hr]
  exact (integral_sub
    (continuous_torus_integrable _ (hc.comp_continuous (continuous_const.add (continuous_const.mul circlePoint_continuous))
      (fun ξ=>by rw [mem_closedBall,dist_zero_right];exact (radial_translated_norm_le z r hr.le ξ).trans hzr.le)))
    (continuous_torus_integrable _ (Complex.continuous_re.comp (hP.continuous.comp (continuous_const.add (continuous_const.mul circlePoint_continuous)))))).symm

theorem DiskMeanValue.neg {u:ℂ→ℝ} {R:ℝ} (hu:DiskMeanValue R u):DiskMeanValue R (fun z=>-u z):=by
  intro z r hr hzr
  dsimp only
  rw [hu z r hr hzr,integral_neg]

/-- Actual harmonic maximum principle derived directly from the local mean
identity, by adding epsilon times the true squared Euclidean norm. -/
theorem diskMeanValue_maximum (R:ℝ) (hR:0<R) (u:ℂ→ℝ)
    (hc:ContinuousOn u (closedBall 0 R)) (hu:DiskMeanValue R u) (C:ℝ)
    (hB:∀ z∈sphere (0:ℂ) R,u z≤C) (w:ℂ) (hw:‖w‖≤R):u w≤C:=by
  have Hε:∀ ε:ℝ,0<ε→u w≤C+ε*R^2:=by
    intro ε hε
    let v:ℂ→ℝ:=fun z=>u z+ε*‖z‖^2
    have hv:ContinuousOn v (closedBall 0 R):=hc.add (continuousOn_const.mul (continuous_norm.pow _).continuousOn)
    obtain ⟨x,hx,hMax⟩:=(isCompact_closedBall (0:ℂ) R).exists_isMaxOn
      ⟨0,by simpa [mem_closedBall] using hR.le⟩ hv
    have hxR:‖x‖≤R:=by simpa [mem_closedBall,dist_zero_right] using hx
    have hxEq:‖x‖=R:=by
      by_contra hne
      have hxLt:‖x‖<R:=lt_of_le_of_ne hxR hne
      let r:ℝ:=(R-‖x‖)/2
      have hr:0<r:=by unfold r;linarith
      have hxr:‖x‖+r<R:=by unfold r;linarith
      have hxc:∀ ξ:Torus1,x+(↑r:ℂ)*circlePoint ξ∈closedBall (0:ℂ) R:=fun ξ=>by
        rw [mem_closedBall,dist_zero_right]
        exact (radial_translated_norm_le x r hr.le ξ).trans hxr.le
      have hcont:Continuous (fun ξ:Torus1=>u (x+(↑r:ℂ)*circlePoint ξ)):=
        hc.comp_continuous (continuous_const.add (continuous_const.mul circlePoint_continuous)) hxc
      have hcontSq:Continuous (fun ξ:Torus1=>‖x+(↑r:ℂ)*circlePoint ξ‖^2):=
        ((continuous_const.add (continuous_const.mul circlePoint_continuous)).norm).pow _
      have hInt:∫ ξ:Torus1,v (x+(↑r:ℂ)*circlePoint ξ)≤v x:=by
        have H:=integral_mono (continuous_torus_integrable _ (hcont.add (continuous_const.mul hcontSq)))
          (integrable_const (v x)) (fun ξ=>hMax (hxc ξ))
        simpa [Measure.real,AddCircle.measure_univ] using H
      have H:∫ ξ:Torus1,v (x+(↑r:ℂ)*circlePoint ξ)=v x+ε*r^2:=by
        unfold v
        rw [integral_add (continuous_torus_integrable _ hcont) (continuous_torus_integrable _ (continuous_const.mul hcontSq)),
          integral_const_mul,mean_square_norm x r hr,←hu x r hr hxr]
        ring
      rw [H] at hInt
      nlinarith [mul_pos hε (sq_pos_of_pos hr)]
    have hCx:u x≤C:=hB x (by simpa [mem_sphere,dist_zero_right] using hxEq)
    have H:v w≤v x:=hMax (by simpa [mem_closedBall,dist_zero_right] using hw)
    unfold v at H
    rw [hxEq] at H
    nlinarith [mul_nonneg hε.le (sq_nonneg ‖w‖)]
  have Hlim:Tendsto (fun n:ℕ=>C+(1/((n:ℝ)+1))*R^2) atTop (nhds C):=by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (R^2)).const_add C
  exact ge_of_tendsto Hlim (Eventually.of_forall (fun n=>Hε _ (one_div_pos.mpr (by positivity))))

/-- Poisson representation from actual mean-value harmonicity, by the
proved maximum principle and Fourier real-part approximation. -/
theorem actual_poisson_real_harmonic (R:ℝ) (hR:0<R) (u:ℂ→ℝ)
    (hc:ContinuousOn u (closedBall 0 R)) (hu:DiskMeanValue R u) (w:ℂ) (hw:‖w‖<R):
    u w=∫ ξ:Torus1,poissonKernel R w ξ*u ((↑R:ℂ)*circlePoint ξ):=by
  let U:=fun ξ:Torus1=>u ((↑R:ℂ)*circlePoint ξ)
  have hU:Continuous U:=hc.comp_continuous (continuous_const.mul circlePoint_continuous)
    (fun ξ=>by rw [mem_closedBall,dist_zero_right,norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR])
  let K:=poissonKernel R w
  let A:=∫ ξ:Torus1,K ξ*U ξ
  have hK:Continuous K:=poissonKernel_continuous R hR w hw
  have hK0:∀ ξ,0≤K ξ:=poissonKernel_nonneg R hR w hw
  have hKI:Integrable K volume:=continuous_torus_integrable _ hK
  have hKm:∫ ξ:Torus1,K ξ=1:=actual_poisson_mass R hR w hw
  have Hε:∀ ε:ℝ,0<ε→|u w-A|≤2*ε:=by
    intro ε hε
    obtain ⟨P,hP,hPe⟩:=circle_realpart_approx R hR U hU ε hε
    let v:ℂ→ℝ:=fun z=>u z-(P z).re
    have hv:DiskMeanValue R v:=hu.sub_entire_realpart hc P hP
    have hvc:ContinuousOn v (closedBall 0 R):=hc.sub (Complex.continuous_re.comp hP.continuous).continuousOn
    have hBoundary:∀ y∈sphere (0:ℂ) R,|v y|≤ε:=by
      intro y hy
      obtain ⟨ξ,hξ⟩:=circle_angle_exists y
      have hy':‖y‖=R:=by simpa [mem_sphere,dist_zero_right] using hy
      rw [hy'] at hξ
      unfold v
      rw [hξ,abs_sub_comm]
      exact (hPe ξ).le
    have Hpos:v w≤ε:=diskMeanValue_maximum R hR v hvc hv ε
      (fun z hz=>(le_abs_self _).trans (hBoundary z hz)) w hw.le
    have Hneg:-v w≤ε:=diskMeanValue_maximum R hR (fun z=>-v z) hvc.neg hv.neg ε
      (fun z hz=>(neg_le_abs _).trans (hBoundary z hz)) w hw.le
    have Hv:|v w|≤ε:=abs_le.mpr ⟨by linarith,Hpos⟩
    let V:=fun ξ:Torus1=>v ((↑R:ℂ)*circlePoint ξ)
    have hV:Continuous V:=hU.sub (Complex.continuous_re.comp (hP.continuous.comp (continuous_const.mul circlePoint_continuous)))
    have hVB:∀ ξ,|V ξ|≤ε:=fun ξ=>hBoundary _ (by
      rw [mem_sphere,dist_zero_right,norm_mul,circlePoint_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR])
    have Hint:|(∫ ξ:Torus1,K ξ*V ξ)|≤ε:=by
      calc
        _≤∫ ξ:Torus1,‖K ξ*V ξ‖:=norm_integral_le_integral_norm _
        _≤∫ ξ:Torus1,K ξ*ε:=by
          apply integral_mono (continuous_torus_integrable _ (hK.mul hV).norm) (hKI.mul_const ε)
          intro ξ
          change ‖K ξ*V ξ‖≤K ξ*ε
          rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hK0 ξ)]
          exact mul_le_mul_of_nonneg_left (hVB ξ) (hK0 ξ)
        _=ε:=by rw [integral_mul_const,hKm,one_mul]
    have He: ∫ ξ:Torus1,K ξ*V ξ=A-(P w).re:=by
      change (∫ ξ:Torus1,K ξ*(U ξ-(P ((↑R:ℂ)*circlePoint ξ)).re))=_
      simp only [mul_sub]
      have hIntP:Integrable (fun ξ:Torus1=>K ξ*(P ((↑R:ℂ)*circlePoint ξ)).re) volume:=
        continuous_torus_integrable _ (hK.mul (Complex.continuous_re.comp (hP.continuous.comp (continuous_const.mul circlePoint_continuous))))
      rw [integral_sub (continuous_torus_integrable _ (hK.mul hU)) hIntP]
      unfold K
      rw [actual_poisson_realpart P R hR w hw hP.differentiableOn]
    rw [He] at Hint
    calc
      _=|v w-(A-(P w).re)|:=by unfold v;congr 1;ring
      _≤|v w|+|A-(P w).re|:=by simpa [Real.norm_eq_abs] using norm_sub_le (v w) (A-(P w).re)
      _≤_:=by linarith
  have Hlim:Tendsto (fun n:ℕ=>2*(1/((n:ℝ)+1))) atTop (nhds 0):=by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (2:ℝ)
  have Habs:|u w-A|≤0:=ge_of_tendsto Hlim (Eventually.of_forall (fun n=>Hε _ (one_div_pos.mpr (by positivity))))
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm Habs (abs_nonneg _)))
end
end R466
