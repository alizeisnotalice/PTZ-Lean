import R466.ActualBergmanPolar
import R466.ActualHardyBanach
import R466.ActualRectangleMaximal
import Mathlib.Analysis.SpecialFunctions.Integrals
namespace R466
open MeasureTheory Metric Set Complex Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

theorem analytic_center_circle_submean (f:ℂ→ℂ) (r:ℝ) (hr:0<r)
    (hf:DifferentiableOn ℂ f (closedBall 0 r)) (s:ℝ) (hs:0<s):
    ‖f 0‖^s≤∫ ξ:Torus1,‖f ((↑r:ℂ)*circlePoint ξ)‖^s:=by
  have H:=actual_analytic_poisson_power f r hr 0 (by simpa using hr) hf s hs
  norm_num [poissonKernel,cauchyKernel] at H
  exact H

theorem analytic_center_disk_submean (f:ℂ→ℂ) (R:ℝ) (hR:0<R)
    (hf:DifferentiableOn ℂ f (closedBall 0 R)) (s:ℝ) (hs:0<s):
    (R^2)*‖f 0‖^s≤∫ w in closedBall 0 R,‖f w‖^s ∂areaMeasure:=by
  let g:ℂ→ℝ:= fun w=>‖f w‖^s
  have hg:ContinuousOn g (closedBall 0 R):=
    hf.continuousOn.norm.rpow_const (fun _ _=>Or.inr hs.le)
  rw [show (fun w=>‖f w‖^s)=g from rfl,disk_polar_integral g R hR hg]
  have hcont:ContinuousOn (fun r:ℝ=>(2*r) * (∫ ξ:Torus1,g ((↑r:ℂ)*circlePoint ξ))) (Icc 0 R):=by
    apply ContinuousOn.mul (by fun_prop)
    apply continuousOn_of_dominated
      (bound:=fun ξ:Torus1=>sSup (g '' closedBall (0:ℂ) R))
    · intro t ht
      apply Continuous.aestronglyMeasurable
      exact hg.comp_continuous (continuous_const.mul circlePoint_continuous) (fun ξ=>by
        simp [dist_zero_right,norm_mul,circlePoint_norm,abs_of_nonneg ht.1,ht.2])
    · intro t ht
      exact ae_of_all _ (fun ξ=>by
        have hw:(↑t:ℂ)*circlePoint ξ∈closedBall (0:ℂ) R:=by
          simp [dist_zero_right,norm_mul,circlePoint_norm,abs_of_nonneg ht.1,ht.2]
        rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact le_csSup ((isCompact_closedBall 0 R).image_of_continuousOn hg).bddAbove ⟨_,hw,rfl⟩)
    · exact integrable_const _
    · exact ae_of_all _ (fun ξ=>hg.comp (continuous_ofReal.mul continuous_const).continuousOn (fun t ht=>by
          simp [dist_zero_right,norm_mul,circlePoint_norm,abs_of_nonneg ht.1,ht.2]))

  have hI:IntegrableOn (fun r:ℝ=>(2*r) * (∫ ξ:Torus1,g ((↑r:ℂ)*circlePoint ξ))) (Ioo 0 R):=
    (hcont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hL:IntegrableOn (fun r:ℝ=>(2*r)*‖f 0‖^s) (Ioo 0 R):=
    ((show Continuous (fun r:ℝ=>(2*r)*‖f 0‖^s) by fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hineq:=setIntegral_mono_on hL hI measurableSet_Ioo (fun r hr=>mul_le_mul_of_nonneg_left
    (analytic_center_circle_submean f r hr.1 (hf.mono (closedBall_subset_closedBall hr.2.le)) s hs)
    (by linarith [hr.1]))
  have hcalc:(∫ r in Ioo (0:ℝ) R,(2*r)*‖f 0‖^s)=R^2*‖f 0‖^s:=by
    rw [restrict_Ioo_eq_restrict_Ioc,←intervalIntegral.integral_of_le hR.le]
    simp_rw [mul_assoc,intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,integral_id]
    ring
  rw [hcalc] at hineq
  exact hineq

instance areaMeasure_finiteCompacts : IsFiniteMeasureOnCompacts areaMeasure := by
  unfold areaMeasure
  rw [ENNReal.ofReal_eq_coe_nnreal (by positivity : (0:ℝ)≤1/Real.pi)]
  rw [←ENNReal.smul_def]
  infer_instance

instance areaMeasure_addInvariant : areaMeasure.IsAddLeftInvariant := by
  unfold areaMeasure
  infer_instance

theorem analytic_disk_submean (f:ℂ→ℂ) (z:ℂ) (r:ℝ) (hr:0<r)
    (hf:DifferentiableOn ℂ f (closedBall z r)) (s:ℝ) (hs:0<s):
    ENNReal.ofReal (r^2)*ENNReal.ofReal (‖f z‖^s)≤
      ∫⁻ w in closedBall z r,ENNReal.ofReal (‖f w‖^s) ∂areaMeasure:=by
  let g:ℂ→ℂ:=fun w=>f (w+z)
  have hg:DifferentiableOn ℂ g (closedBall 0 r):=hf.comp (differentiableOn_id.add (differentiableOn_const z))
    (fun w hw=>by simpa [dist_eq_norm] using hw)
  have H:=analytic_center_disk_submean g r hr hg s hs
  have htrans:(∫ w in closedBall (0:ℂ) r,‖g w‖^s ∂areaMeasure)=
      ∫ w in closedBall z r,‖f w‖^s ∂areaMeasure:=by
    rw [←integral_indicator measurableSet_closedBall,←integral_indicator measurableSet_closedBall]
    rw [←integral_add_right_eq_self (μ:=areaMeasure) ((closedBall z r).indicator (fun w=>‖f w‖^s)) z]
    apply integral_congr_ae
    filter_upwards with w
    have he:w+z∈closedBall z r ↔ w∈closedBall (0:ℂ) r:=by simp [dist_eq_norm]
    by_cases hw:w∈closedBall (0:ℂ) r
    · rw [indicator_of_mem hw,indicator_of_mem (he.mpr hw)]
    · rw [indicator_of_notMem hw,indicator_of_notMem (fun h=>hw (he.mp h))]
  rw [htrans] at H
  have H':r^2*‖f z‖^s≤∫ w in closedBall z r,‖f w‖^s ∂areaMeasure:=by simpa [g] using H
  rw [←ENNReal.ofReal_mul (sq_nonneg r),←ofReal_integral_eq_lintegral_ofReal
    ((hf.continuousOn.norm.rpow_const (fun _ _=>Or.inr hs.le)).integrableOn_compact
      (isCompact_closedBall z r))
    (ae_of_all _ (fun _=>Real.rpow_nonneg (norm_nonneg _) _))]
  exact ENNReal.ofReal_le_ofReal H'

theorem polydiscAnalytic_measurable_zero {d:ℕ} (f:(Fin d→ℂ)→ℂ)
    (hf:PolydiscAnalytic f) (hzero:∀ x∉polydisc d 1,f x=0):Measurable f:=by
  have H:((polydisc d 1).piecewise f (fun _=>0))=f:=by
    funext x
    by_cases h:x∈polydisc d 1 <;> simp [h,hzero]
  rw [←H]
  exact hf.1.measurable_piecewise continuousOn_const (polydisc_isOpen d 1).measurableSet

theorem product_disk_submean {d:ℕ} (f:(Fin d→ℂ)→ℂ) (hf:PolydiscAnalytic f) (hm:Measurable f)
    (z:Fin d→ℂ) (r:Fin d→ℝ) (hr:∀ j,0<r j) (hzr:∀ j,‖z j‖+r j<1) (s:ℝ) (hs:0<s):
    (∏ j,areaMeasure (closedBall (z j) (r j)))*ENNReal.ofReal (‖f z‖^s) ≤
      ∫⁻ w in univ.pi (fun j=>closedBall (z j) (r j)),
        ENNReal.ofReal (‖f w‖^s) ∂bergmanMeasure d :=by
  induction d with
  | zero=>
    have hU:univ.pi (fun j:Fin 0=>closedBall (z j) (r j))=univ:=by ext x;simp
    simp only [hU,Measure.restrict_univ,Finset.univ_eq_empty,Finset.prod_empty,one_mul]
    have H:∀ w:Fin 0→ℂ,f w=f z:=fun w=>congrArg f (Subsingleton.elim _ _)
    simp [H,bergmanMeasure,Measure.pi_empty_univ]
  | succ n ih=>
    let zt:=Fin.tail z
    let rt:=Fin.tail r
    have hzt:zt∈polydisc n 1:=fun j=>by have H:=hzr j.succ; have H':=hr j.succ;dsimp [zt,Fin.tail];linarith
    let A:=∏ j:Fin n,areaMeasure (closedBall (zt j) (rt j))
    have hHead:DifferentiableOn ℂ (fun t=>f (Fin.cons t zt)) (closedBall (z 0) (r 0)):=by
      apply (analytic_slice_head f hf zt hzt).mono
      intro t ht
      have H:=norm_le_norm_add_norm_sub' t (z 0)
      have ht':‖t-z 0‖≤r 0:=by simpa [dist_eq_norm] using ht
      have K:=hzr 0
      simpa [dist_zero_right] using (show ‖t‖<1 by linarith)
    have H0:=analytic_disk_submean _ (z 0) (r 0) (hr 0) hHead s hs
    rw [←area_volume (z 0) (r 0) (hr 0).le,Fin.cons_self_tail] at H0
    unfold bergmanMeasure
    rw [Measure.restrict_pi_pi,lintegral_product_split _ _ (by fun_prop)]
    rw [Fin.prod_univ_succ]
    change areaMeasure (closedBall (z 0) (r 0))*A*ENNReal.ofReal (‖f z‖^s) ≤ _
    calc
      _=A*(areaMeasure (closedBall (z 0) (r 0))*ENNReal.ofReal (‖f z‖^s)):=by ac_rfl
      _≤A*(∫⁻ t in closedBall (z 0) (r 0),ENNReal.ofReal (‖f (Fin.cons t zt)‖^s) ∂areaMeasure):=mul_le_mul_left' H0 _
      _=∫⁻ t in closedBall (z 0) (r 0),A*ENNReal.ofReal (‖f (Fin.cons t zt)‖^s) ∂areaMeasure:=by
        rw [lintegral_const_mul _]
        apply Measurable.ennreal_ofReal
        apply Measurable.pow_const
        apply Measurable.norm
        apply hm.comp
        exact measurable_cons.comp measurable_prodMk_right
      _≤_:=by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_closedBall] with t ht
        have H:=norm_le_norm_add_norm_sub' t (z 0)
        have ht':‖t-z 0‖≤r 0:=by simpa [dist_eq_norm] using ht
        have ht1:‖t‖<1:=by linarith [hzr 0]
        have Hm:Measurable (fun x:Fin n→ℂ=>f (Fin.cons t x)):=hm.comp (continuous_cons_const t).measurable
        have H':=ih (fun x=>f (Fin.cons t x)) (analytic_slice_tail f hf t ht1) Hm zt rt
          (fun j=>hr j.succ) (fun j=>hzr j.succ)
        unfold bergmanMeasure at H'
        rw [Measure.restrict_pi_pi] at H'
        exact H'
end
end R466
