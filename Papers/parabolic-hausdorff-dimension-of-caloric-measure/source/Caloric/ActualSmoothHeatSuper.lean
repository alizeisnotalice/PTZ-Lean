import Caloric.ActualHeatDistribution
import Caloric.ActualHeatPolarBall

/-! Actual regularized fundamental heat source is globally C² and
a nonnegative classical supersolution. No delta singularity at source:
time multiplier is the already checked smooth monotone cutoff, so the
only heat defect is minus its time derivative times the positive kernel.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory InnerProductSpace BigOperators Classical
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real
set_option maxHeartbeats 1800000

theorem truncatedPhysicalHeat_nonneg {n:ℕ}(ε:ℝ)(z:OrdinaryST n):
    0≤truncatedPhysicalHeat ε z:=
  mul_nonneg (positiveTimeCut_range _ _).1 (heatKernel_nonneg _ _)

theorem truncatedPhysicalHeat_le_kernel {n:ℕ}(ε:ℝ)(z:OrdinaryST n):
    truncatedPhysicalHeat ε z≤physicalKernel z:=
  mul_le_of_le_one_left (heatKernel_nonneg _ _) (positiveTimeCut_range _ _).2

theorem truncatedPhysicalHeat_spatialPartial_cut {n:ℕ}{ε:ℝ}(hε:0<ε)
    (x e:Spatial n){t:ℝ}(ht:0<t):
    ordinaryPartial (e,0) (truncatedPhysicalHeat ε) (x,t)=
      positiveTimeCut (ε/3) t*
        (-heatKernel x t/(2*t)*⟪x,e⟫_ℝ):=by
  rw [ordinaryPartial_line_eq ((truncatedPhysicalHeat_contDiff hε).differentiable (by norm_num) (x,t))]
  have he:(fun u:ℝ=>truncatedPhysicalHeat ε ((x,t)+u • (e,0)))=
      fun u=>positiveTimeCut (ε/3) t*heatKernel (x+u • e) t:=by
    funext u
    change positiveTimeCut (ε/3) (t+u*0)*heatKernel (x+u • e) (t+u*0)=_
    simp
  rw [he]
  simpa using ((heatKernel_line_hasDerivAt x e ht 0).const_mul
    (positiveTimeCut (ε/3) t)).deriv

theorem truncatedPhysicalHeat_spatialSecond_cut {n:ℕ}{ε:ℝ}(hε:0<ε)
    (x e:Spatial n){t:ℝ}(ht:0<t):
    ordinarySecond (e,0) (truncatedPhysicalHeat ε) (x,t)=
      positiveTimeCut (ε/3) t*
        (heatKernel x t*(⟪x,e⟫_ℝ^2/(4*t^2)-‖e‖^2/(2*t))):=by
  unfold ordinarySecond
  rw [ordinaryPartial_line_eq ((ordinaryPartial_contDiff (e,0)
    (truncatedPhysicalHeat_contDiff hε)).differentiable (by norm_num) (x,t))]
  have he:(fun u:ℝ=>ordinaryPartial (e,0) (truncatedPhysicalHeat ε) ((x,t)+u • (e,0)))=
      fun u=>positiveTimeCut (ε/3) t*
        (-heatKernel (x+u • e) t/(2*t)*⟪x+u • e,e⟫_ℝ):=by
    funext u
    have he':((x,t):OrdinaryST n)+u • (e,0)=(x+u • e,t):=by
      apply Prod.ext
      · rfl
      · change t+u*0=t;simp
    rw [he',truncatedPhysicalHeat_spatialPartial_cut hε _ _ ht]
  rw [he]
  simpa using ((heatKernel_lineFirst_hasDerivAt x e ht 0).const_mul
    (positiveTimeCut (ε/3) t)).deriv

theorem truncatedPhysicalHeat_temporalPartial_cut {n:ℕ}{ε:ℝ}(hε:0<ε)
    (x:Spatial n){t:ℝ}(ht:0<t):
    ordinaryPartial (physTimeDir n) (truncatedPhysicalHeat ε) (x,t)=
      deriv (positiveTimeCut (ε/3)) t * heatKernel x t+
      positiveTimeCut (ε/3) t*
        (heatKernel x t*(-(n:ℝ)/(2*t)+‖x‖^2/(4*t^2))):=by
  rw [ordinaryPartial_line_eq ((truncatedPhysicalHeat_contDiff hε).differentiable (by norm_num) (x,t))]
  have he:(fun u:ℝ=>truncatedPhysicalHeat ε ((x,t)+u • physTimeDir n))=
      fun u=>positiveTimeCut (ε/3) (t+u)*heatKernel x (t+u):=by
    funext u
    simp [truncatedPhysicalHeat,physicalKernel,physTimeDir]
  rw [he]
  have hχ:HasDerivAt (positiveTimeCut (ε/3)) (deriv (positiveTimeCut (ε/3)) t) t:=
    ((positiveTimeCut_contDiff (ε:=ε/3)).differentiable (by norm_num) t).hasDerivAt
  have h:HasDerivAt (fun u=>positiveTimeCut (ε/3) u*heatKernel x u)
      _ t:=hχ.mul (heatKernel_time_hasDerivAt x ht)
  have h' : HasDerivAt (fun u=>positiveTimeCut (ε/3) u*heatKernel x u)
      (deriv (positiveTimeCut (ε/3)) t * heatKernel x t+
       positiveTimeCut (ε/3) t*(heatKernel x t*(-(n:ℝ)/(2*t)+‖x‖^2/(4*t^2))))
      ((fun u:ℝ=>t+u) 0):=by simpa using h
  have hh:=h'.comp 0 ((hasDerivAt_id (0:ℝ)).const_add t)
  simpa [Function.comp_def] using hh.deriv

theorem truncatedPhysicalHeat_super {n:ℕ}{ε:ℝ}(hε:0<ε)(z:OrdinaryST n):
    physDefect (truncatedPhysicalHeat ε) z≤0:=by
  rcases z with ⟨x,t⟩
  by_cases ht:0<t
  · unfold physDefect physLap physSpaceDir
    simp_rw [truncatedPhysicalHeat_spatialSecond_cut hε x _ ht]
    rw [truncatedPhysicalHeat_temporalPartial_cut hε x ht]
    simp_rw [EuclideanSpace.inner_basisFun_real,(EuclideanSpace.basisFun (Fin n) ℝ).norm_eq_one,
      one_pow,←Finset.mul_sum,Finset.sum_sub_distrib,←Finset.sum_div,
      Finset.sum_const, nsmul_eq_mul]
    have hsum : (∑ i : Fin n,(x i)^2)=‖x‖^2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      simp [Real.norm_eq_abs,sq_abs]
    rw [hsum]
    simp only [Finset.card_univ,Fintype.card_fin,mul_one]
    have he:0≤deriv (positiveTimeCut (ε/3)) t*heatKernel x t:=
      mul_nonneg (positiveTimeCut_deriv_nonneg (by positivity) _) (heatKernel_nonneg _ _)
    convert neg_nonpos.mpr he using 1 <;> ring
  · have htlt:t<ε/3:=lt_of_le_of_lt (le_of_not_gt ht) (by positivity)
    have he:truncatedPhysicalHeat ε=ᶠ[𝓝 ((x,t):OrdinaryST n)] (fun _=>0):=by
      filter_upwards [continuous_snd.continuousAt.eventually_lt_const htlt] with w hw
      simp [truncatedPhysicalHeat,positiveTimeCut_zero (by positivity :0<ε/3) hw.le]
    rw [physDefect_local_eq he]
    unfold physDefect physLap ordinarySecond ordinaryPartial
    simp

/-! Real spatial/time translation and positive scalar multiplication
preserve the actual classical heat defect. -/
theorem physDefect_translate_plus {n:ℕ}{v:OrdinaryST n→ℝ}(hv:ContDiff ℝ 2 v)(a z:OrdinaryST n):
    physDefect (fun w=>v (a+w)) z=physDefect v (a+z):=by
  unfold physDefect physLap
  simp_rw [ordinarySecond_translate hv a,ordinaryPartial_translate (hv.of_le (by norm_num)) a]

theorem ordinaryPartial_const_mul {n:ℕ}{v:OrdinaryST n→ℝ}(hv:ContDiff ℝ 1 v)(A:ℝ)(e z:OrdinaryST n):
    ordinaryPartial e (fun w=>A*v w) z=A*ordinaryPartial e v z:=by
  rw [ordinaryPartial_mul (differentiableAt_const _) (hv.differentiable (by norm_num) z)]
  simp [ordinaryPartial]

theorem physDefect_const_mul {n:ℕ}{v:OrdinaryST n→ℝ}(hv:ContDiff ℝ 2 v)(A:ℝ)(z:OrdinaryST n):
    physDefect (fun w=>A*v w) z=A*physDefect v z:=by
  have he(e:OrdinaryST n):ordinaryPartial e (fun w=>A*v w)=
      fun w=>A*ordinaryPartial e v w:=funext (ordinaryPartial_const_mul (hv.of_le (by norm_num)) A e)
  have h2(e:OrdinaryST n):ordinarySecond e (fun w=>A*v w) z=A*ordinarySecond e v z:=by
    unfold ordinarySecond
    rw [he,ordinaryPartial_const_mul (ordinaryPartial_contDiff e hv)]
  unfold physDefect physLap
  simp_rw [h2,he]
  rw [←Finset.mul_sum,mul_sub]

end Caloric.Actual
