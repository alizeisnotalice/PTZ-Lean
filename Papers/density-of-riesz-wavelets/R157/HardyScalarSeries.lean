import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.Algebra.InfiniteSum.Ring
namespace R157
open Set Filter Metric
open scoped ENNReal Topology lp NNReal
noncomputable section
set_option maxHeartbeats 1000000
abbrev ScalarHardy:=ℓ²(ℕ,ℂ)
def hardyScalarSeries (a:ScalarHardy):FormalMultilinearSeries ℂ ℂ ℂ:=
  FormalMultilinearSeries.ofScalars ℂ (fun n=>a n)
def hardyScalarFun (a:ScalarHardy):ℂ→ℂ:=(hardyScalarSeries a).sum
lemma hardyScalar_tsum (a:ScalarHardy)(z:ℂ):hardyScalarFun a z=∑'n:ℕ,a n*z^n:=by
  simpa [hardyScalarFun,hardyScalarSeries,FormalMultilinearSeries.ofScalarsSum] using
    FormalMultilinearSeries.ofScalars_sum_eq (fun n=>a n) z
lemma hardyScalar_coeff_bound (a:ScalarHardy)(n:ℕ):‖a n‖≤‖a‖:=
  lp.norm_apply_le_norm (by norm_num) _ _
lemma hardyScalar_summable_norm (a:ScalarHardy){r:ℝ}(hr:0≤r)(hr1:r<1):
    Summable (fun n:ℕ=>‖a n‖*r^n):=by
  have hG:Summable (fun n:ℕ=>‖a‖*r^n):=
    Summable.mul_left ‖a‖ (summable_geometric_of_norm_lt_one (show ‖r‖<1 by simpa [Real.norm_of_nonneg hr] using hr1))
  exact Summable.of_nonneg_of_le (fun _=>by positivity)
    (fun n=>mul_le_mul_of_nonneg_right (hardyScalar_coeff_bound a n) (pow_nonneg hr _)) hG
lemma hardyScalar_radius (a:ScalarHardy):1≤(hardyScalarSeries a).radius:=by
  apply ENNReal.le_of_forall_nnreal_lt
  intro r hr
  have hr':(r:ℝ)<1:=by exact_mod_cast hr
  apply FormalMultilinearSeries.le_radius_of_summable_norm
  simpa [hardyScalarSeries,FormalMultilinearSeries.ofScalars_norm] using hardyScalar_summable_norm a r.coe_nonneg hr'
lemma hardyScalar_analytic (a:ScalarHardy):AnalyticOnNhd ℂ (hardyScalarFun a) (ball 0 1):=by
  intro z hz
  have hRad:=hardyScalar_radius a
  apply (hardyScalarSeries a).analyticOnNhd
  have hZ:‖z‖<1:=by simpa [Metric.mem_ball,dist_zero_right] using hz
  refine (show edist z 0<(1:ℝ≥0∞) by rw [edist_dist,dist_zero_right,ENNReal.ofReal_lt_one];exact hZ).trans_le hRad

lemma hardyScalar_zero (a:ScalarHardy):hardyScalarFun a 0=a 0:=by
  simpa [hardyScalarFun,hardyScalarSeries,FormalMultilinearSeries.ofScalarsSum] using
    FormalMultilinearSeries.ofScalarsSum_zero (E:=ℂ) (fun n=>a n)
lemma hardyScalar_deriv_zero (a:ScalarHardy):deriv (hardyScalarFun a) 0=a 1:=by
  have h:=((hardyScalarSeries a).hasFPowerSeriesOnBall (zero_lt_one.trans_le (hardyScalar_radius a))).hasFPowerSeriesAt.deriv
  simpa [hardyScalarFun,hardyScalarSeries,FormalMultilinearSeries.ofScalars] using h

lemma hardyScalar_actual_summable (a:ScalarHardy){z:ℂ}(hz:‖z‖<1):
    Summable (fun n:ℕ=>a n*z^n):=by
  apply Summable.of_norm
  simpa [norm_mul,norm_pow] using hardyScalar_summable_norm a (norm_nonneg z) hz

lemma hardyScalar_sub (a b:ScalarHardy){z:ℂ}(hz:‖z‖<1):
    hardyScalarFun (a-b) z=hardyScalarFun a z-hardyScalarFun b z:=by
  simp only [hardyScalar_tsum,lp.coeFn_sub,Pi.sub_apply,sub_mul]
  exact (hardyScalar_actual_summable a hz).tsum_sub (hardyScalar_actual_summable b hz)
lemma hardyScalar_bound (a:ScalarHardy){r:ℝ}(hr:0≤r)(hr1:r<1){z:ℂ}(hz:‖z‖≤r):
    ‖hardyScalarFun a z‖≤‖a‖/(1-r):=by
  rw [hardyScalar_tsum]
  have hS:Summable (fun n:ℕ=>‖a n*z^n‖):=by
    simpa [norm_mul,norm_pow] using hardyScalar_summable_norm a (norm_nonneg z) (hz.trans_lt hr1)
  refine (norm_tsum_le_tsum_norm hS).trans ?_
  have hG:Summable (fun n:ℕ=>‖a‖*r^n):=
    Summable.mul_left ‖a‖ (summable_geometric_of_norm_lt_one (show ‖r‖<1 by simpa [Real.norm_of_nonneg hr] using hr1))
  have hP:∀n:ℕ,‖a n*z^n‖≤‖a‖*r^n:=by
    intro n
    rw [norm_mul,norm_pow]
    exact mul_le_mul (hardyScalar_coeff_bound a n) (pow_le_pow_left₀ (norm_nonneg z) hz _) (by positivity) (norm_nonneg _)
  refine (hS.tsum_le_tsum hP hG).trans_eq ?_
  rw [tsum_mul_left,tsum_geometric_of_norm_lt_one (show ‖r‖<1 by simpa [Real.norm_of_nonneg hr] using hr1),div_eq_mul_inv]

/-- Exact actual norm topology of H² gives local uniform convergence
on the unit disk, with the explicit geometric receiver. -/
theorem hardyScalar_norm_to_locallyUniform {a:ScalarHardy}{A:ℕ→ScalarHardy}
    (h:Tendsto A atTop (𝓝 a)):
    TendstoLocallyUniformlyOn (fun n=>hardyScalarFun (A n)) (hardyScalarFun a) atTop (ball 0 1):=by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).2
  intro K hK hKC
  by_cases hEmpty:K=∅
  · subst K;exact tendstoUniformlyOn_empty
  obtain ⟨z,hz,hMax⟩:=hKC.exists_isMaxOn (Set.nonempty_iff_ne_empty.mpr hEmpty) continuous_norm.continuousOn
  let r:=‖z‖
  have hr:0≤r:=norm_nonneg _
  have hr1:r<1:=by simpa [r,Metric.mem_ball,dist_zero_right] using hK hz
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hNorm:Tendsto (fun n=>‖A n-a‖) atTop (𝓝 0):=by
    have hd:Tendsto (fun n=>A n-a) atTop (𝓝 (a-a)):=h.sub tendsto_const_nhds
    simpa [Function.comp_def] using continuous_norm.continuousAt.tendsto.comp hd
  filter_upwards [hNorm.eventually (gt_mem_nhds (mul_pos hε (sub_pos.mpr hr1)))] with n hn x hx
  have hX:‖x‖≤r:=hMax hx
  rw [dist_comm,dist_eq_norm,←hardyScalar_sub _ _ (hX.trans_lt hr1)]
  exact (hardyScalar_bound (A n-a) hr hr1 hX).trans_lt ((div_lt_iff₀ (sub_pos.mpr hr1)).2 hn)
end
end R157
