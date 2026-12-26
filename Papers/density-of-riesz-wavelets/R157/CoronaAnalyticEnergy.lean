import R157.CoronaWeightedEnergy
import R157.CoronaWeightedReal
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Operator.Bilinear
namespace R157
open Real
open Set Filter MeasureTheory Metric Complex
open scoped Topology BigOperators NNReal ENNReal ComplexConjugate
noncomputable section
set_option maxHeartbeats 600000

lemma oneVariable_multilinear_diag {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E]
    (p:FormalMultilinearSeries ℂ ℂ E)(n:ℕ)(z:ℂ):
    p n (fun _=>z)=z^n•p.coeff n:=by
  have H:ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (p.coeff n)=p n:=
    ContinuousMultilinearMap.mkPiRing_apply_one_eq_self (p n)
  rw [←H,ContinuousMultilinearMap.mkPiRing_apply]
  simp

lemma corona_summable_norm_square {a:ℕ→ℂ}(h:Summable (fun n=>‖a n‖)):
    Summable (fun n=>‖a n‖^2):=by
  let B:=∑'n,‖a n‖
  apply Summable.of_nonneg_of_le (fun _=>sq_nonneg _) (fun n=>?_) (Summable.mul_left B h)
  have H:‖a n‖≤B:=by
    simpa [B] using h.le_tsum n (fun _ _=>norm_nonneg _)
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right H (norm_nonneg _)

/-- An actual analytic function near the closed disk has Taylor
coefficients and derivative Taylor coefficients both absolutely
summable at radius one. Derived from Cauchy's genuine power series,
also for the actual derivative; no formal derivative identity is
imposed as a premise. -/
theorem corona_actual_analytic_coeffs {R:ℝ}(hR:1<R){f:ℂ→ℂ}
    (hf:AnalyticOnNhd ℂ f (ball 0 R)):
    ∃a:ℕ→ℂ,
      Summable (fun n=>‖a n‖) ∧ Summable (fun n=>‖((n+1:ℕ):ℂ)*a (n+1)‖) ∧
      EqOn f (fun z=>∑'n,a n*z^n) (closedBall 0 1) ∧
      EqOn (deriv f) (fun z=>∑'n,((n+1:ℕ):ℂ)*a (n+1)*z^n) (closedBall 0 1):=by
  let r:ℝ≥0:=⟨(1+R)/2,by linarith⟩
  have hr:0<r:=by change (0:ℝ)<(1+R)/2;linarith
  have hr1:1<(r:ℝ):=by change (1:ℝ)<(1+R)/2;linarith
  have hrR:(r:ℝ)<R:=by change (1+R)/2<R;linarith
  let p:=cauchyPowerSeries f 0 r
  have hp:HasFPowerSeriesOnBall f p 0 r:=
    (hf.differentiableOn.mono (closedBall_subset_ball hrR)).hasFPowerSeriesOnBall hr
  let a:=p.coeff
  let b:=fun n:ℕ=>((n+1:ℕ):ℂ)*a (n+1)
  have hrP:(1:ℝ≥0∞)<p.radius:=(by exact_mod_cast hr1:1<(r:ℝ≥0∞)).trans_le hp.r_le
  have hCoeff:∀n,‖a n‖≤‖p n‖:=fun n=>by
    change ‖p n (fun _=>1)‖≤‖p n‖
    simpa only [norm_one,Finset.prod_const_one,mul_one] using (p n).le_opNorm (fun _=>1)
  have hbCoeff:∀n,‖b n‖≤‖p.derivSeries n‖:=by
    intro n
    have he:b n=p.derivSeries.coeff n 1:=by
      rw [FormalMultilinearSeries.derivSeries_coeff_one]
      change ((n+1:ℕ):ℂ)*a (n+1)=(n+1)•a (n+1)
      simp [nsmul_eq_mul]
    rw [he]
    refine ((p.derivSeries.coeff n).le_opNorm 1).trans ?_
    rw [norm_one,mul_one]
    change ‖p.derivSeries n (fun _=>1)‖≤‖p.derivSeries n‖
    simpa only [norm_one,Finset.prod_const_one,mul_one] using (p.derivSeries n).le_opNorm (fun _=>1)
  have hsP:Summable (fun n=>‖p n‖):=by simpa using p.summable_norm_mul_pow (r:=1) hrP
  have hsD:Summable (fun n=>‖p.derivSeries n‖):=by
    simpa using p.derivSeries.summable_norm_mul_pow (r:=1) (hrP.trans_le p.radius_le_radius_derivSeries)
  refine ⟨a,Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hCoeff hsP,
    Summable.of_nonneg_of_le (fun _=>norm_nonneg _) hbCoeff hsD,?_ ,?_⟩
  · intro z hz
    have hzR:z∈Metric.eball (0:ℂ) (r:ℝ≥0∞):=by
      rw [Metric.mem_eball,edist_dist,dist_zero_right]
      rw [←ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hr) |>.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hr1)
    have H:=hp.hasSum hzR
    simpa only [oneVariable_multilinear_diag,zero_add,smul_eq_mul,mul_comm,a] using H.tsum_eq.symm
  · intro z hz
    have hzR:z∈Metric.eball (0:ℂ) (r:ℝ≥0∞):=by
      rw [Metric.mem_eball,edist_dist,dist_zero_right]
      rw [←ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hr) |>.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hr1)
    let ev:(ℂ→L[ℂ]ℂ)→L[ℂ]ℂ:=ContinuousLinearMap.apply ℂ ℂ 1
    have H:=(hp.fderiv.hasSum hzR).mapL ev
    have hTerm:∀n,ev (p.derivSeries n (fun _=>z))=b n*z^n:=by
      intro n
      rw [oneVariable_multilinear_diag,map_smul]
      change z^n*(p.derivSeries.coeff n) 1=b n*z^n
      rw [FormalMultilinearSeries.derivSeries_coeff_one]
      simp [b,a,nsmul_eq_mul,mul_comm]
    simp only [hTerm] at H
    have hD:ev (fderiv ℂ f z)=deriv f z:=by
      change (fderiv ℂ f z) 1=deriv f z
      rw [fderiv_eq_smul_deriv,one_smul]
    simpa only [zero_add,hD,b] using H.tsum_eq.symm

lemma coronaWeightedEnergy_congr {f g:ℂ→ℂ}
    (h:EqOn f g (closedBall 0 1)):coronaWeightedEnergy f=coronaWeightedEnergy g:=by
  unfold coronaWeightedEnergy
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le (show (0:ℝ)≤1 by norm_num)] at hr
  apply congrArg (fun y:ℝ=>coronaDiskWeight r*y)
  apply circleAverage_congr_sphere
  intro z hz
  change ‖f z‖^2=‖g z‖^2
  rw [h (coronaSphere_sub_disk hr hz)]

/-- Actual analytic weighted area derivative budget controlled by the
literal normalized boundary circle energy. Applies to the products
f_i h of the Corona row as well as to h and every analytic test q. -/
theorem corona_analytic_weighted_energy {R:ℝ}(hR:1<R){f:ℂ→ℂ}
    (hf:AnalyticOnNhd ℂ f (ball 0 R)):
    coronaWeightedEnergy f≤circleAverage (fun z=>‖f z‖^2) 0 1 ∧
    coronaWeightedEnergy (deriv f)≤circleAverage (fun z=>‖f z‖^2) 0 1:=by
  obtain ⟨a,ha,hb,hF,hF'⟩:=corona_actual_analytic_coeffs hR hf
  have haSq:=corona_summable_norm_square ha
  have hbSq:=corona_summable_norm_square hb
  have hBd:circleAverage (fun z=>‖f z‖^2) 0 1=∑'n,‖a n‖^2:=by
    rw [circleAverage_congr_sphere (show EqOn (fun z=>‖f z‖^2)
      (fun z=>‖∑'n,a n*z^n‖^2) (sphere 0 |(1:ℝ)|) from fun z hz=>by
        change ‖f z‖^2=‖∑'n,a n*z^n‖^2
        rw [hF (coronaSphere_sub_disk (by norm_num: (1:ℝ)∈Icc 0 1) hz)]),
      hardy_radial_parseval_of_summable _ (by norm_num:0<(1:ℝ)) (by simpa using ha)]
    simp
  constructor
  · rw [coronaWeightedEnergy_congr hF,corona_weighted_energy_coeff a ha haSq,hBd]
    have hTerm:∀n,‖a n‖^2*coronaRadialMoment n≤‖a n‖^2:=
      fun n=>mul_le_of_le_one_right (sq_nonneg _) (coronaRadialMoment_le_one n)
    exact (Summable.of_nonneg_of_le (fun n=>mul_nonneg (sq_nonneg _) (coronaRadialMoment_nonneg n))
      hTerm haSq).tsum_le_tsum hTerm haSq
  · rw [coronaWeightedEnergy_congr hF',hBd]
    exact corona_weighted_derivative_energy_bound a haSq hb hbSq
end
end R157
