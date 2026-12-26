import R157.HardyRadialParseval
import R157.HardyEntropyUpper
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
namespace R157
open Real
open MeasureTheory
open Set Filter Metric Complex Finset
open scoped ENNReal Topology ComplexConjugate lp NNReal
noncomputable section
set_option maxHeartbeats 1400000

lemma scalar_multilinear_diag (P:FormalMultilinearSeries ℂ ℂ ℂ)(n:ℕ)(z:ℂ):
    P n (fun _=>z)=P n (fun _=>1)*z^n:=by
  have H: (fun _:Fin n=>z)=(fun i=>(fun _:Fin n=>z) i•(fun _:Fin n=>(1:ℂ)) i):=by funext i;simp
  rw [H,(P n).map_smul_univ]
  simp [smul_eq_mul,mul_comm]
lemma scalar_multilinear_coeff_le (P:FormalMultilinearSeries ℂ ℂ ℂ)(n:ℕ):
    ‖P n (fun _=>1)‖ ≤ ‖P n‖:=by
  simpa using (P n).le_opNorm (fun _=>(1:ℂ))

/-- The actual analytic H² coefficient realization: radial energy ≤1 on
all interior circles gives true ℓ² coefficients of norm ≤ 1. The full
Taylor series identity on the disk and the first derivative are proved. -/
theorem actual_analytic_Hardy_coefficients {f:ℂ→ℂ}
    (hf:AnalyticOnNhd ℂ f (ball 0 1))
    (hH:∀r:ℝ,0 < r → r < 1 → circleAverage (fun z=>‖f z‖^2) 0 r ≤ 1):
    ∃a:ScalarHardy,‖a‖ ≤ 1 ∧ EqOn (hardyScalarFun a) f (ball 0 1) ∧ a 1=deriv f 0:=by
  have h0:AnalyticAt ℂ f 0:=hf 0 (mem_ball_self zero_lt_one)
  obtain ⟨P,hP⟩:=h0
  let a:ℕ→ℂ:=fun n=>P n (fun _=>1)
  have hR:∀r:ℝ,0 < r → r < 1 → 
      ∃ρ:ℝ≥0,r<(ρ:ℝ) ∧ HasFPowerSeriesOnBall f P 0 (ρ:ℝ≥0∞):=by
    intro r hr hr1
    let ρ:ℝ≥0:=⟨(r+1)/2,by positivity⟩
    have hρ:0<ρ:=by change (0:ℝ)<(r+1)/2;positivity
    have hrρ:r<(ρ:ℝ):=by change r<(r+1)/2;linarith
    have hρ1:(ρ:ℝ)<1:=by change (r+1)/2<1;linarith
    have hF:HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 ρ) 0 ρ:=
      (hf.differentiableOn.mono (closedBall_subset_ball hρ1)).hasFPowerSeriesOnBall hρ
    have he:P=cauchyPowerSeries f 0 ρ:=hP.eq_formalMultilinearSeries hF.hasFPowerSeriesAt
    exact ⟨ρ,hrρ,he ▸ hF⟩
  have hS:∀r:ℝ,0 < r → r < 1 → Summable (fun n:ℕ=>‖a n‖*r^n):=by
    intro r hr hr1
    obtain ⟨ρ,hrρ,hF⟩:=hR r hr hr1
    let r0:ℝ≥0:=⟨r,hr.le⟩
    have hLT:(r0:ℝ≥0∞)<P.radius:=lt_of_lt_of_le (by exact_mod_cast hrρ) hF.r_le
    apply Summable.of_nonneg_of_le (fun _=>by positivity) (fun n=>?_ ) (P.summable_norm_mul_pow hLT)
    exact mul_le_mul_of_nonneg_right (scalar_multilinear_coeff_le P n) (pow_nonneg hr.le _)
  have hSum:∀r:ℝ,0 < r → r < 1 → ∀z∈closedBall (0:ℂ) r,f z=∑'n:ℕ,a n*z^n:=by
    intro r hr hr1 z hz
    obtain ⟨ρ,hrρ,hF⟩:=hR r hr hr1
    have hNorm:‖z‖ ≤ r:=by simpa [Metric.mem_closedBall,dist_zero_right] using hz
    have hzR:z∈Metric.eball (0:ℂ) (ρ:ℝ≥0∞):=by
      rw [Metric.mem_eball,edist_dist,dist_zero_right]
      rw [←ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (norm_nonneg _) (hNorm.trans_lt hrρ)) |>.2 (hNorm.trans_lt hrρ)
    have H:=hF.hasSum hzR
    have hEq:(fun n=>P n (fun _=>z))=(fun n=>a n*z^n):=by
      funext n;exact scalar_multilinear_diag P n z
    have HH:=H.tsum_eq.symm
    rw [zero_add,hEq] at HH
    exact HH
  have hEnergy:∀r:ℝ,0 < r → r < 1 → ∑'n:ℕ,‖a n‖^2*r^(2*n) ≤ 1:=by
    intro r hr hr1
    have hEq:Set.EqOn (fun z=>‖f z‖^2)
        (fun z=>‖∑'n:ℕ,a n*z^n‖^2) (sphere 0 |r|):=by
      intro z hz
      rw [abs_of_pos hr] at hz
      change ‖f z‖^2=‖∑'n:ℕ,a n*z^n‖^2
      rw [hSum r hr hr1 z (sphere_subset_closedBall hz)]
    have H:=hH r hr hr1
    rw [circleAverage_congr_sphere hEq,hardy_radial_parseval_of_summable a hr (hS r hr hr1)] at H
    exact H
  have hBound:∀S:Finset ℕ,∑n∈S,‖a n‖^2 ≤ 1:=by
    intro S
    have hRsum:∀r:ℝ,0 < r → r < 1 → Summable (fun n=>‖a n‖^2*r^(2*n)):=by
      intro r hr hr1
      let b:=fun n=>‖a n‖*r^n
      let B:=∑'n:ℕ,b n
      have hb:Summable b:=hS r hr hr1
      have hDom:Summable (fun n=>B*b n):=Summable.mul_left B hb
      apply Summable.of_nonneg_of_le (fun _=>by positivity) (fun n=>?_ ) hDom
      have hTerm:b n ≤ B:=by
        have H:=hb.sum_le_tsum ({n}:Finset ℕ) (fun i _=>show 0 ≤ b i by unfold b;positivity)
        simpa only [Finset.sum_singleton,B] using H
      have hEq:‖a n‖^2*r^(2*n)=b n*b n:=by unfold b;rw [Nat.mul_comm 2 n,pow_mul];ring
      rw [hEq]
      exact mul_le_mul_of_nonneg_right hTerm (by unfold b;positivity)
    have hFin:∀r:ℝ,0 < r → r < 1 → ∑n∈S,‖a n‖^2*r^(2*n) ≤ 1:=by
      intro r hr hr1
      exact ((hRsum r hr hr1).sum_le_tsum S (fun n _=>show 0 ≤ ‖a n‖^2*r^(2*n) by positivity)).trans
        (hEnergy r hr hr1)
    have hCont:Continuous (fun r:ℝ=>∑n∈S,‖a n‖^2*r^(2*n)):=by fun_prop
    have hL:Tendsto (fun k=>∑n∈S,‖a n‖^2*(hardyNearOne k)^(2*n)) atTop (𝓝 (∑n∈S,‖a n‖^2)):=by
      simpa [Function.comp_def] using hCont.continuousAt.tendsto.comp hardyNearOne_tendsto
    exact le_of_tendsto hL (Eventually.of_forall (fun k=>hFin _ (hardyNearOne_pos k) (hardyNearOne_lt k)))
  have hMem:Memℓp a 2:=by
    apply memℓp_gen' (C:=1)
    intro S
    simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using hBound S
  let A:ScalarHardy:=⟨a,hMem⟩
  have hNorm:‖A‖ ≤ 1:=by
    have hSq:‖A‖^2=∑'n:ℕ,‖a n‖^2:=by
      simpa [A,ENNReal.toReal_natCast,Real.rpow_natCast] using lp.norm_rpow_eq_tsum (p:=2) (by norm_num) A
    have hS':Summable (fun n:ℕ=>‖a n‖^2):=by
      simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using (lp.memℓp A).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
    have H:(∑'n:ℕ,‖a n‖^2) ≤ 1:=hS'.tsum_le_of_sum_le hBound
    nlinarith [norm_nonneg A]
  refine ⟨A,hNorm,?_ ,?_⟩
  · intro z hz
    have hZ:‖z‖<1:=by simpa [Metric.mem_ball,dist_zero_right] using hz
    let r:ℝ:=(‖z‖+1)/2
    have hr:0<r:=by unfold r;positivity
    have hr1:r<1:=by unfold r;linarith
    have hzR:z∈closedBall (0:ℂ) r:=by rw [Metric.mem_closedBall,dist_zero_right];unfold r;linarith
    rw [hardyScalar_tsum,hSum r hr hr1 z hzR]
  · exact hP.deriv.symm
end
end R157
