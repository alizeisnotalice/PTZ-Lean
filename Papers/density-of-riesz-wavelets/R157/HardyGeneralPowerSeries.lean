import R157.HardyActualMultiplier
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
namespace R157
open Set Filter Metric Complex
open scoped Topology NNReal ENNReal BigOperators lp
noncomputable section
set_option maxHeartbeats 1200000
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℂ E][CompleteSpace E]

def generalPowerSeries (a:ℕ→E):FormalMultilinearSeries ℂ ℂ E:=
  fun j=>ContinuousMultilinearMap.mkPiRing ℂ (Fin j) (a j)
lemma generalPowerSeries_coeff_norm (a:ℕ→E)(j:ℕ):‖generalPowerSeries a j‖=‖a j‖:=by
  exact ContinuousMultilinearMap.norm_mkPiRing _
lemma generalPowerSeries_diag (a:ℕ→E)(j:ℕ)(z:ℂ):
    generalPowerSeries a j (fun _=>z)=z^j•a j:=by
  rw [generalPowerSeries,ContinuousMultilinearMap.mkPiRing_apply]
  simp
lemma generalPowerSeries_sum (a:ℕ→E)(z:ℂ):
    (generalPowerSeries a).sum z=∑'j:ℕ,z^j•a j:=by
  unfold FormalMultilinearSeries.sum
  simp_rw [generalPowerSeries_diag]
lemma generalPowerSeries_inj:Function.Injective (fun a:ℕ→E=>generalPowerSeries a):=by
  intro a b h
  funext j
  have H:=congrArg (fun P:FormalMultilinearSeries ℂ ℂ E=>P j (fun _=>1)) h
  change generalPowerSeries a j (fun _=>1)=generalPowerSeries b j (fun _=>1) at H
  rw [generalPowerSeries_diag,generalPowerSeries_diag,one_pow,one_smul,one_smul] at H
  exact H

lemma generalPowerSeries_radius (a:ℕ→E)
    (hA:∀ r:ℝ,0 ≤ r → r < 1 → Summable (fun j=>‖a j‖*r^j)):
    1 ≤ (generalPowerSeries a).radius:=by
  apply ENNReal.le_of_forall_nnreal_lt
  intro r hr
  have hr':(r:ℝ)<1:=by exact_mod_cast hr
  apply FormalMultilinearSeries.le_radius_of_summable_norm
  simpa only [generalPowerSeries_coeff_norm] using hA (r:ℝ) r.coe_nonneg hr'

theorem general_power_series_analytic (a:ℕ→E)
    (hA:∀ r:ℝ,0 ≤ r → r < 1 → Summable (fun j=>‖a j‖*r^j)):
    AnalyticOnNhd ℂ (fun z:ℂ=>∑'j:ℕ,z^j•a j) (ball 0 1):=by
  simp_rw [←generalPowerSeries_sum]
  refine (generalPowerSeries a).analyticOnNhd.mono ?_
  intro z hz
  have hZ:‖z‖<1:=by simpa [Metric.mem_ball,dist_zero_right] using hz
  exact (show edist z 0<(1:ℝ≥0∞) by rw [edist_dist,dist_zero_right,ENNReal.ofReal_lt_one];exact hZ).trans_le
    (generalPowerSeries_radius a hA)

/-- Actual vector/power series uniqueness directly from the kernel's
proved uniqueness of analytic power series (covers matrix entries
and the full finite-dimensional vector valued coefficient arrays). -/
theorem general_power_series_unique (a b:ℕ→E)
    (ha:∀ r:ℝ,0 ≤ r → r < 1 → Summable (fun j=>‖a j‖*r^j))
    (hb:∀ r:ℝ,0 ≤ r → r < 1 → Summable (fun j=>‖b j‖*r^j))
    (he:EqOn (fun z:ℂ=>∑'j,z^j•a j) (fun z=>∑'j,z^j•b j) (ball 0 1)):a=b:=by
  have hP:HasFPowerSeriesAt (fun z:ℂ=>∑'j,z^j•a j) (generalPowerSeries a) 0:=by
    simp_rw [←generalPowerSeries_sum]
    exact ((generalPowerSeries a).hasFPowerSeriesOnBall (zero_lt_one.trans_le (generalPowerSeries_radius a ha))).hasFPowerSeriesAt
  have hQ:HasFPowerSeriesAt (fun z:ℂ=>∑'j,z^j•b j) (generalPowerSeries b) 0:=by
    simp_rw [←generalPowerSeries_sum]
    exact ((generalPowerSeries b).hasFPowerSeriesOnBall (zero_lt_one.trans_le (generalPowerSeries_radius b hb))).hasFPowerSeriesAt
  have hLocal:(fun z:ℂ=>∑'j,z^j•a j)=ᶠ[𝓝 0](fun z=>∑'j,z^j•b j):=
    Filter.mem_of_superset (Metric.ball_mem_nhds (0:ℂ) zero_lt_one) he
  exact generalPowerSeries_inj ((hP.congr hLocal).eq_formalMultilinearSeries hQ)

/-- Actual Taylor coefficient reconstruction on the entire open disk
for an arbitrary Banach-valued analytic function. No Hardy energy is
needed here; its coefficients are absolutely summable on every
smaller circle by the power-series radius theorem. -/
theorem actual_Banach_analytic_coefficients {f:ℂ→E}(hf:AnalyticOnNhd ℂ f (ball 0 1)):
    ∃a:ℕ→E,(∀ r:ℝ,0 ≤ r → r < 1 → Summable (fun j=>‖a j‖*r^j))∧
      EqOn (fun z=>∑'j,z^j•a j) f (ball 0 1):=by
  obtain ⟨P,hP⟩:=hf 0 (mem_ball_self zero_lt_one)
  let a:=fun j=>P j (fun _=>1)
  have he:generalPowerSeries a=P:=by
    funext j
    exact ContinuousMultilinearMap.mkPiRing_apply_one_eq_self (P j)
  have hR:∀ r:ℝ,0 ≤ r → r < 1 → ∃ρ:ℝ≥0,r<(ρ:ℝ) ∧ HasFPowerSeriesOnBall f P 0 (ρ:ℝ≥0∞):=by
    intro r hr hr1
    let ρ:ℝ≥0:=⟨(r+1)/2,by positivity⟩
    have hρ:0<ρ:=by change (0:ℝ)<(r+1)/2;positivity
    have hrρ:r<(ρ:ℝ):=by change r<(r+1)/2;linarith
    have hρ1:(ρ:ℝ)<1:=by change (r+1)/2<1;linarith
    have hF:HasFPowerSeriesOnBall f (cauchyPowerSeries f 0 ρ) 0 ρ:=
      (hf.differentiableOn.mono (closedBall_subset_ball hρ1)).hasFPowerSeriesOnBall hρ
    have hEq:P=cauchyPowerSeries f 0 ρ:=hP.eq_formalMultilinearSeries hF.hasFPowerSeriesAt
    refine ⟨ρ,hrρ,?_⟩
    rw [hEq]
    exact hF
  refine ⟨a,?_ ,?_⟩
  · intro r hr hr1
    obtain ⟨ρ,hρ,hF⟩:=hR r hr hr1
    let t:ℝ≥0:=⟨r,hr⟩
    have ht:(t:ℝ≥0∞)<P.radius:=lt_of_lt_of_le (by exact_mod_cast hρ) hF.r_le
    have H:=P.summable_norm_mul_pow ht
    rw [←he] at H
    simp only [generalPowerSeries_coeff_norm] at H
    change Summable (fun n=>‖a n‖*r^n) at H
    exact H
  · intro z hz
    have hZ:‖z‖<1:=by simpa [Metric.mem_ball,dist_zero_right] using hz
    obtain ⟨ρ,hρ,hF⟩:=hR ‖z‖ (norm_nonneg z) hZ
    have hzR:z∈Metric.eball (0:ℂ) (ρ:ℝ≥0∞):=by
      rw [Metric.mem_eball,edist_dist,dist_zero_right]
      rw [←ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_lt_ofReal_iff_of_nonneg (norm_nonneg z)]
      exact hρ
    have H:=hF.hasSum hzR
    simpa only [←he,generalPowerSeries_diag,zero_add] using H.tsum_eq
end
end R157
