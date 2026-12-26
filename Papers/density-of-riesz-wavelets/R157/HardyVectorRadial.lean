import R157.HardyRadialParseval
import R157.HardyNearOne
import R157.LpChannelPack
namespace R157
open Real
open MeasureTheory
open Set Filter Metric Complex Finset
open scoped Topology ENNReal lp BigOperators
noncomputable section
set_option maxHeartbeats 1400000
variable {m:ℕ}

def vectorSeries (a:ℕ→ChannelVector m)(z:ℂ):ChannelVector m:=∑'j,z^j•a j
lemma vectorSeries_abs_summable (a:ℕ→ChannelVector m){r:ℝ}(hr:0≤r)
    (hS:Summable (fun n=>‖a n‖*r^n)){z:ℂ}(hz:‖z‖≤r):
    Summable (fun n=>‖z^n•a n‖):=by
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun n=>?_) hS
  rw [norm_smul,norm_pow,mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz _) (norm_nonneg _)
lemma vectorSeries_coord (a:ℕ→ChannelVector m){r:ℝ}(hr:0≤r)
    (hS:Summable (fun n=>‖a n‖*r^n)){z:ℂ}(hz:‖z‖≤r)(α:Fin m):
    vectorSeries a z α=∑'j,a j α*z^j:=by
  have H:HasSum (fun n=>z^n•a n) (vectorSeries a z):=
    (vectorSeries_abs_summable a hr hS hz).of_norm.hasSum
  let E:ChannelVector m→L[ℂ]ℂ:=PiLp.proj 2 (𝕜:=ℂ) (fun _ : Fin m=>ℂ) α
  have h:=H.mapL E
  have hEq:∀n,E (z^n•a n)=a n α*z^n:=by intro n;change z^n*a n α=_;ring
  simp only [hEq] at h
  exact h.tsum_eq.symm

lemma weighted_sq_summable {E:Type*}[NormedAddCommGroup E](a:ℕ→E){r:ℝ}(hr:0≤r)
    (hA:Summable (fun n=>‖a n‖*r^n)):
    Summable (fun n=>‖a n‖^2*r^(2*n)):=by
  let B:=∑'n:ℕ,‖a n‖*r^n
  have hDom:Summable (fun n=>B*(‖a n‖*r^n)):=Summable.mul_left B hA
  apply Summable.of_nonneg_of_le (fun _=>by positivity) (fun n=>?_) hDom
  have hTerm:‖a n‖*r^n≤B:=by
    simpa only [Finset.sum_singleton,B] using hA.sum_le_tsum ({n}:Finset ℕ)
      (fun i _=>show 0≤‖a i‖*r^i by positivity)
  rw [show ‖a n‖^2*r^(2*n)=(‖a n‖*r^n)*(‖a n‖*r^n) by rw [Nat.mul_comm 2 n,pow_mul];ring]
  exact mul_le_mul_of_nonneg_right hTerm (by positivity)

/-- The true radial vector Parseval formula, by scalar orthogonality
on the actual circle and finite coordinate decomposition. -/
theorem vectorSeries_radial_parseval (a:ℕ→ChannelVector m){r:ℝ}(hr:0<r)
    (hA:Summable (fun n=>‖a n‖*r^n)):
    circleAverage (fun z=>‖vectorSeries a z‖^2) 0 r=∑'n,‖a n‖^2*r^(2*n):=by
  have hS:∀α:Fin m,Summable (fun n=>‖a n α‖*r^n):=by
    intro α
    apply Summable.of_nonneg_of_le (fun _=>by positivity) (fun n=>?_) hA
    exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le (a n) α) (by positivity)
  let F:=fun α:Fin m=>fun z:ℂ=>‖∑'n:ℕ,a n α*z^n‖^2
  have hEq:EqOn (fun z=>‖vectorSeries a z‖^2) (fun z=>∑α:Fin m,F α z) (sphere 0 |r|):=by
    intro z hz
    have hZ:‖z‖=r:=by simpa [Metric.mem_sphere,dist_zero_right,abs_of_pos hr] using hz
    change ‖vectorSeries a z‖^2=∑α:Fin m,F α z
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro α hα
    rw [vectorSeries_coord a hr.le hA hZ.le α]
  have hCont:∀α:Fin m,ContinuousOn (F α) (sphere (0:ℂ) r):=by
    intro α
    have hU:TendstoUniformlyOn (fun N=>hardyPolynomial (fun n=>a n α) N)
        (fun z:ℂ=>∑'n:ℕ,a n α*z^n) atTop (sphere 0 r):=
      tendstoUniformlyOn_tsum_nat (hS α) (fun n z hz=>by
        rw [norm_mul,norm_pow,show ‖z‖=r by simpa [Metric.mem_sphere,dist_zero_right] using hz])
    exact (hU.continuousOn (Frequently.of_forall (fun N=>(hardyPolynomial_continuous _ N).continuousOn))).norm.pow _
  rw [circleAverage_congr_sphere hEq,circleAverage_fun_sum]
  · simp_rw [F,hardy_radial_parseval_of_summable _ hr (hS _)]
    rw [←Summable.tsum_finsetSum]
    · apply tsum_congr
      intro n
      rw [←Finset.sum_mul,←EuclideanSpace.norm_sq_eq]
    · exact fun α _=>weighted_sq_summable (fun n=>a n α) hr.le (hS α)
  · exact fun α _=>(hCont α).circleIntegrable hr.le

lemma lpVector_abs_radial (a:ℓ²(ℕ,ChannelVector m)){r:ℝ}(hr:0≤r)(hr1:r<1):
    Summable (fun n=>‖a n‖*r^n):=by
  have hG:Summable (fun n:ℕ=>‖a‖*r^n):=Summable.mul_left ‖a‖
    (summable_geometric_of_norm_lt_one (show ‖r‖<1 by simpa [Real.norm_of_nonneg hr] using hr1))
  exact Summable.of_nonneg_of_le (fun _=>by positivity)
    (fun n=>mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm (by norm_num) a n) (pow_nonneg hr _)) hG

lemma lpVector_radial_energy (a:ℓ²(ℕ,ChannelVector m)){r:ℝ}(hr:0<r)(hr1:r<1):
    circleAverage (fun z=>‖vectorSeries (fun n=>a n) z‖^2) 0 r≤‖a‖^2:=by
  rw [vectorSeries_radial_parseval _ hr (lpVector_abs_radial a hr.le hr1),lp_square_norm]
  have hS:=lp_vector_square_summable a
  have hSmall:Summable (fun n=>‖a n‖^2*r^(2*n)):=weighted_sq_summable _ hr.le (lpVector_abs_radial a hr.le hr1)
  exact hSmall.tsum_le_tsum (fun n=>mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hr.le hr1.le)) hS

/-- Uniform actual radial L² energy implies ℓ² membership and norm
budget for the underlying vector coefficient sequence. -/
theorem vector_radial_energy_to_lp (a:ℕ→ChannelVector m)(B:ℝ)(hB:0≤B)
    (hAbs:∀ r:ℝ,0 < r → r < 1 → Summable (fun n=>‖a n‖*r^n))
    (hEnergy:∀ r:ℝ,0 < r → r < 1 → circleAverage (fun z=>‖vectorSeries a z‖^2) 0 r≤B^2):
    ∃hMem:Memℓp a 2,‖(⟨a,hMem⟩:ℓ²(ℕ,ChannelVector m))‖≤B:=by
  have hFin:∀s:Finset ℕ,∑n∈s,‖a n‖^2≤B^2:=by
    intro s
    have hR:∀ r:ℝ,0 < r → r < 1 → ∑n∈s,‖a n‖^2*r^(2*n)≤B^2:=by
      intro r hr hr1
      have H:=hEnergy r hr hr1
      rw [vectorSeries_radial_parseval a hr (hAbs r hr hr1)] at H
      exact ((weighted_sq_summable _ hr.le (hAbs r hr hr1)).sum_le_tsum s
        (fun n _=>show 0≤‖a n‖^2*r^(2*n) by positivity)).trans H
    have hCont:Continuous (fun r:ℝ=>∑n∈s,‖a n‖^2*r^(2*n)):=by fun_prop
    have hL:Tendsto (fun k=>∑n∈s,‖a n‖^2*(hardyNearOne k)^(2*n)) atTop (𝓝 (∑n∈s,‖a n‖^2)):=by
      simpa [Function.comp_def] using hCont.continuousAt.tendsto.comp hardyNearOne_tendsto
    exact le_of_tendsto hL (Eventually.of_forall (fun k=>hR _ (hardyNearOne_pos k) (hardyNearOne_lt k)))
  have hs:Summable (fun n=>‖a n‖^2):=summable_of_sum_le (fun _=>sq_nonneg _) hFin
  have hMem:Memℓp a 2:=by
    apply memℓp_gen
    simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using hs
  refine ⟨hMem,le_of_sq_le_sq ?_ hB⟩
  rw [lp_square_norm]
  exact hs.tsum_le_of_sum_le hFin
end
end R157
