import Caloric.ActualJitterExpectation
import Caloric.ActualEntropyConvexError

/-! Literal weighted comparison response J of the source.  The k-th age
is determined by the actual two-sided Palm gap sample.  Bounds apply to
any measurable release weights in [1,A], in particular the actual
positive renewal series once its cap and measurability are established. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real intervalIntegral Finset

lemma actual_older_age_pos {r:ℝ} (hr:0<r) (ω:RenewalSample) (k:ℕ) :
    0<r+(k:ℝ)*pairSpacing+olderPalmExcess ω k := by
  have h0 := olderPalmExcess_nonneg ω k
  have h1 : 0≤(k:ℝ)*pairSpacing := by unfold pairSpacing;positivity
  linarith

lemma exteriorB_nonneg {h r:ℝ} (hh:0≤h) (hr:0<r) : 0≤exteriorB h r := by
  unfold exteriorB
  positivity

lemma exterior_weighted_integrable {A t:ℝ} (hA:1≤A) (ht:0<t)
    {a:ℝ→ℝ} (ha:Measurable a) (hb:∀ h∈Icc (0:ℝ) 1,1≤a h∧a h≤A) :
    IntervalIntegrable (fun h=>a h*exteriorB h t) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
  have hI : IntegrableOn (fun h=>A*exteriorB h t) (Icc (0:ℝ) 1) := by
    rw [←intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    exact (exteriorB_integrable_unit ht).const_mul _
  have hM : Measurable (fun h=>a h*exteriorB h t) := by unfold exteriorB;fun_prop
  apply Integrable.mono' hI hM.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with h hh
  have hp := exteriorB_nonneg hh.1 ht
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (le_trans zero_le_one (hb h hh).1) hp)]
  exact mul_le_mul_of_nonneg_right (hb h hh).2 hp

lemma exterior_weighted_bounds {A t:ℝ} (hA:1≤A) (ht:0<t)
    {a:ℝ→ℝ} (ha:Measurable a) (hb:∀ h∈Icc (0:ℝ) 1,1≤a h∧a h≤A) :
    exteriorJ t≤(∫ h in 0..1,a h*exteriorB h t) ∧
    (∫ h in 0..1,a h*exteriorB h t)≤A*exteriorJ t := by
  have hI := exterior_weighted_integrable hA ht ha hb
  rw [←exteriorB_integral_eq_J ht]
  constructor
  · exact intervalIntegral.integral_mono_on (by norm_num) (exteriorB_integrable_unit ht) hI (by
      intro h hh
      simpa using mul_le_mul_of_nonneg_right (hb h hh).1 (exteriorB_nonneg hh.1 ht))
  · rw [←intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by norm_num) hI ((exteriorB_integrable_unit ht).const_mul _) (by
      intro h hh
      exact mul_le_mul_of_nonneg_right (hb h hh).2 (exteriorB_nonneg hh.1 ht))

def steadyExteriorResponse (a:RenewalSample→ℕ→ℝ→ℝ) (r:ℝ) (ω:RenewalSample) (k:ℕ) : ℝ :=
  ∫ h in 0..1,a ω k h*exteriorB h (r+(k:ℝ)*pairSpacing+olderPalmExcess ω k)

def actualSteadyComparisonJ (a:RenewalSample→ℕ→ℝ→ℝ) (r:ℝ) (ω:RenewalSample) : ℝ :=
  steadyExteriorResponse a r ω 0+∑' k:ℕ,steadyExteriorResponse a r ω (k+1)

lemma older_nominal_power_summable {r:ℝ} (hr:0<r) :
    Summable (fun k:ℕ=>pairPower (r+(k+1:ℕ)*pairSpacing)) := by
  have hP:0<pairSpacing := by norm_num [pairSpacing]
  have he (k:ℕ) : pairPower (r+(k+1:ℕ)*pairSpacing)=
      affineDecay (r+pairSpacing) pairSpacing (3/2) k := by
    rw [pairPower_rpow (by positivity)]
    unfold affineDecay
    congr 1 <;> push_cast <;> ring
  simp_rw [he]
  exact affineDecay_summable (by positivity) (by norm_num [pairSpacing]) (by norm_num)

lemma actual_older_J_nominal_summable {r:ℝ} (hr:0<r) :
    Summable (fun k:ℕ=>exteriorJ (r+(k+1:ℕ)*pairSpacing)) := by
  have hP:0<pairSpacing := by norm_num [pairSpacing]
  apply Summable.of_nonneg_of_le (f:=fun k:ℕ=>pairPower (r+(k+1:ℕ)*pairSpacing)/(3*π))
  · intro k;exact (exteriorJ_pos (by positivity)).le
  · intro k;exact exteriorJ_upper (by positivity)
  · exact (older_nominal_power_summable hr).div_const _

lemma actual_older_J_summable {r:ℝ} (hr:0<r) (ω:RenewalSample) :
    Summable (fun k:ℕ=>exteriorJ (r+(k+1:ℕ)*pairSpacing+olderPalmExcess ω (k+1))) := by
  have hP:0<pairSpacing := by norm_num [pairSpacing]
  apply Summable.of_nonneg_of_le (f:=fun k:ℕ=>exteriorJ (r+(k+1:ℕ)*pairSpacing))
  · intro k;exact (exteriorJ_pos (actual_older_age_pos hr ω (k+1))).le
  · intro k
    exact exteriorJ_antitone (by positivity) (by linarith [olderPalmExcess_nonneg ω (k+1)])
  · exact actual_older_J_nominal_summable hr

lemma actual_older_release_summable {A r:ℝ} (hA:1≤A) (hr:0<r)
    (a:RenewalSample→ℕ→ℝ→ℝ) (ω:RenewalSample)
    (ha:∀ k,Measurable (a ω k)) (hb:∀ k h, h∈Icc (0:ℝ) 1→1≤a ω k h∧a ω k h≤A) :
    Summable (fun k:ℕ=>steadyExteriorResponse a r ω (k+1)) := by
  have hP:0<pairSpacing := by norm_num [pairSpacing]
  apply Summable.of_nonneg_of_le (f:=fun k:ℕ=>A*exteriorJ (r+(k+1:ℕ)*pairSpacing))
  · intro k
    have ht := actual_older_age_pos hr ω (k+1)
    exact (exteriorJ_pos ht).le.trans (exterior_weighted_bounds hA ht (ha _) (hb _)).1
  · intro k
    have ht := actual_older_age_pos hr ω (k+1)
    have hB := (exterior_weighted_bounds hA ht (ha (k+1)) (hb (k+1))).2
    exact hB.trans (mul_le_mul_of_nonneg_left
      (exteriorJ_antitone (by positivity) (by linarith [olderPalmExcess_nonneg ω (k+1)])) (by linarith))
  · exact (actual_older_J_nominal_summable hr).mul_left A

lemma actual_older_J_deficit_identity {r:ℝ} (hr:0<r) (ω:RenewalSample) :
    (∑' k:ℕ,exteriorJ (r+(k+1:ℕ)*pairSpacing+olderPalmExcess ω (k+1)))=
       (∑' k:ℕ,exteriorJ (r+(k+1:ℕ)*pairSpacing))-actualExteriorJitter r ω := by
  unfold actualExteriorJitter actualExteriorJitterTerm
  rw [(actual_older_J_nominal_summable hr).tsum_sub (actual_older_J_summable hr ω)]
  ring

/-- All three literal inequalities of the actual weighted comparison
using only genuine weights between one and A. -/
theorem actual_steady_comparison_bounds (he:pairEta<1) {r:ℝ} (hr:0<r)
    (a:RenewalSample→ℕ→ℝ→ℝ) (ω:RenewalSample)
    (ha:∀ k,Measurable (a ω k))
    (hb:∀ k h, h∈Icc (0:ℝ) 1→1≤a ω k h∧a ω k h≤pairCap) :
    exteriorJ r≤actualSteadyComparisonJ a r ω ∧
      actualSteadyComparisonJ a r ω≤pairHi r ∧
      pairLo r-actualExteriorJitter r ω≤actualSteadyComparisonJ a r ω := by
  let A := pairCap
  have hA:1≤A := pairCap_ge_one he
  have hP:0<pairSpacing := by norm_num [pairSpacing]
  have h0 := exterior_weighted_bounds hA hr (ha 0) (hb 0)
  have hZero : steadyExteriorResponse a r ω 0=∫ h in 0..1,a ω 0 h*exteriorB h r := by
    simp [steadyExteriorResponse,olderPalmExcess]
  have hR := actual_older_release_summable hA hr a ω ha hb
  have hN := actual_older_J_nominal_summable hr
  have hS := actual_older_J_summable hr ω
  have hPow := older_nominal_power_summable hr
  have hLo (k:ℕ) : exteriorJ (r+(k+1:ℕ)*pairSpacing+olderPalmExcess ω (k+1))≤
      steadyExteriorResponse a r ω (k+1) := by
    exact (exterior_weighted_bounds hA (actual_older_age_pos hr ω _) (ha _) (hb _)).1
  have hHi (k:ℕ) : steadyExteriorResponse a r ω (k+1)≤A*exteriorJ (r+(k+1:ℕ)*pairSpacing) := by
    exact (exterior_weighted_bounds hA (actual_older_age_pos hr ω _) (ha _) (hb _)).2.trans
      (mul_le_mul_of_nonneg_left (exteriorJ_antitone (by positivity)
        (by linarith [olderPalmExcess_nonneg ω (k+1)])) (by linarith))
  have hLoSub := hS.tsum_le_tsum hLo hR
  have hHiSum := hR.tsum_le_tsum hHi (hN.mul_left A)
  rw [tsum_mul_left] at hHiSum
  rw [actual_older_J_deficit_identity hr ω] at hLoSub
  have hNhi := hN.tsum_le_tsum (fun k=>exteriorJ_upper (by positivity)) (hPow.div_const (3*π))
  rw [tsum_div_const] at hNhi
  let c:ℝ := (1-1/pairSpacing)/(3*π)
  have hc:0≤c := by unfold c pairSpacing;positivity
  have hNlo : c*(∑' k:ℕ,pairPower (r+(k+1:ℕ)*pairSpacing))≤
      ∑' k:ℕ,exteriorJ (r+(k+1:ℕ)*pairSpacing) := by
    rw [←tsum_mul_left]
    apply (hPow.mul_left c).tsum_le_tsum _ hN
    intro k
    have ht : pairSpacing≤r+(k+1:ℕ)*pairSpacing := by
      have hk:(1:ℝ)≤(k+1:ℕ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k)
      linarith [mul_le_mul_of_nonneg_right hk hP.le]
    have h := exteriorJ_lower_tail ht
    unfold c
    convert h using 1 <;> ring
  have hTail := literal_renewal_tail_bounds (r:=r) (by linarith)
  have hnlo := (mul_le_mul_of_nonneg_left hTail.1 hc).trans hNlo
  have hnhi := hNhi.trans (div_le_div_of_nonneg_right hTail.2 (by positivity))
  have hPos : 0≤∑' k:ℕ,steadyExteriorResponse a r ω (k+1) := by
    exact tsum_nonneg fun k=>(exteriorJ_pos (actual_older_age_pos hr ω _)).le.trans (hLo k)
  unfold actualSteadyComparisonJ pairHi pairLo
  rw [hZero]
  refine ⟨by linarith [h0.1],?_,?_⟩
  · unfold A at *
    nlinarith [mul_le_mul_of_nonneg_left hnhi (by linarith :0≤pairCap)]
  · unfold c at hnlo
    have hEq : (1-1/pairSpacing)*pairS 13 r/(3*π)=((1-1/pairSpacing)/(3*π))*pairS 13 r := by ring
    rw [hEq]
    linarith [h0.1,hnlo,hLoSub]

theorem actual_steady_proxy_pointwise (he:pairEta<1) {r:ℝ} (hr:0<r)
    (a:RenewalSample→ℕ→ℝ→ℝ) (ω:RenewalSample)
    (ha:∀ k,Measurable (a ω k))
    (hb:∀ k h, h∈Icc (0:ℝ) 1→1≤a ω k h∧a ω k h≤pairCap) :
    pairPsi (actualSteadyComparisonJ a r ω)≤pairProxy r+pairDrift r*actualExteriorJitter r ω := by
  obtain ⟨h1,h2,h3⟩:=actual_steady_comparison_bounds he hr a ω ha hb
  exact actual_proxy_pointwise_jitter he hr h1 h2 h3 (actualExteriorJitter_nonneg hr ω)

end Caloric.Actual
