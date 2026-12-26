import R427.InfiniteSchedule
namespace R427
open Set Filter Complex Finset Metric Topology MeasureTheory AddCircle
open scoped BigOperators ComplexInnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 2000000
variable (ψ : MonotoneWeight) (hp : ∀ t, 0≤t → 0<ψ t)
def infMass (i : ℕ) (z : ℂ) : ℝ := peakMass (infDelta ψ hp i) ‖z‖ (infN ψ hp i)
def infWeight (i : ℕ) (z : ℂ) : ℝ := infMass ψ hp i z * ψ (Real.log (1/infMass ψ hp i z))
def infBaseTau (i : ℕ) (z : ℂ) : ℂ := radialSharpTau (infDelta ψ hp i) 2 (infN ψ hp i) z
def infRatio (i : ℕ) (z : ℂ) : ℝ := (infQ ψ hp i * ‖infBaseTau ψ hp i z‖ / infWeight ψ hp i z)^2

lemma infMass_pos (i : ℕ) (z : ℂ) : 0 < infMass ψ hp i z := by
  unfold infMass peakMass
  have H := infDelta_pos ψ hp i
  positivity
lemma infMass_le_one (i : ℕ) {z : ℂ} (hz : z∈unitDisk) : infMass ψ hp i z≤1 := by
  unfold infMass peakMass
  apply (div_le_one (by positivity)).mpr
  calc _ ≤ infDelta ψ hp i^2+1 := add_le_add_left (pow_le_one₀ (norm_nonneg _) (le_of_lt (show ‖z‖ < 1 by simpa [unitDisk,dist_zero_right] using hz))) _
       _ = _ := add_comm _ _
lemma infMass_log_nonneg (i : ℕ) {z : ℂ} (hz : z∈unitDisk) : 0≤Real.log (1/infMass ψ hp i z) :=
  Real.log_nonneg ((one_le_div (infMass_pos ψ hp i z)).mpr (infMass_le_one ψ hp i hz))
lemma infMass_log_upper (i : ℕ) (z : ℂ) : Real.log (1/infMass ψ hp i z)≤2*infL ψ hp i+1 := by
  let δ := infDelta ψ hp i
  have hδ : 0<δ := infDelta_pos ψ hp i
  have hδ1 : δ≤1 := infDelta_le_one ψ hp i
  have hM : 0< infMass ψ hp i z := infMass_pos ψ hp i z
  have hR : 1/infMass ψ hp i z≤(1+δ^2)/δ^2 := by
    apply (div_le_div_iff₀ hM (sq_pos_of_pos hδ)).mpr
    unfold infMass peakMass
    rw [one_mul]
    change δ^2≤(1+δ^2)*((δ^2+‖z‖^(2*infN ψ hp i))/(1+δ^2))
    have hden : 0<1+δ^2 := by positivity
    field_simp [ne_of_gt hden]
  apply (Real.log_le_log (by positivity) hR).trans
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow]
  change Real.log (1+δ^2)-2*Real.log (Real.exp (-infL ψ hp i))≤_
  rw [Real.log_exp]
  have H := Real.log_le_sub_one_of_pos (show 0<1+δ^2 by positivity)
  nlinarith
lemma infWeight_pos (i : ℕ) {z : ℂ} (hz : z∈unitDisk) : 0< infWeight ψ hp i z :=
  mul_pos (infMass_pos ψ hp i z) (hp _ (infMass_log_nonneg ψ hp i hz))
lemma infWeight_le (i : ℕ) {z : ℂ} (hz : z∈unitDisk) : infWeight ψ hp i z≤ψ 0 := by
  unfold infWeight
  exact (mul_le_of_le_one_left (hp _ (infMass_log_nonneg ψ hp i hz)).le (infMass_le_one ψ hp i hz)).trans
    (ψ.bounded _ (infMass_log_nonneg ψ hp i hz))
lemma infRatio_le_base (i : ℕ) {z : ℂ} (hz : z∈unitDisk) :
    infRatio ψ hp i z≤(‖infBaseTau ψ hp i z‖/infMass ψ hp i z)^2 := by
  have hq := ψ.antitone (infMass_log_nonneg ψ hp i hz) (infMass_log_upper ψ hp i z)
  change infQ ψ hp i≤ψ (Real.log (1/infMass ψ hp i z)) at hq
  unfold infRatio infWeight
  apply pow_le_pow_left₀ (by have := infQ_pos ψ hp i; have := infWeight_pos ψ hp i hz; have := infMass_pos ψ hp i z; have := hp _ (infMass_log_nonneg ψ hp i hz); positivity) _ 2
  have hM := infMass_pos ψ hp i z
  have hw := hp _ (infMass_log_nonneg ψ hp i hz)
  apply (div_le_div_iff₀ (mul_pos hM hw) hM).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hq (mul_nonneg (norm_nonneg (infBaseTau ψ hp i z)) hM.le)]
lemma infRatio_le_one (i : ℕ) {z : ℂ} (hz : z∈unitDisk) : infRatio ψ hp i z≤1 := by
  refine (infRatio_le_base ψ hp i hz).trans ?_
  simpa [infBaseTau,infMass,show (2:ℝ)/2=1 by norm_num] using
    (peak_ratio_le_one (infDelta_pos ψ hp i) (p:=2) (by norm_num) (infN_ge_two ψ hp i) z)
lemma infMass_early (i : ℕ) {z : ℂ} {x : ℝ} (hx : 0≤x) (hr : ‖z‖=Real.exp (-x))
    (he : (infN ψ hp i:ℝ)*x≤1/4) : Real.exp (-(1/2:ℝ))/2≤ infMass ψ hp i z := by
  have H : Real.exp (-(1/2:ℝ))≤‖z‖^(2*infN ψ hp i) := by
    rw [hr,← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast; linarith
  unfold infMass peakMass
  apply (le_div_iff₀ (by positivity : (0:ℝ)<1+(infDelta ψ hp i)^2)).mpr
  nlinarith [mul_nonneg (show 0≤Real.exp (-(1/2:ℝ))/2 by positivity)
    (show 0≤1-(infDelta ψ hp i)^2 by nlinarith [infDelta_le_one ψ hp i,infDelta_pos ψ hp i])]
lemma infMass_early_log (i : ℕ) {z : ℂ} {x : ℝ} (hx : 0≤x) (hr : ‖z‖=Real.exp (-x))
    (he : (infN ψ hp i:ℝ)*x≤1/4) : Real.log (1/infMass ψ hp i z)≤2 := by
  have H : 1/infMass ψ hp i z ≤ 2*Real.exp (1/2:ℝ) := by
    apply (div_le_iff₀ (infMass_pos ψ hp i z)).mpr
    have H := mul_le_mul_of_nonneg_left (infMass_early ψ hp i hx hr he) (show 0≤2*Real.exp (1/2:ℝ) by positivity)
    rw [Real.exp_neg] at H
    have heq : 2*Real.exp (1/2:ℝ)*((Real.exp (1/2:ℝ))⁻¹/2)=1 := by
      field_simp [ne_of_gt (Real.exp_pos (1/2:ℝ))] <;> ring
    rwa [heq] at H
  refine (Real.log_le_log (by have := infMass_pos ψ hp i z; positivity) H).trans ?_
  rw [Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)),Real.log_exp]
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

def infEarlyConst : ℝ := (2*Real.exp (1/2)/ψ 2)^2
lemma infRatio_early (i : ℕ) {z : ℂ} (hz : z∈unitDisk) {x : ℝ} (hx : 0≤x) (hr : ‖z‖=Real.exp (-x))
    (he : (infN ψ hp i:ℝ)*x≤1/4) : infRatio ψ hp i z≤ infEarlyConst ψ*(infDelta ψ hp i^2*infQ ψ hp i^2) := by
  have hψ := ψ.antitone (infMass_log_nonneg ψ hp i hz) (infMass_early_log ψ hp i hx hr he)
  have h2 := hp 2 (by norm_num)
  have H := low_peak_bound (infDelta_pos ψ hp i) (infDelta_le_one ψ hp i) (p:=2)
    (by norm_num) (infN_ge_two ψ hp i) hr hx he
  simp only [show (2:ℝ)/2=1 by norm_num,Real.rpow_one,show 2*((2:ℝ)-1)=2 by norm_num,Real.rpow_two] at H
  change (‖infBaseTau ψ hp i z‖/infMass ψ hp i z)^2≤_ at H
  have hratio : infRatio ψ hp i z≤(infQ ψ hp i/ψ 2)^2*(‖infBaseTau ψ hp i z‖/infMass ψ hp i z)^2 := by
    unfold infRatio infWeight
    rw [← mul_pow]
    apply pow_le_pow_left₀ (by have := infQ_pos ψ hp i; have := infWeight_pos ψ hp i hz; have := infMass_pos ψ hp i z; have := hp _ (infMass_log_nonneg ψ hp i hz); positivity) _ 2
    rw [div_mul_div_comm]
    apply div_le_div_of_nonneg_left (by have := infQ_pos ψ hp i; positivity) (by have := infMass_pos ψ hp i z; positivity)
    exact mul_le_mul_of_nonneg_right hψ (infMass_pos ψ hp i z).le |>.trans_eq (mul_comm _ _)
  exact hratio.trans (by
    refine (mul_le_mul_of_nonneg_left H (sq_nonneg _)).trans_eq ?_
    unfold infEarlyConst
    ring)
def infBudget : ℝ := infEarlyConst ψ*(∑' i,infDelta ψ hp i^2*infQ ψ hp i^2)+2
lemma infBudget_pos : 0< infBudget ψ hp := by
  unfold infBudget infEarlyConst
  have H : 0≤∑' i,infDelta ψ hp i^2*infQ ψ hp i^2 := tsum_nonneg (fun _=>by positivity)
  positivity
lemma infRatio_finite_budget {z : ℂ} (hz : z∈unitDisk) (S : Finset ℕ) :
    ∑ i∈S,infRatio ψ hp i z≤ infBudget ψ hp := by
  by_cases hz0 : z=0
  · have H : ∑ i∈S,infRatio ψ hp i z=0 := by
      apply sum_eq_zero
      intro i _
      simp [infRatio,infBaseTau,radialSharpTau,hz0,zero_pow (show infN ψ hp i-1≠0 by have := infN_ge_two ψ hp i; omega)]
    rw [H]
    exact (infBudget_pos ψ hp).le
  let x := -Real.log ‖z‖
  have hnorm := norm_pos_iff.mpr hz0
  have hx : 0≤x := neg_nonneg.mpr (Real.log_nonpos hnorm.le (le_of_lt (show ‖z‖ < 1 by simpa [unitDisk,dist_zero_right] using hz)))
  have hr : ‖z‖=Real.exp (-x) := by unfold x; rw [neg_neg,Real.exp_log hnorm]
  refine (separated_peak_budget (infL ψ hp) (infL_pos ψ hp) hx
    (fun i=>infRatio ψ hp i z) (fun i=>infEarlyConst ψ*(infDelta ψ hp i^2*infQ ψ hp i^2))
    (fun _=>sq_nonneg _) (fun _=>by unfold infEarlyConst; positivity)
    (fun i=>infRatio_le_one ψ hp i hz)
    (fun i he=>infRatio_early ψ hp i hz hx hr he) (fun i hl=>?_ ) S).trans ?_
  · refine (infRatio_le_base ψ hp i hz).trans ?_
    simpa [infBaseTau,infMass,infDelta,show (2:ℝ)/2=1 by norm_num] using
      (late_peak_bound (infL_pos ψ hp i) (p:=2) (by norm_num) (infN_ge_two ψ hp i) hr hl)
  · unfold infBudget
    rw [← mul_sum]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      ((infDeltaQ_summable ψ hp).sum_le_tsum S (fun _ _=>by positivity))
      (sq_nonneg _)) _
end
end R427
