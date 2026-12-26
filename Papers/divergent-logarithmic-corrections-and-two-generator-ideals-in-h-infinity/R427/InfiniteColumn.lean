import R427.InfiniteRow
namespace R427
open Set Filter Complex Finset Metric Topology MeasureTheory AddCircle
open scoped BigOperators ComplexInnerProductSpace ENNReal
noncomputable section
open Classical
set_option maxHeartbeats 2500000
local instance : Fact (1≤(2:ℝ≥0∞)) := ⟨by norm_num⟩
variable (ψ : MonotoneWeight) (hp : ∀ t,0≤t→0<ψ t)
def infScale : ℝ := (Real.sqrt (infBudget ψ hp))⁻¹
lemma infScale_pos : 0< infScale ψ hp := inv_pos.mpr (Real.sqrt_pos.mpr (infBudget_pos ψ hp))
def infTauScalar (i : ℕ) (z : ℂ) : ℂ := ((infScale ψ hp*infQ ψ hp i:ℝ):ℂ)*infBaseTau ψ hp i z
lemma infTauScalar_diff (i : ℕ) : Differentiable ℂ (infTauScalar ψ hp i) :=
  (differentiable_const _).mul (radialSharpTau_diff _ _ _)
lemma infTauScalar_norm_bound (i : ℕ) {z : ℂ} {R : ℝ} (hR0 : 0≤R) (hR1 : R≤1) (hzR : ‖z‖≤R) :
    ‖infTauScalar ψ hp i z‖≤(infScale ψ hp*infQ ψ hp i)*infDelta ψ hp i*R^(infN ψ hp i-1) := by
  unfold infTauScalar infBaseTau radialSharpTau
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (infScale_pos ψ hp).le (infQ_pos ψ hp i).le),
    norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by have := infDelta_pos ψ hp i; positivity),norm_pow]
  simp only [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (infScale_pos ψ hp).le
  apply mul_le_mul_of_nonneg_left _ (infQ_pos ψ hp i).le
  have hden : 1≤(1+infDelta ψ hp i^2)^((2:ℝ)/2) := by rw [show (2:ℝ)/2=1 by norm_num,Real.rpow_one]; nlinarith
  refine mul_le_mul ((div_le_self (by have := infDelta_pos ψ hp i; positivity) hden).trans ?_)
    (pow_le_pow_left₀ (norm_nonneg _) hzR _) (by positivity) (infDelta_pos ψ hp i).le
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (infDelta_pos ψ hp i)
    (infDelta_le_one ψ hp i) (show (1:ℝ)≤2-radialSharpAlpha (infN ψ hp i) by
      linarith [sharpAlpha_le_one (show 1≤ infN ψ hp i by have := infN_ge_two ψ hp i; omega)])
lemma infTauScalar_le (i : ℕ) {z : ℂ} (hz : z∈unitDisk) :
    ‖infTauScalar ψ hp i z‖≤(infScale ψ hp*infQ ψ hp i)*infDelta ψ hp i := by
  have H : ‖z‖≤1 := by exact le_of_lt (by simpa [unitDisk,dist_zero_right] using hz)
  simpa using infTauScalar_norm_bound ψ hp i (R:=1) (by norm_num) (by norm_num) H
lemma infTau_summable {z : ℂ} (hz : z∈unitDisk) : Summable (fun i=>‖infTauScalar ψ hp i z‖^2) := by
  apply ((infDeltaQ_summable ψ hp).mul_left ((infScale ψ hp)^2)).of_nonneg_of_le (fun _=>sq_nonneg _)
  intro i
  exact (pow_le_pow_left₀ (norm_nonneg _) (infTauScalar_le ψ hp i hz) 2).trans_eq (by ring)
def infTauVector (z : ℂ) : InfOutput :=
  if hz : z∈unitDisk then l2Seq_ofSummable (fun i=>infTauScalar ψ hp i z) (infTau_summable ψ hp hz) else 0
lemma infTauVector_apply {z : ℂ} (hz : z∈unitDisk) (i : ℕ) : infTauVector ψ hp z i=infTauScalar ψ hp i z := by
  rw [infTauVector,dif_pos hz,l2Seq_ofSummable_apply]
def infTauBound : ℝ := infScale ψ hp*Real.sqrt (∑' i,infDelta ψ hp i^2*infQ ψ hp i^2)
lemma infTauBound_nonneg : 0≤ infTauBound ψ hp := mul_nonneg (infScale_pos ψ hp).le (Real.sqrt_nonneg _)
lemma infTauVector_norm {z : ℂ} (hz : z∈unitDisk) : ‖infTauVector ψ hp z‖≤ infTauBound ψ hp := by
  have H : ‖infTauVector ψ hp z‖^2≤(infTauBound ψ hp)^2 := by
    rw [l2Seq_norm_sq,infTauBound,mul_pow,Real.sq_sqrt (tsum_nonneg (fun _=>by positivity)),← tsum_mul_left]
    apply Summable.tsum_le_tsum
    · intro i
      rw [infTauVector_apply ψ hp hz]
      exact (pow_le_pow_left₀ (norm_nonneg _) (infTauScalar_le ψ hp i hz) 2).trans_eq (by ring)
    · exact l2Seq_summable _
    · exact (infDeltaQ_summable ψ hp).mul_left _
  nlinarith [infTauBound_nonneg ψ hp,norm_nonneg (infTauVector ψ hp z)]

def infTauTrunc (K : ℕ) (z : ℂ) : InfOutput := ∑ i∈range K,lp.single 2 i (infTauScalar ψ hp i z)
lemma infTauTrunc_diff (K : ℕ) : Differentiable ℂ (infTauTrunc ψ hp K) := by
  apply Differentiable.sum
  intro i _
  have H := (lp.singleContinuousLinearMap ℂ (fun _ : ℕ=>ℂ) 2 i).differentiable.comp (infTauScalar_diff ψ hp i)
  simpa [Function.comp_def,lp.singleContinuousLinearMap_apply] using H
lemma infTauTrunc_apply (K : ℕ) (z : ℂ) (i : ℕ) :
    infTauTrunc ψ hp K z i=if i < K then infTauScalar ψ hp i z else 0 := by
  unfold infTauTrunc
  rw [lp.coeFn_sum,Finset.sum_apply]
  simp_rw [lp.single_apply,Pi.single_apply]
  by_cases hi : i < K
  · rw [if_pos hi,Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro H; exact (H (mem_range.mpr hi)).elim
  · rw [if_neg hi,Finset.sum_eq_zero]
    intro j hj
    rw [if_neg (by intro he; subst j; exact hi (mem_range.mp hj))]
lemma infN_ge_index_two (i : ℕ) : i+2≤ infN ψ hp i := by
  induction i with
  | zero=>exact infN_ge_two ψ hp 0
  | succ i hi=>exact Nat.succ_le_of_lt (hi.trans_lt (infN_strict ψ hp (Nat.lt_succ_self i)))
lemma infTauTrunc_error (K : ℕ) {R : ℝ} (hR0 : 0≤R) (hR1 : R<1) {z : ℂ} (hzR : ‖z‖≤R) :
    ‖infTauVector ψ hp z-infTauTrunc ψ hp K z‖≤R^K*infTauBound ψ hp := by
  have hz : z∈unitDisk := by simpa [unitDisk,dist_zero_right] using hzR.trans_lt hR1
  have H : ‖infTauVector ψ hp z-infTauTrunc ψ hp K z‖^2≤(R^K*infTauBound ψ hp)^2 := by
    rw [l2Seq_norm_sq,mul_pow,infTauBound,mul_pow,Real.sq_sqrt (tsum_nonneg (fun _=>by positivity)),← mul_assoc,← tsum_mul_left]
    apply Summable.tsum_le_tsum
    · intro i
      rw [lp.coeFn_sub,Pi.sub_apply,infTauVector_apply ψ hp hz,infTauTrunc_apply]
      by_cases hi : i < K
      · simp [if_pos hi]; positivity
      · rw [if_neg hi,sub_zero]
        have H := infTauScalar_norm_bound ψ hp i hR0 hR1.le hzR
        have H' : R^(infN ψ hp i-1)≤R^K := pow_le_pow_of_le_one hR0 hR1.le
          (by have := infN_ge_index_two ψ hp i; omega)
        exact (pow_le_pow_left₀ (norm_nonneg _) (H.trans (mul_le_mul_of_nonneg_left H'
          (mul_nonneg (mul_nonneg (infScale_pos ψ hp).le (infQ_pos ψ hp i).le) (infDelta_pos ψ hp i).le))) 2).trans_eq (by ring)
    · exact l2Seq_summable _
    · exact (infDeltaQ_summable ψ hp).mul_left _
  nlinarith [mul_nonneg (pow_nonneg hR0 K) (infTauBound_nonneg ψ hp)]
lemma infTauVector_diff : DifferentiableOn ℂ (infTauVector ψ hp) unitDisk := by
  refine disk_uniform_limit _ _ (fun K=>(infTauTrunc_diff ψ hp K).differentiableOn) ?_
  intro R hR hR1 ε hε
  have H := (tendsto_pow_atTop_nhds_zero_of_lt_one hR.le hR1).mul_const (infTauBound ψ hp)
  rw [zero_mul] at H
  filter_upwards [H.eventually (Iio_mem_nhds hε)] with K hK z hz
  exact (infTauTrunc_error ψ hp K hR.le hR1 hz).trans_lt hK

lemma infNormalized_budget {z : ℂ} (hz : z∈unitDisk) (S : Finset ℕ) :
    ∑ i∈S,‖infTauVector ψ hp z i‖^2/(infWeight ψ hp i z)^2≤1 := by
  have H : ∀ i,‖infTauVector ψ hp z i‖^2/(infWeight ψ hp i z)^2=(infScale ψ hp)^2*infRatio ψ hp i z := by
    intro i
    rw [infTauVector_apply ψ hp hz,infTauScalar,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (infScale_pos ψ hp).le (infQ_pos ψ hp i).le)]
    unfold infRatio
    ring
  simp_rw [H]
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (infRatio_finite_budget ψ hp hz S) (sq_nonneg _)).trans_eq ?_
  rw [infScale,inv_pow,Real.sq_sqrt (infBudget_pos ψ hp).le,inv_mul_cancel₀ (ne_of_gt (infBudget_pos ψ hp))]
end
end R427
