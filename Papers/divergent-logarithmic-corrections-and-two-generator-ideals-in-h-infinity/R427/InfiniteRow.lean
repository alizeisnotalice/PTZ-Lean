import R427.InfiniteHilbert
namespace R427
open Set Filter Complex Finset Metric Topology MeasureTheory AddCircle
open scoped BigOperators ComplexInnerProductSpace ENNReal
noncomputable section
open Classical
set_option maxHeartbeats 2000000
abbrev InfDomain := L2Seq TwoHilbert
abbrev InfOutput := L2Seq ℂ
local instance : Fact (1≤(2:ℝ≥0∞)) := ⟨by norm_num⟩
variable (ψ : MonotoneWeight) (hp : ∀ t,0≤t→0<ψ t)
def infRow (i : ℕ) (z : ℂ) : TwoHilbert→L[ℂ] ℂ := twoMonomialRow (infDelta ψ hp i) (infN ψ hp i) z
lemma infRow_norm (i : ℕ) {z : ℂ} (hz : z∈unitDisk) : ‖infRow ψ hp i z‖≤1 := by
  rw [infRow,twoMonomialRow_norm]
  exact radialSharp_row_le_one _ hz
lemma infRow_sq (i : ℕ) (z : ℂ) : ‖infRow ψ hp i z‖^2=infMass ψ hp i z := by
  rw [infRow,twoMonomialRow_norm,radialSharpRow_sq]
  rfl
def infF (z : ℂ) : InfDomain→L[ℂ] InfOutput :=
  if hz : z∈unitDisk then l2Diag (fun i=>infRow ψ hp i z) 1 (by norm_num) (fun i=>infRow_norm ψ hp i hz) else 0
lemma infF_norm {z : ℂ} (hz : z∈unitDisk) : ‖infF ψ hp z‖≤1 := by
  rw [infF,dif_pos hz]
  exact l2Diag_norm _ _ _ _
lemma infF_apply {z : ℂ} (hz : z∈unitDisk) (u : InfDomain) (i : ℕ) :
    infF ψ hp z u i=infRow ψ hp i z (u i) := by rw [infF,dif_pos hz,l2Diag_apply]
def infRowPiece (i : ℕ) (z : ℂ) : InfDomain→L[ℂ] InfOutput :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ℕ=>ℂ) 2 i).comp
    ((infRow ψ hp i z-infRow ψ hp i 0).comp (l2Projection i))
def infFTrunc (K : ℕ) (z : ℂ) : InfDomain→L[ℂ] InfOutput := infF ψ hp 0+∑ i∈range K,infRowPiece ψ hp i z

lemma infRowPiece_diff (i : ℕ) : Differentiable ℂ (infRowPiece ψ hp i) := by
  have H : Differentiable ℂ (fun z=>infRow ψ hp i z-infRow ψ hp i 0) :=
    (twoMonomialRow_diff _ _).sub (differentiable_const _)
  unfold infRowPiece
  exact (differentiable_const _).clm_comp (H.clm_comp (differentiable_const _))
lemma infFTrunc_diff (K : ℕ) : Differentiable ℂ (infFTrunc ψ hp K) :=
  (differentiable_const _).add (Differentiable.sum (fun i _=>infRowPiece_diff ψ hp i))
lemma infRowPiece_apply (i j : ℕ) (z : ℂ) (u : InfDomain) :
    infRowPiece ψ hp i z u j=if j=i then (infRow ψ hp i z-infRow ψ hp i 0) (u i) else 0 := by
  simp [infRowPiece,lp.singleContinuousLinearMap_apply,lp.single_apply,Pi.single_apply]; split <;> simp_all
lemma infFTrunc_apply (K : ℕ) (z : ℂ) (u : InfDomain) (j : ℕ) :
    infFTrunc ψ hp K z u j=if j < K then infRow ψ hp j z (u j) else infRow ψ hp j 0 (u j) := by
  unfold infFTrunc
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.sum_apply,lp.coeFn_add,Pi.add_apply,infF_apply ψ hp (by simp [unitDisk]),lp.coeFn_sum,Finset.sum_apply]
  simp_rw [infRowPiece_apply]
  by_cases hj : j < K
  · rw [if_pos hj,Finset.sum_eq_single j]
    · simp
    · intro b hb hne; simp [Ne.symm hne]
    · intro hn; exact (hn (mem_range.mpr hj)).elim
  · rw [if_neg hj,Finset.sum_eq_zero,add_zero]
    intro i hi
    rw [if_neg (by intro he; subst i; exact hj (mem_range.mp hi))]
lemma infN_ge_index (i : ℕ) : i≤ infN ψ hp i := by
  induction i with
  | zero=>exact Nat.zero_le _
  | succ i hi=>exact Nat.succ_le_of_lt (hi.trans_lt (infN_strict ψ hp (Nat.lt_succ_self i)))
lemma infRow_shift_norm_le (i : ℕ) {z : ℂ} {R : ℝ} (hR0 : 0≤R) (hR1 : R≤1) (hzR : ‖z‖≤R)
    {K : ℕ} (hKi : K ≤ i) (v : TwoHilbert) :
    ‖(infRow ψ hp i z-infRow ψ hp i 0) v‖ ≤ R^K*‖v‖ := by
  have hN : infN ψ hp i ≠ 0 := by have := infN_ge_two ψ hp i; omega
  have H : (infRow ψ hp i z-infRow ψ hp i 0) v = radialSharpF2 (infDelta ψ hp i) (infN ψ hp i) z*v.2 := by
    simp [infRow,radialSharpF1,radialSharpF2,zero_pow hN]
  rw [H,norm_mul,radialSharpF2,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hnorm : ‖v.2‖≤‖v‖ := by
    have H := WithLp.prod_norm_sq_eq_of_L2 v
    nlinarith [sq_nonneg ‖v.1‖,norm_nonneg v,norm_nonneg v.2]
  have hden : 1≤Real.sqrt (1+infDelta ψ hp i^2) := (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith)
  refine mul_le_mul ((div_le_self (by positivity) hden).trans ?_) hnorm (norm_nonneg _) (by positivity)
  refine (pow_le_pow_left₀ (norm_nonneg _) hzR _).trans ?_
  exact pow_le_pow_of_le_one hR0 hR1 (hKi.trans (infN_ge_index ψ hp i))
lemma infFTrunc_error (K : ℕ) {z : ℂ} {R : ℝ} (hR0 : 0≤R) (hR1 : R<1) (hzR : ‖z‖≤R) :
    ‖infF ψ hp z-infFTrunc ψ hp K z‖≤R^K := by
  have hz : z∈unitDisk := by simpa [unitDisk,dist_zero_right] using hzR.trans_lt hR1
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  have H : ‖(infF ψ hp z-infFTrunc ψ hp K z) u‖^2≤(R^K*‖u‖)^2 := by
    rw [l2Seq_norm_sq,mul_pow,l2Seq_norm_sq,← tsum_mul_left]
    apply Summable.tsum_le_tsum
    · intro i
      rw [ContinuousLinearMap.sub_apply,lp.coeFn_sub,Pi.sub_apply,infF_apply ψ hp hz,infFTrunc_apply]
      by_cases hi : i < K
      · simp [hi]
        positivity
      · rw [if_neg hi,← ContinuousLinearMap.sub_apply]
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (infRow_shift_norm_le ψ hp i hR0 hR1.le hzR (le_of_not_gt hi) (u i)) 2
    · exact l2Seq_summable _
    · exact (l2Seq_summable u).mul_left _
  nlinarith [mul_nonneg (pow_nonneg hR0 K) (norm_nonneg u)]

lemma infF_diff : DifferentiableOn ℂ (infF ψ hp) unitDisk := by
  refine disk_uniform_limit _ _ (fun K=>(infFTrunc_diff ψ hp K).differentiableOn) ?_
  intro R hR hR1 ε hε
  have H := (tendsto_pow_atTop_nhds_zero_of_lt_one hR.le hR1).eventually (Iio_mem_nhds hε)
  filter_upwards [H] with K hK z hz
  exact (infFTrunc_error ψ hp K hR.le hR1 hz).trans_lt hK
end
end R427
