import R17.GridPartition
import R17.ProductIBP

namespace R17
open Finset Real
open scoped BigOperators ENNReal NNReal Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {d:ℕ}

lemma hat_lipschitz : LipschitzWith 1 hat := by
  have H:LipschitzWith 1 (fun t:ℝ=>1-|t|):=by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,show 1-|x|-(1-|y|)=-(|x|-|y|) by ring,abs_neg,
      NNReal.coe_one,one_mul,Real.dist_eq]
    simpa [Real.norm_eq_abs] using abs_norm_sub_norm_le x y
  exact H.const_max 0

lemma coordinate_scaled_hat_lipschitz {s:ℝ} (hs:0<s) (p:Fin d→ℤ) (i:Fin d) :
    LipschitzWith ⟨s⁻¹,inv_nonneg.mpr hs.le⟩ (fun x:X d=>hat (x i/s-p i)) := by
  have H : LipschitzWith ⟨s⁻¹,inv_nonneg.mpr hs.le⟩ (fun x:X d=>x i/s-(p i:ℝ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,show x i/s-↑(p i)-(y i/s-↑(p i))=(x i-y i)/s by ring,
      abs_div,abs_of_pos hs,div_eq_inv_mul,dist_eq_norm]
    have H:=PiLp.norm_apply_le (x-y) i
    change |x i-y i|≤‖x-y‖ at H
    exact mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hs.le)
  simpa only [one_mul] using hat_lipschitz.comp H

/-- Actual d-dimensional hat Lipschitz constant d/s, obtained by
multiplying the normalized coordinate hats (each between zero and one). -/
theorem tensorHat_lipschitz {s:ℝ} (hs:0<s) (p:Fin d→ℤ) :
    LipschitzWith (d • (⟨s⁻¹,inv_nonneg.mpr hs.le⟩:ℝ≥0)) (tensorHat s p) := by
  let L:ℝ≥0:=⟨s⁻¹,inv_nonneg.mpr hs.le⟩
  let φ:Fin d→X d→ℝ:=fun i x=>hat (x i/s-p i)
  have hφ (i:Fin d): LipschitzWith L (φ i):=coordinate_scaled_hat_lipschitz hs p i
  have hbound (A:Finset (Fin d)) (x:X d):0≤∏ i∈A,φ i x ∧ ∏i∈A,φ i x≤1:=by
    exact ⟨prod_nonneg (fun i _=>hat_nonneg _),prod_le_one (fun i _=>hat_nonneg _)
      (fun i _=>hat_le_one _)⟩
  have hProd : ∀ A:Finset (Fin d),LipschitzWith (A.card • L) (fun x=>∏i∈A,φ i x) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      simp only [card_empty,zero_nsmul,prod_empty]
      apply LipschitzWith.of_dist_le_mul
      intro x y
      simp
    | insert i A hi ih =>
      have H:=bounded_lipschitz_mul (F:=1) (G:=1) (hφ i) ih
        (fun x=>by
          change ‖hat (x i/s-p i)‖≤1
          rw [Real.norm_of_nonneg (hat_nonneg _)]
          exact hat_le_one _)
        (fun x=>by rw [Real.norm_of_nonneg (hbound A x).1];exact (hbound A x).2)
      simp only [one_mul] at H
      rw [card_insert_of_notMem hi,add_nsmul,one_nsmul]
      simpa [prod_insert hi] using H
  have H:=hProd univ
  simpa only [tensorHat,φ,card_univ,Fintype.card_fin] using H

/-- A finite subfamily of actual hats has total weight at most one.
Complete partition for arbitrary positions comes from adding the two
true neighboring coordinates to the finite rectangular grid. -/
theorem finite_tensorHats_subpartition (s:ℝ) (P:Finset (Fin d→ℤ)) (x:X d):
    ∑ p∈P,tensorHat s p x≤1 := by
  let F:Fin d→Finset ℤ:=fun i=>P.image (fun p=>p i)∪{⌊x i/s⌋,⌊x i/s⌋+1}
  have hsub:P⊆Fintype.piFinset F:=by
    intro p hp
    rw [Fintype.mem_piFinset]
    intro i
    exact mem_union_left _ (mem_image_of_mem _ hp)
  have h0:∀i,⌊x i/s⌋∈F i:=fun i=>mem_union_right _ (mem_insert_self _ _)
  have h1:∀i,⌊x i/s⌋+1∈F i:=fun i=>mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _=>tensorHat_nonneg s p x)).trans_eq
    (tensorHat_partition_finite s F x h0 h1)

/-- At most 2^d actual product hats are active at any point. This is
not a bound on topological boundary cells, but on nonzero hats, which
is the correct count for their actual ae gradients. -/
theorem finite_active_hats_card (s:ℝ) (P:Finset (Fin d→ℤ)) (x:X d):
    (P.filter fun p=>tensorHat s p x≠0).card≤2^d := by
  let F:Fin d→Finset ℤ:=fun i=>{⌊x i/s⌋,⌊x i/s⌋+1}
  have hsub:(P.filter fun p=>tensorHat s p x≠0)⊆Fintype.piFinset F:=by
    intro p hp
    have hh := (mem_filter.mp hp).2
    rw [Fintype.mem_piFinset]
    intro i
    have hn:hat (x i/s-p i)≠0:=(prod_ne_zero_iff.mp hh) i (mem_univ _)
    by_contra hp'
    have h₀:p i≠⌊x i/s⌋:=by
      intro h;apply hp';dsimp [F];rw [h];exact mem_insert_self _ _
    have h₁:p i≠⌊x i/s⌋+1:=by
      intro h;apply hp';dsimp [F];rw [h];exact mem_insert_of_mem (mem_singleton_self _)
    exact hn (hat_grid_zero_other _ _ h₀ h₁)
  refine (card_le_card hsub).trans_eq ?_
  rw [Fintype.card_piFinset]
  have hF (i:Fin d):(F i).card=2:=by
    dsimp [F]
    rw [card_insert_of_notMem,card_singleton]
    simp
  simp_rw [hF]
  simp

end
end R17
