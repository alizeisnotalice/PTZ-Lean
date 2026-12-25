import R17.DirectionalPacketCost
import R17.TotalErrorCharge
import R17.GridNeighborhood

namespace R17
open MeasureTheory Real Finset
open scoped ENNReal NNReal Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ} [Nonempty (Fin d)]

def directionalLocalCharge {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (w:X d) {s₀:ℝ} (hs:0 < s₀) (M k:ℕ) (S:Finset (LatticeIndex d M)):ℝ:=
  ∑q∈S,∑l∈range (k+1),(3/4:ℝ)^(k-l)*∑z:LatticeIndex d M,
    composedCoeff (actualGridWeight s₀ M) k l q z*directionalFineErrorNorm hg hgc w hs M l z

lemma directionalLocalCharge_nonneg {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (w:X d) {s₀:ℝ} (hs:0 < s₀) (M k:ℕ) (S:Finset (LatticeIndex d M)):
    0 ≤ directionalLocalCharge hg hgc w hs M k S:=
  sum_nonneg fun _ _=>sum_nonneg fun _ _=>mul_nonneg (by positivity)
    (sum_nonneg fun _ _=>mul_nonneg
      (composedCoeff_nonneg _ (fun _ _ _=>interpolationCoeff_nonneg _ _ _) _ _ _ _)
      (directionalFineErrorNorm_nonneg hg hgc w hs M _ _))

lemma directionalLocalCharge_total {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    (w:X d) {s₀:ℝ} (hs:0 < s₀) (M:ℕ) (hM:0 < M) (N L:ℕ):
    (∑k∈range (N+1),∑p:LatticeIndex d M,directionalLocalCharge hg hgc w hs M k (gridNeighborhood L p)) ≤ 4*((2*(L:ℝ)+1)^d)*‖w‖*(∫y,‖gradient g y‖ ∂volume):=by
  let W:=fun (_:ℕ) (p q:LatticeIndex d M)=>if q∈gridNeighborhood L p then (1:ℝ) else 0
  have hW:∀k p q,0 ≤ W k p q:=by intro k p q;unfold W;split_ifs <;>norm_num
  have hcol:∀k q,∑p,W k p q ≤ (2*(L:ℝ)+1)^d:=by
    intro k q
    have he:∀p:LatticeIndex d M,W k p q=if p∈gridNeighborhood L q then 1 else 0:=by
      intro p
      unfold W
      by_cases h:q∈gridNeighborhood L p
      · simp [h,(gridNeighborhood_symm L p q).mp h]
      · have hn:p∉gridNeighborhood L q:=fun H=>h ((gridNeighborhood_symm L p q).mpr H)
        simp [h,hn]
    simp_rw [he,←sum_filter]
    rw [sum_const, nsmul_eq_mul,mul_one]
    have HH:univ.filter (fun p:LatticeIndex d M=>p∈gridNeighborhood L q)=gridNeighborhood L q:=by ext p;simp
    rw [HH]
    exact_mod_cast gridNeighborhood_card L q
  let E:=directionalFineErrorNorm hg hgc w hs M
  have H:=finiteErrorCharge_total (r:=(3/4:ℝ)) (by norm_num) (by norm_num)
    (C:=(2*(L:ℝ)+1)^d) (by positivity) W (actualGridWeight s₀ M) E hW hcol
    (fun _ _ _=>interpolationCoeff_nonneg _ _ _) (actualGridWeight_columns hs hM)
    (fun k q=>directionalFineErrorNorm_nonneg hg hgc w hs M k q) N
  have he:∀k p,finiteErrorCharge (3/4) W (actualGridWeight s₀ M) E k p=
      directionalLocalCharge hg hgc w hs M k (gridNeighborhood L p):=by
    intro k p
    unfold finiteErrorCharge directionalLocalCharge W E
    simp_rw [ite_mul,one_mul,zero_mul,←sum_filter]
    have HH:univ.filter (fun q:LatticeIndex d M=>q∈gridNeighborhood L p)=gridNeighborhood L p:=by ext q;simp
    rw [HH]
  simp_rw [he] at H
  refine H.trans ?_
  have hN:=directionalFineErrorNorm_total hg hgc w hs M hM N
  have H1:=mul_le_mul_of_nonneg_left hN (show 0 ≤ (2*(L:ℝ)+1)^d*(1-(3/4:ℝ))⁻¹ by positivity)
  refine H1.trans_eq ?_
  norm_num
  ring

/-- Total D_p for the actual finite family of coordinate and cone
directions. The finite family, the scalar cancellation packets, all
composed refinement weights and the receiver neighborhood are literal. -/
theorem actualLocalCharge_total {g:X d→ℝ} (hg:ContDiff ℝ 1 g) (hgc:HasCompactSupport g)
    {s₀:ℝ} (hs:0 < s₀) (M:ℕ) (hM:0 < M) (N L:ℕ)
    {J:Type*} [Fintype J] (v:J→X d):
    (∑k∈range (N+1),∑p:LatticeIndex d M,∑j:J,directionalLocalCharge hg hgc (v j) hs M k (gridNeighborhood L p)) ≤ 4*((2*(L:ℝ)+1)^d)*(∑j,‖v j‖)*(∫y,‖gradient g y‖ ∂volume):=by
  rw [sum_comm]
  -- Move the direction index past both finite level and receiver sums.
  have he:(∑p:LatticeIndex d M,∑k∈range (N+1),∑j:J,directionalLocalCharge hg hgc (v j) hs M k (gridNeighborhood L p))=
      ∑j:J,∑k∈range (N+1),∑p:LatticeIndex d M,directionalLocalCharge hg hgc (v j) hs M k (gridNeighborhood L p):=by
    calc
      _=∑p:LatticeIndex d M,∑j:J,∑k∈range (N+1),directionalLocalCharge hg hgc (v j) hs M k (gridNeighborhood L p):=by
        apply sum_congr rfl
        intro p _
        rw [sum_comm]
      _=_:=by
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        rw [sum_comm]
  rw [he]
  refine (sum_le_sum fun j _=>directionalLocalCharge_total hg hgc (v j) hs M hM N L).trans_eq ?_
  rw [←sum_mul,←mul_sum]

end
end R17
