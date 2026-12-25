import R407.GPPWSchattenProduct
namespace R407
open Filter Set Matrix
open scoped ENNReal InnerProductSpace Topology Matrix.L2OpNorm ContinuousFunctionalCalculus CStarAlgebra ComplexOrder
noncomputable section
open Classical
set_option maxHeartbeats 2200000
variable {I J:Type*} [Fintype I]

def gppwCutSign (s:I→Bool):I→ℂ:=fun i=>if s i then 1 else -1

def gppwCutMatrix (s:I→Bool):Matrix I I ℂ:=diagonal (gppwCutSign s)

lemma gppwCutSign_sq (s:I→Bool) (i:I):star (gppwCutSign s i)*gppwCutSign s i=1:=by
  cases h:s i <;> simp [gppwCutSign,h]

lemma gppwCutMatrix_star (s:I→Bool):star (gppwCutMatrix s)=gppwCutMatrix s:=by
  rw [Matrix.star_eq_conjTranspose]
  ext i j
  by_cases h:i=j
  · subst j;cases hs:s i <;> simp [gppwCutMatrix,gppwCutSign,hs]
  · simp [gppwCutMatrix,Matrix.diagonal_apply,h,Ne.symm h]

lemma gppwCutMatrix_unitary (s:I→Bool):star (gppwCutMatrix s)*gppwCutMatrix s=1:=by
  rw [gppwCutMatrix_star,gppwCutMatrix,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h:i=j
  · subst j
    cases hs:s i <;> simp [gppwCutSign,hs]
  · simp [Matrix.diagonal_apply,h,Matrix.one_apply_ne h]

lemma gppwCutMatrix_unitary' (s:I→Bool):gppwCutMatrix s*star (gppwCutMatrix s)=1:=by
  rw [gppwCutMatrix_star]
  simpa only [gppwCutMatrix_star] using gppwCutMatrix_unitary s

def gppwCutPinch (s:I→Bool) (A:Matrix I I ℂ):Matrix I I ℂ:=fun i j=>if s i=s j then A i j else 0

lemma gppwCutPinch_avg (s:I→Bool) (A:Matrix I I ℂ):
    gppwCutPinch s A=(1/2:ℂ)•(A+gppwCutMatrix s*A*star (gppwCutMatrix s)):=by
  rw [gppwCutMatrix_star]
  ext i j
  simp only [gppwCutPinch,Matrix.smul_apply,Matrix.add_apply,gppwCutMatrix,Matrix.diagonal_mul,Matrix.mul_diagonal]
  cases hi:s i <;> cases hj:s j <;> simp [gppwCutSign,hi,hj] <;> ring

theorem gppwCutPinch_contract (s:I→Bool) (A:Matrix I I ℂ) {p:ℝ} (hp:1≤p):
    finiteSchatten p (gppwCutPinch s A)≤finiteSchatten p A:=by
  have hp':0<p:=zero_lt_one.trans_le hp
  rw [gppwCutPinch_avg,finiteSchatten_smul _ _ hp']
  have htri:=finiteSchatten_triangle A (gppwCutMatrix s*A*star (gppwCutMatrix s)) hp
  rw [finiteSchatten_unitary_right _ _ (by rw [star_star];exact gppwCutMatrix_unitary s) hp',
    finiteSchatten_unitary_left _ _ (gppwCutMatrix_unitary s) hp'] at htri
  rw [show ‖(1/2:ℂ)‖=1/2 by norm_num [Complex.norm_div]]
  linarith

def gppwPartialPinch (g:I→J) (S:Finset J) (A:Matrix I I ℂ):Matrix I I ℂ:=
  fun i j=>if ∀ k∈S,(g i=k ↔ g j=k) then A i j else 0

lemma gppwPartialPinch_insert (g:I→J) (S:Finset J) (k:J) (A:Matrix I I ℂ):
    gppwPartialPinch g (insert k S) A=
      gppwCutPinch (fun i=>decide (g i=k)) (gppwPartialPinch g S A):=by
  ext i j
  simp only [gppwPartialPinch,gppwCutPinch,Finset.forall_mem_insert,decide_eq_decide]
  by_cases h:(g i=k ↔ g j=k) <;> simp [h]

theorem gppwPartialPinch_contract (g:I→J) (S:Finset J) (A:Matrix I I ℂ) {p:ℝ} (hp:1≤p):
    finiteSchatten p (gppwPartialPinch g S A)≤finiteSchatten p A:=by
  induction S using Finset.induction_on with
  | empty =>
    have he:gppwPartialPinch g ∅ A=A:=by ext i j;simp [gppwPartialPinch]
    rw [he]
  | insert k S hk ih=>
    rw [gppwPartialPinch_insert]
    exact (gppwCutPinch_contract _ _ hp).trans ih

def gppwBlockPinch (g:I→J) (A:Matrix I I ℂ):Matrix I I ℂ:=fun i j=>if g i=g j then A i j else 0

lemma gppwBlockPinch_partial (g:I→J) (A:Matrix I I ℂ):
    gppwBlockPinch g A=gppwPartialPinch g (Finset.univ.image g) A:=by
  ext i j
  simp only [gppwBlockPinch,gppwPartialPinch]
  by_cases h:g i=g j
  · simp [h]
  · have hn:¬∀ k∈Finset.univ.image g,g i=k↔g j=k:=by
      intro he
      exact h ((he (g i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)).mp rfl).symm
    rw [if_neg h,if_neg hn]

theorem gppwBlockPinch_contract (g:I→J) (A:Matrix I I ℂ) {p:ℝ} (hp:1≤p):
    finiteSchatten p (gppwBlockPinch g A)≤finiteSchatten p A:=by
  rw [gppwBlockPinch_partial]
  exact gppwPartialPinch_contract g _ A hp

def gppwDiag (A:Matrix I I ℂ):Matrix I I ℂ:=gppwBlockPinch id A

theorem gppwDiag_contract (A:Matrix I I ℂ) {p:ℝ} (hp:1≤p):
    finiteSchatten p (gppwDiag A)≤finiteSchatten p A:=gppwBlockPinch_contract id A hp

lemma gppwDiag_star (A:Matrix I I ℂ):gppwDiag (star A)=star (gppwDiag A):=by
  ext i j
  simp only [gppwDiag,gppwBlockPinch,id_eq,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
  by_cases h:i=j <;> simp [h,eq_comm]

#print axioms gppwBlockPinch_contract
end
end R407
