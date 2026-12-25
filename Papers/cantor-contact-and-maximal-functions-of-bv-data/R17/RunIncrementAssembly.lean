import R17.RunCompletionReceiver
import R17.ActualBumpGradient

namespace R17
open Finset Real MeasureTheory
open scoped BigOperators Classical Gradient
noncomputable section
set_option maxHeartbeats 2100000
variable {d:ℕ} [Nonempty (Fin d)]
variable {I:Type*} [Fintype I] [DecidableEq I]

def blockIncrementGradient (H:ℕ→X d) (q:ℕ→ℕ→X d) (i k:ℕ):X d:=
    if k=i then q i k-H i else q i k-q i (k-1)

lemma blockIncrementGradient_sum (H:ℕ→X d) (q:ℕ→ℕ→X d) {i k:ℕ} (hik:i≤k):
    (∑l∈Icc i k,blockIncrementGradient H q i l)=q i k-H i:=by
  induction k,hik using Nat.le_induction with
  | base=>simp [blockIncrementGradient]
  | succ k hk ih=>
    rw [sum_Icc_succ_top (by omega),ih,blockIncrementGradient,if_neg (by omega),
      show k+1-1=k by omega]
    abel

/-- Every signed block gradient decomposes into its starting
baseline and running increments; the true completion mass receiver
turns it into the actual start-time marginals. -/
theorem completionMass_signed_increments (N:ℕ) (b:ℕ→Fin (N+1)→I→ℝ)
    (i:Fin (N+1)) (n:I) (v:X d) (H:ℕ→X d) (q:ℕ→ℕ→X d):
    (∑k∈Icc i.val N,completionMass N b k i n*@inner ℝ _ _ v (q i.val k))=
      b i.val i n*@inner ℝ _ _ v (H i.val)+
        ∑l∈Icc i.val N,b l i n*@inner ℝ _ _ v (blockIncrementGradient H q i.val l):=by
  let D:=completionMass N b
  have he:∀k∈Icc i.val N,@inner ℝ _ _ v (q i.val k)=
      @inner ℝ _ _ v (H i.val)+∑l∈Icc i.val k,@inner ℝ _ _ v (blockIncrementGradient H q i.val l):=by
    intro k hk
    rw [←inner_sum,blockIncrementGradient_sum H q (mem_Icc.mp hk).1,inner_sub_right]
    ring
  calc
    _=∑k∈Icc i.val N,D k i n*(@inner ℝ _ _ v (H i.val)+
        ∑l∈Icc i.val k,@inner ℝ _ _ v (blockIncrementGradient H q i.val l)):=by
      apply sum_congr rfl
      intro k hk
      rw [he k hk]
    _=_:=by
      simp_rw [mul_add,sum_add_distrib,←sum_mul]
      rw [completionMass_tail N b (Nat.le_of_lt_succ i.isLt) i le_rfl,
        completionMass_increment_receiver N b i n (fun l=>@inner ℝ _ _ v (blockIncrementGradient H q i.val l))]

/-- The final pointwise finite-running-maximum inequality in the
form needed for signed integration by parts. The entire history
has been replaced by its actual marginals and actual gradients. -/
theorem fullMaximum_signed_history (N:ℕ) (P:ℕ→I→I→ℝ)
    (u:Fin (N+1)×I→ℝ) (hu:∀a,0≤u a)
    (hu0:∀a,0< a.1.val→u a=0) (hum:∑a,u a=1) (hP:∀k,RowStochastic (P k))
    (G:ℕ→X d→ℝ) (lab:I→X d) (hlab:∀n,‖lab n‖=1)
    {x:X d} (p:ℕ→X d) (q:ℕ→ℕ→X d) (H:ℕ→X d)
    (hg:∀j≤N,HasGradientAt (G j) (p j) x)
    (hq:∀i k,i≤k→k≤N→HasGradientAt (blockMaximum G i k) (q i k) x)
    {γ:ℝ} (hγ:0≤γ):
    γ*‖q 0 N‖≤∑i:Fin (N+1),∑n:I,
      (runMass N P u i.val i n*@inner ℝ _ _ (lab n) (H i.val)+
        (∑l∈Icc i.val N,runMass N P u l i n*
          @inner ℝ _ _ (lab n) (blockIncrementGradient H q i.val l))+
        (1+γ)*∑l∈Icc i.val N,runMass N P u l i n*reverseConeError (lab n) (p l) γ) := by
  refine (fullMaximum_completion_cone N P u hu hu0 hum hP G lab hlab p q hg hq hγ).trans_eq ?_
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro n hn
  simp_rw [mul_add,sum_add_distrib]
  rw [completionMass_signed_increments N (runMass N P u) i n (lab n) H q]
  congr 1
  simp_rw [←mul_assoc,mul_comm (completionMass N (runMass N P u) _ i n) (1+γ),mul_assoc,←mul_sum]
  rw [completionMass_increment_receiver N (runMass N P u) i n
    (fun l=>reverseConeError (lab n) (p l) γ)]

/-- These are the actual functions Z_{i,k}; no derivative identity is
assumed. The first increment subtracts the baseline H_i; subsequent
increments are consecutive true running finite maxima. -/
def blockIncrement (G H:ℕ→X d→ℝ) (i k:ℕ):X d→ℝ:=
  if k=i then fun x=>blockMaximum G i k x-H i x else fun x=>blockMaximum G i k x-blockMaximum G i (k-1) x

lemma blockIncrement_hasGradient (G H:ℕ→X d→ℝ) {x:X d} (q:ℕ→ℕ→X d) (h:ℕ→X d)
    (hq:∀i k,i≤k→HasGradientAt (blockMaximum G i k) (q i k) x)
    (hh:∀i,HasGradientAt (H i) (h i) x) {i k:ℕ} (hik:i≤k):
    HasGradientAt (blockIncrement G H i k) (blockIncrementGradient h q i k) x:=by
  unfold blockIncrement blockIncrementGradient
  by_cases he:k=i
  · rw [if_pos he,if_pos he]
    unfold HasGradientAt HasGradientAtFilter
    rw [map_sub]
    exact (hq i k hik).sub (hh i)
  · rw [if_neg he,if_neg he]
    unfold HasGradientAt HasGradientAtFilter
    rw [map_sub]
    exact (hq i k hik).sub (hq i (k-1) (by omega))

end
end R17
