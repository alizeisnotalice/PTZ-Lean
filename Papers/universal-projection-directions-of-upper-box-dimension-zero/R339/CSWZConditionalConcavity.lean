import R339.CSWZEntropyIncrement
namespace R339.CSWZ
open Finset Set
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 4000000

lemma pushWeight_mixture {I J K:Type*}(S:Finset I)(T:Finset J)(w:J→I→ℝ)(p:J→ℝ)(f:I→K)(z:K):
    pushWeight S (fun x=>∑j∈T,p j*w j x) f z=∑j∈T,p j*pushWeight S (w j) f z:=by
  unfold pushWeight
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

lemma weighted_fiber_entropy_concave {I J K:Type*}(S:Finset I)(T:Finset J)(w:J→I→ℝ)(p:J→ℝ)(f:I→K)
    (hp:∀j∈T,0 ≤ p j)(hw:∀j∈T,∀i∈S,0 ≤ w j i)(z:K):
    (∑j∈T,p j*pushWeight S (w j) f z*
      shannon (S.filter fun i=>f i=z) (fun i=>w j i/pushWeight S (w j) f z)) ≤ 
      pushWeight S (fun i=>∑j∈T,p j*w j i) f z*
      shannon (S.filter fun i=>f i=z) (fun i=>(∑j∈T,p j*w j i)/pushWeight S (fun i=>∑j∈T,p j*w j i) f z):=by
  let F:=S.filter (fun i=>f i=z)
  let q:=fun j=>pushWeight S (w j) f z
  let C:=∑j∈T,p j*q j
  have hq:∀j∈T,0 ≤ q j:=fun j hj=>pushWeight_nonneg S (w j) f (hw j hj) z
  have hC:0 ≤ C:=Finset.sum_nonneg fun j hj=>mul_nonneg (hp j hj) (hq j hj)
  rw [pushWeight_mixture]
  change _ ≤ C*shannon F (fun i=>(∑j∈T,p j*w j i)/C)
  by_cases h0:C=0
  · have hZero:∀j∈T,p j*q j=0:=by
      intro j hj
      exact le_antisymm ((Finset.single_le_sum (fun j hj=>mul_nonneg (hp j hj) (hq j hj)) hj).trans_eq h0) (mul_nonneg (hp j hj) (hq j hj))
    rw [h0,zero_mul]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro j hj
    change p j*q j*_=0
    rw [hZero j hj,zero_mul]
  have hC':0<C:=lt_of_le_of_ne hC (Ne.symm h0)
  let mixFrac:=fun j=>p j*q j/C
  have hmixFrac:∀j∈T,0 ≤ mixFrac j:=fun j hj=>div_nonneg (mul_nonneg (hp j hj) (hq j hj)) hC
  have hmixFracsum:∑j∈T,mixFrac j=1:=by unfold mixFrac;rw [←Finset.sum_div];change C/C=1;exact div_self h0
  have hIdentity:∀i∈F,(∑j∈T,mixFrac j*(w j i/q j))=(∑j∈T,p j*w j i)/C:=by
    intro i hi
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j hj
    by_cases hq0:q j=0
    · have hwi:w j i=0:=pushWeight_eq_zero_fiber S (w j) f (hw j hj) hq0 i hi
      simp [mixFrac,hq0,hwi]
    · unfold mixFrac
      field_simp
      ring
  have H:=shannon_mixture_concave T F (fun j i=>w j i/q j) mixFrac hmixFrac hmixFracsum
    (fun j hj i hi=>div_nonneg (hw j hj i (Finset.mem_filter.mp hi).1) (hq j hj))
  have hH:shannon F (fun i=>∑j∈T,mixFrac j*(w j i/q j))=shannon F (fun i=>(∑j∈T,p j*w j i)/C):=by
    unfold shannon
    exact Finset.sum_congr rfl fun i hi=>congrArg Real.negMulLog (hIdentity i hi)
  rw [hH] at H
  have H':C*(∑j∈T,mixFrac j*shannon F (fun i=>w j i/q j)) ≤ C*shannon F (fun i=>(∑j∈T,p j*w j i)/C):=mul_le_mul_of_nonneg_left H hC
  rw [Finset.mul_sum] at H'
  convert H' using 1
  apply Finset.sum_congr rfl
  intro j hj
  change p j*q j*shannon F (fun i=>w j i/q j)=C*(mixFrac j*shannon F (fun i=>w j i/q j))
  unfold mixFrac
  field_simp

/-- Genuine concavity of conditional Shannon entropy under finite
mixtures, proved at each actual coarse fiber. Zero-mass fibers
are handled explicitly. -/
theorem conditional_entropy_mixture {I J K:Type*}(S:Finset I)(T:Finset J)(w:J→I→ℝ)(p:J→ℝ)(f:I→K)
    (hp:∀j∈T,0 ≤ p j)(hw:∀j∈T,∀i∈S,0 ≤ w j i):
    (∑j∈T,p j*(shannon S (w j)-shannon (S.image f) (pushWeight S (w j) f))) ≤ 
      shannon S (fun i=>∑j∈T,p j*w j i)-
        shannon (S.image f) (pushWeight S (fun i=>∑j∈T,p j*w j i) f):=by
  have hMix:∀i∈S,0 ≤ ∑j∈T,p j*w j i:=fun i hi=>Finset.sum_nonneg fun j hj=>mul_nonneg (hp j hj) (hw j hj i hi)
  have he:∀j∈T,shannon S (w j)-shannon (S.image f) (pushWeight S (w j) f)=
      ∑z∈S.image f,pushWeight S (w j) f z*shannon (S.filter fun i=>f i=z) (fun i=>w j i/pushWeight S (w j) f z):=by
    intro j hj
    rw [shannon_chain S (w j) f (hw j hj),add_sub_cancel_left]
  rw [shannon_chain S _ f hMix,add_sub_cancel_left]
  rw [Finset.sum_congr rfl (fun j hj=>by rw [he j hj])]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro z hz
  simp_rw [←mul_assoc]
  exact weighted_fiber_entropy_concave S T w p f hp hw z

end
end R339.CSWZ
