import R17.RunCompletion
import R17.MaximumAssembly

namespace R17
open Finset Real
open scoped BigOperators Classical Gradient
noncomputable section
set_option maxHeartbeats 2000000
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- Signed receiver: summing a completed-run reward computed as a
sum of its running increments equals summing those increments
against the true time-start marginals. No positivity on rewards. -/
theorem completionMass_increment_receiver (N:ℕ) (b:ℕ→Fin (N+1)→I→ℝ)
    (i:Fin (N+1)) (n:I) (f:ℕ→ℝ):
    (∑k∈Icc i.val N,completionMass N b k i n*(∑l∈Icc i.val k,f l))=
      ∑l∈Icc i.val N,b l i n*f l:=by
  let A:=Icc i.val N
  have H:∀k∈A,Icc i.val k=A.filter (fun l=>l≤k):=by
    intro k hk
    have hk':=mem_Icc.mp hk
    ext l
    simp only [A,mem_Icc,mem_filter]
    omega
  calc
    _=∑k∈A,∑l∈A,completionMass N b k i n*(if l≤k then f l else 0):=by
      apply sum_congr rfl
      intro k hk
      rw [H k hk,sum_filter,mul_sum]
    _=∑l∈A,∑k∈A,completionMass N b k i n*(if l≤k then f l else 0):=sum_comm
    _=∑l∈A,b l i n*f l:=by
      apply sum_congr rfl
      intro l hl
      let W:=A.filter (fun k=>l≤k)
      have he:W=Icc l N:=by
        have HH:=mem_Icc.mp hl
        ext k
        simp only [W,A,mem_filter,mem_Icc]
        omega
      simp_rw [mul_ite,mul_zero]
      rw [←sum_filter,←sum_mul]
      change (∑k∈W,completionMass N b k i n)*f l=_
      rw [he,completionMass_tail N b (mem_Icc.mp hl).2 i (mem_Icc.mp hl).1]

variable {d:ℕ} [Nonempty (Fin d)]

def blockMaximum (G:ℕ→X d→ℝ) (i k:ℕ):X d→ℝ:=
  finiteMaximum (Icc i k) G

lemma blockMaximum_self (G:ℕ→X d→ℝ) (i:ℕ):blockMaximum G i i=G i:=by
  funext x
  unfold blockMaximum finiteMaximum
  rw [Icc_self]
  simp

lemma blockMaximum_ge (G:ℕ→X d→ℝ) {i k j:ℕ} (hij:i≤j) (hjk:j≤k) (x:X d):
    G j x≤blockMaximum G i k x:=finiteMaximum_ge G x (mem_Icc.mpr ⟨hij,hjk⟩)

lemma blockMaximum_le_full (G:ℕ→X d→ℝ) {i k N:ℕ} (hik:i≤k) (hk:k≤N) (x:X d):
    blockMaximum G i k x≤blockMaximum G 0 N x:=by
  obtain ⟨j,hj,he⟩:=finiteMaximum_exists_active (nonempty_Icc.mpr hik) G x
  unfold blockMaximum
  rw [he]
  exact finiteMaximum_ge G x (mem_Icc.mpr ⟨Nat.zero_le _,(mem_Icc.mp hj).2.trans hk⟩)

lemma blockMaximum_gradient_eq_cover (G:ℕ→X d→ℝ) {i k t N:ℕ} {x p q:X d}
    (hit:i≤t) (htk:t≤k) (hk:k≤N)
    (hmax:HasGradientAt (blockMaximum G 0 N) p x)
    (hblock:HasGradientAt (blockMaximum G i k) q x)
    (ht:blockMaximum G 0 N x=G t x):
    p=q:=by
  apply equal_gradient_of_touching hmax hblock
  · exact fun y=>blockMaximum_le_full G (hit.trans htk) hk y
  · exact le_antisymm (by rw [ht];exact blockMaximum_ge G hit htk x) (blockMaximum_le_full G (hit.trans htk) hk x)

/-- The maximum gradient is paid by the expected completed-run cone
charge. The proof uses only one actual active component t and the
exact run coverage probability; no combinatorial run partition is
assumed, and ties are handled by the actual differentiable maximum. -/
theorem fullMaximum_completion_cone (N:ℕ) (P:ℕ→I→I→ℝ)
    (u:Fin (N+1)×I→ℝ) (hu:∀a,0≤u a)
    (hu0:∀a,0<a.1.val→u a=0) (hum:∑a,u a=1) (hP:∀k,RowStochastic (P k))
    (G:ℕ→X d→ℝ) (lab:I→X d) (hlab:∀n,‖lab n‖=1)
    {x:X d} (p:ℕ→X d) (q:ℕ→ℕ→X d)
    (hg:∀j≤N,HasGradientAt (G j) (p j) x)
    (hq:∀i k,i≤k→k≤N→HasGradientAt (blockMaximum G i k) (q i k) x)
    {γ:ℝ} (hγ:0≤γ):
    γ*‖q 0 N‖≤∑i:Fin (N+1),∑n:I,∑k∈Icc i.val N,
      completionMass N (runMass N P u) k i n*
        (@inner ℝ _ _ (lab n) (q i.val k)+(1+γ)*∑l∈Icc i.val k,reverseConeError (lab n) (p l) γ):=by
  let D:=completionMass N (runMass N P u)
  let E:=fun i k n=>@inner ℝ _ _ (lab n) (q i k)+(1+γ)*∑l∈Icc i k,reverseConeError (lab n) (p l) γ
  obtain ⟨t,ht,hact⟩:=finiteMaximum_exists_active (nonempty_Icc.mpr (Nat.zero_le N)) G x
  have htN: t≤N:=(mem_Icc.mp ht).2
  have hc:∀i:Fin (N+1),∀n k,i.val≤k→k≤N→γ*‖q i.val k‖≤E i.val k n:=by
    intro i n k hik hk
    exact finiteMaximum_cone_bound (nonempty_Icc.mpr hik)
      (hq i.val k hik hk) (fun j hj=>hg j ((mem_Icc.mp hj).2.trans hk)) (hlab n) hγ
  have hn:∀i:Fin (N+1),∀n k,i.val≤k→k≤N→0≤D k i n*E i.val k n:=by
    intro i n k hik hk
    apply mul_nonneg (runMass_completion_nonneg N P u hu hP hk i n)
    exact (mul_nonneg hγ (norm_nonneg _)).trans (hc i n k hik hk)
  have Hcover: (∑i:Fin (N+1),∑n:I,∑k∈Icc i.val N,
      if i.val≤t∧t≤k then D k i n else 0)=1:=by
    have H:=completionMass_cover N P u hP hu0 hum htN
    refine (sum_congr rfl (fun i _=>sum_congr rfl (fun n _=>?_))).trans H
    by_cases hi:i.val≤t
    · simp only [hi,true_and,if_true]
      rw [←sum_filter]
      have he:(Icc i.val N).filter (fun k=>t≤k)=Icc t N:=by
        ext k
        simp only [mem_Icc,mem_filter]
        omega
      rw [he]
    · simp [hi]
  have hpoint:∀i:Fin (N+1),∀n k,i.val≤k→k≤N→
      (if i.val≤t∧t≤k then D k i n else 0)*(γ*‖q 0 N‖)≤D k i n*E i.val k n:=by
    intro i n k hik hk
    by_cases H:i.val≤t∧t≤k
    · rw [if_pos H,blockMaximum_gradient_eq_cover G H.1 H.2 hk
        (hq 0 N (Nat.zero_le _) le_rfl) (hq i.val k hik hk) hact]
      exact mul_le_mul_of_nonneg_left (hc i n k hik hk) (runMass_completion_nonneg N P u hu hP hk i n)
    · rw [if_neg H,zero_mul]
      exact hn i n k hik hk
  have HH:=sum_le_sum (s:=univ) (fun i _=>sum_le_sum (s:=univ) (fun n _=>
    sum_le_sum (s:=Icc i.val N) (fun k hk=>hpoint i n k (mem_Icc.mp hk).1 (mem_Icc.mp hk).2)))
  simp_rw [←sum_mul] at HH
  rw [Hcover,one_mul] at HH
  exact HH

end
end R17
