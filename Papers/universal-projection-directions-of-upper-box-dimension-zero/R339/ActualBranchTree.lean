import Mathlib
namespace R339.Actual
open Set Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 2300000
variable {ι:Type*}[Fintype ι][Nonempty ι][DecidableEq ι]

def treeMark {A:ℕ}(T:Finset (Fin A→ι))(u:Fin A→ι)(j:Fin A):Prop:=
    ∃v:ι,∀w∈T,(∀i:Fin A,i.val<j.val→w i=u i)→w j≠v
def treeMarks {A:ℕ}(T:Finset (Fin A→ι))(u:Fin A→ι):ℕ:=
    ∑j:Fin A,if treeMark T u j then 1 else 0
def rootChild {A:ℕ}(T:Finset (Fin (A+1)→ι))(v:ι):Finset (Fin A→ι):=
    Finset.univ.filter fun t=>Fin.cons v t∈T
def rootLabels {A:ℕ}(T:Finset (Fin (A+1)→ι)):Finset ι:=
    Finset.univ.filter fun v=>(rootChild T v).Nonempty

lemma rootChild_mem {A:ℕ}{T:Finset (Fin (A+1)→ι)}{v:ι}{t:Fin A→ι}:
    t∈rootChild T v↔Fin.cons v t∈T:=by simp [rootChild]
lemma rootLabels_mem {A:ℕ}{T:Finset (Fin (A+1)→ι)}{v:ι}:
    v∈rootLabels T↔∃t:Fin A→ι,Fin.cons v t∈T:=by simp [rootLabels,Finset.Nonempty,rootChild_mem]
lemma treeMark_root {A:ℕ}(T:Finset (Fin (A+1)→ι))(u:Fin (A+1)→ι):
    treeMark T u 0↔(rootLabels T).card<Fintype.card ι:=by
  have he:treeMark T u 0↔∃v:ι,v∉rootLabels T:=by
    constructor
    · rintro ⟨v,hv⟩
      refine ⟨v,?_⟩
      intro h
      rcases rootLabels_mem.mp h with ⟨t,ht⟩
      exact (hv _ ht (fun i hi=>by exact (Nat.not_lt_zero i.val hi).elim)) (Fin.cons_zero _ _)
    · rintro ⟨v,hv⟩
      refine ⟨v,?_⟩
      intro w hw _ he
      apply hv
      refine rootLabels_mem.mpr ⟨Fin.tail w,?_⟩
      have H:Fin.cons (w 0) (Fin.tail w)=w:=Fin.cons_self_tail w
      rwa [←he,H]
  rw [he]
  constructor
  · rintro ⟨v,hv⟩
    have H:rootLabels T⊂Finset.univ:=Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _,fun h=>hv (h ▸ Finset.mem_univ v)⟩
    simpa using Finset.card_lt_card H
  · intro h
    by_cases hNot:∃v:ι,v∉rootLabels T
    · exact hNot
    have hh : ∀v:ι, v∈rootLabels T := by
      intro v
      by_contra hv
      exact hNot ⟨v,hv⟩
    have H:rootLabels T=Finset.univ:=Finset.eq_univ_of_forall hh
    simp [H] at h
lemma treeMark_tail {A:ℕ}(T:Finset (Fin (A+1)→ι))(v:ι)(u:Fin A→ι)(j:Fin A):
    treeMark T (Fin.cons v u) j.succ↔treeMark (rootChild T v) u j:=by
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨w,?_⟩
    intro t ht hAgree
    have H:∀i:Fin (A+1),i.val<j.succ.val→(@Fin.cons A (fun _=>ι) v t) i=(@Fin.cons A (fun _=>ι) v u) i:=by
      intro i
      refine Fin.cases ?_ (fun k=>?_) i
      · intro _;simp
      · intro hi
        have hi':k.val<j.val:=by simpa using hi
        exact hAgree k hi'
    exact hw _ (rootChild_mem.mp ht) H
  · rintro ⟨w,hw⟩
    refine ⟨w,?_⟩
    intro t ht hAgree
    have hHead:t 0=v:=by simpa using hAgree 0 (by simp)
    let z:=Fin.tail t
    have he:Fin.cons v z=t:=by rw [←hHead,Fin.cons_self_tail]
    have hZ:z∈rootChild T v:=rootChild_mem.mpr (he.symm ▸ ht)
    have H:∀i:Fin A,i.val<j.val→z i=u i:=fun i hi=>by
      have H:=hAgree i.succ (by simpa using hi)
      exact H
    exact hw z hZ H
lemma treeMarks_succ {A:ℕ}(T:Finset (Fin (A+1)→ι))(v:ι)(u:Fin A→ι):
    treeMarks T (Fin.cons v u)=(if (rootLabels T).card<Fintype.card ι then 1 else 0)+treeMarks (rootChild T v) u:=by
  unfold treeMarks
  rw [Fin.sum_univ_succ]
  simp_rw [treeMark_root,treeMark_tail]

def headTailEquiv(A:ℕ): (Fin (A+1)→ι) ≃ ι×(Fin A→ι) where
  toFun u:=(u 0,Fin.tail u)
  invFun p:=Fin.cons p.1 p.2
  left_inv:=Fin.cons_self_tail
  right_inv:=fun p=>by ext <;> simp

lemma rootChildren_card {A:ℕ}(T:Finset (Fin (A+1)→ι)):
    T.card=∑v∈rootLabels T,(rootChild T v).card:=by
  have he:T.card=∑w:Fin (A+1)→ι,if w∈T then (1:ℕ) else 0:=by simp
  rw [he]
  have hSum:(∑w:Fin (A+1)→ι,if w∈T then (1:ℕ) else 0)=
      ∑p:ι×(Fin A→ι),if Fin.cons p.1 p.2∈T then 1 else 0:=by
    apply Fintype.sum_equiv (headTailEquiv A)
    intro w
    simp [headTailEquiv,Fin.cons_self_tail]
  rw [hSum,Fintype.sum_prod_type]
  have hI(v:ι):(∑u:Fin A→ι,if Fin.cons v u∈T then 1 else 0)=(rootChild T v).card:=by simp [rootChild,Finset.sum_boole]
  simp_rw [hI]
  rw [←Finset.sum_subset (Finset.subset_univ (rootLabels T))]
  intro v _ hv
  apply Finset.card_eq_zero.mpr
  by_contra h
  exact hv (by simp [rootLabels,Finset.nonempty_iff_ne_empty,h])

/-- Sharp elementary marked-branch budget for an actual family of
finite paths. No assigned leaf weights are hypotheses: the proof is
induction on roots and averages, charging every parent missing a child. -/
theorem actual_branching_card {A m:ℕ}(hL:2≤Fintype.card ι)(T:Finset (Fin A→ι))
    (hMark:∀w∈T,m≤treeMarks T w):
    (T.card:ℝ)≤(Fintype.card ι:ℝ)^A*(1-(Fintype.card ι:ℝ)⁻¹)^m:=by
  let L:ℝ:=Fintype.card ι
  have hL2:2≤L:=by unfold L;exact_mod_cast hL
  have hLp:0<L:=by linarith
  let p:ℝ:=1-L⁻¹
  have hp:0<p:=sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  have hp1:p≤1:=by unfold p;linarith [inv_nonneg.mpr hLp.le]
  change (T.card:ℝ)≤L^A*p^m
  induction A generalizing m with
  | zero =>
    by_cases hT:T.Nonempty
    · obtain ⟨w,hw⟩:=hT
      have hm:m=0:=by have H:=hMark w hw;simpa [treeMarks] using H
      rw [hm,pow_zero,pow_zero,mul_one]
      exact_mod_cast (T.card_le_univ.trans_eq (by simp))
    · have hT0:T=∅:=Finset.not_nonempty_iff_eq_empty.mp hT
      rw [hT0,Finset.card_empty,Nat.cast_zero]
      positivity
  | succ A ih =>
    by_cases hm:m=0
    · rw [hm,pow_zero,mul_one]
      unfold L
      exact_mod_cast (T.card_le_univ.trans_eq (by simp [Fintype.card_fun]))
    have hm0:0 < m :=Nat.pos_of_ne_zero hm
    let ℛ:=rootLabels T
    have hR:ℛ.card≤Fintype.card ι:=ℛ.card_le_univ
    by_cases hmiss:ℛ.card<Fintype.card ι
    · have hChild:∀v∈ℛ, ((rootChild T v).card:ℝ)≤L^A*p^(m-1):=by
        intro v hv
        apply ih
        intro u hu
        have H:=hMark (Fin.cons v u) (rootChild_mem.mp hu)
        rw [treeMarks_succ,if_pos hmiss] at H
        omega
      rw [rootChildren_card]
      push_cast
      have H:=Finset.sum_le_sum hChild
      rw [Finset.sum_const,nsmul_eq_mul] at H
      have hR':(ℛ.card:ℝ)≤L-1:=by
        have HH:ℛ.card+1≤Fintype.card ι:=hmiss
        have Hr: (ℛ.card:ℝ)+1≤L:=by unfold L;exact_mod_cast HH
        linarith
      push_cast at *
      calc
        _≤(ℛ.card:ℝ)*(L^A*p^(m-1)):=H
        _≤(L-1)*(L^A*p^(m-1)):=mul_le_mul_of_nonneg_right hR' (by positivity)
        _=L^(A+1)*p^m:=by
          rw [show m=(m-1)+1 by omega,pow_succ,pow_succ]
          unfold p
          field_simp [hLp.ne']
          ring
    · have hChild:∀v∈ℛ, ((rootChild T v).card:ℝ)≤L^A*p^m:=by
        intro v hv
        apply ih
        intro u hu
        have H:=hMark (Fin.cons v u) (rootChild_mem.mp hu)
        rw [treeMarks_succ,if_neg hmiss,zero_add] at H
        exact H
      rw [rootChildren_card]
      push_cast
      have H:=Finset.sum_le_sum hChild
      rw [Finset.sum_const,nsmul_eq_mul] at H
      calc
        _≤(ℛ.card:ℝ)*(L^A*p^m):=H
        _≤L*(L^A*p^m):=mul_le_mul_of_nonneg_right (by unfold L; exact_mod_cast hR) (by positivity)
        _=L^(A+1)*p^m:=by rw [pow_succ];ring
end
end R339.Actual
