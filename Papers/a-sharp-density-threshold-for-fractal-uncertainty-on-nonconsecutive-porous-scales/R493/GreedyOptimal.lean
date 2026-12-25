import R493.BFWeightedReceiver
namespace R493
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

def greedyNext (B : Finset ℕ) (m i : ℕ) : Option ℕ :=
  let S := B.filter (fun j=>i+m ≤ j)
  if h : S.Nonempty then some (S.min' h) else none

def greedyList (B : Finset ℕ) (m : ℕ) : ℕ→ℕ→Option (List ℕ)
  | 0,_ => some []
  | J+1,i => (greedyNext B m i).bind (fun k=>(greedyList B m J k).map (List.cons k))

lemma greedyNext_min (B : Finset ℕ) (m i v : ℕ) (hv : v ∈ B) (hiv : i+m ≤ v) :
    ∃ k,greedyNext B m i=some k ∧ k ∈ B ∧ i+m ≤ k ∧ k ≤ v := by
  let S := B.filter (fun j=>i+m ≤ j)
  have hv' : v ∈ S := Finset.mem_filter.mpr ⟨hv,hiv⟩
  have hS : S.Nonempty := ⟨v,hv'⟩
  let k := S.min' hS
  have hk := Finset.min'_mem S hS
  refine ⟨k,?_,(Finset.mem_filter.mp hk).1,(Finset.mem_filter.mp hk).2,Finset.min'_le S v hv'⟩
  dsimp [greedyNext]
  rw [dif_pos hS]

lemma greedyNext_valid (B : Finset ℕ) (m i k : ℕ) (h : greedyNext B m i=some k) :
    k ∈ B ∧ i+m ≤ k := by
  unfold greedyNext at h
  dsimp only at h
  split at h
  · next hS =>
    have hmem := Finset.min'_mem _ hS
    have he := Option.some.inj h
    rwa [he,Finset.mem_filter] at hmem
  · simp at h

/-- Greedy feasibility and coordinatewise optimality for every genuine
separated list; all lengths and arbitrary gaps retained. -/
theorem greedyList_dominates (B : Finset ℕ) (m i : ℕ) (v : List ℕ)
    (hMem : ∀ j ∈ v,j ∈ B ∧ i+m ≤ j) (hPair : v.Pairwise (fun a b=>a+m ≤ b)) :
    ∃ u,greedyList B m v.length i=some u ∧
      (∀ j ∈ u,j ∈ B ∧ i+m ≤ j) ∧ u.Pairwise (fun a b=>a+m ≤ b) ∧ List.Forall₂ (· ≤ ·) u v := by
  induction v generalizing i with
  | nil => exact ⟨[],rfl,by simp,by simp,List.Forall₂.nil⟩
  | cons v vs ih =>
    have hv := hMem v (by simp)
    obtain ⟨k,hk,hkB,hki,hkv⟩ := greedyNext_min B m i v hv.1 hv.2
    have hTail := List.pairwise_cons.mp hPair
    have hTailMem : ∀ j ∈ vs,j ∈ B ∧ k+m ≤ j := by
      intro j hj
      exact ⟨(hMem j (by simp [hj])).1,by have h := hTail.1 j hj; omega⟩
    obtain ⟨u,hu,huMem,huPair,huRel⟩ := ih k hTailMem hTail.2
    refine ⟨k::u,?_,?_,?_,List.Forall₂.cons hkv huRel⟩
    · simp [greedyList,hk,hu]
    · intro j hj
      rw [List.mem_cons] at hj
      rcases hj with rfl|hj
      · exact ⟨hkB,hki⟩
      · have hh := huMem j hj
        exact ⟨hh.1,by omega⟩
    · exact List.pairwise_cons.mpr ⟨fun j hj=>(huMem j hj).2,huPair⟩

lemma greedyList_valid (B : Finset ℕ) (m J i : ℕ) (u : List ℕ)
    (h : greedyList B m J i=some u) :
    u.length=J ∧ (∀ j ∈ u,j ∈ B ∧ i+m ≤ j) ∧ u.Pairwise (fun a b=>a+m ≤ b) := by
  induction J generalizing i u with
  | zero =>
    change some []=some u at h
    have he := Option.some.inj h
    subst u
    simp
  | succ J ih =>
    cases hk : greedyNext B m i with
    | none => simp [greedyList,hk] at h
    | some k =>
      cases hu : greedyList B m J k with
      | none => simp [greedyList,hk,hu] at h
      | some us =>
        have hh := ih k us hu
        have hkm := greedyNext_valid B m i k hk
        simp [greedyList,hk,hu] at h
        subst u
        refine ⟨by simp [hh.1],?_,List.pairwise_cons.mpr ⟨fun j hj=>(hh.2.1 j hj).2,hh.2.2⟩⟩
        intro j hj
        rw [List.mem_cons] at hj
        rcases hj with rfl|hj
        · exact hkm
        · have h := hh.2.1 j hj
          exact ⟨h.1,by omega⟩

theorem greedy_feasible_iff (B : Finset ℕ) (m J i : ℕ) :
    (∃ u,greedyList B m J i=some u)↔separatedChain B i m J := by
  constructor
  · rintro ⟨u,hu⟩
    have h := greedyList_valid B m J i u hu
    exact ⟨u,h.1,h.2⟩
  · rintro ⟨v,hv,hMem,hPair⟩
    obtain ⟨u,hu,_,_,_⟩ := greedyList_dominates B m i v hMem hPair
    rw [hv] at hu
    exact ⟨u,hu⟩

def listOffsets (i : ℕ) (u : List ℕ) (j : ℕ) := u.getD j 0-i
def listedCost (r0 lam : ℝ) (i : ℕ) (u : List ℕ) :=
  actualChainCost r0 lam (listOffsets i u) u.length

/-- True greedy minimizes the exact exponential cost in the paper. -/
lemma listCost_mono (r0 lam : ℝ) (hr : 0 ≤ r0) (hlam : 0 < lam) (i : ℕ)
    (u v : List ℕ) (h : List.Forall₂ (· ≤ ·) u v) :
    listedCost r0 lam i u≤listedCost r0 lam i v := by
  unfold listedCost actualChainCost chainPrefix
  rw [← h.length_eq]
  apply Finset.sum_le_sum
  intro j hj
  have hj' : j < u.length := Finset.mem_range.mp hj
  have hv : j < v.length := by rwa [←h.length_eq]
  have hrel := h.get hj' hv
  have hcmp : listOffsets i u j ≤ listOffsets i v j := by
    unfold listOffsets
    rw [List.getD_eq_getElem _ _ hj',List.getD_eq_getElem _ _ hv]
    exact Nat.sub_le_sub_right hrel i
  unfold chainScale
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hcmp) (by unfold chainRadius; positivity)

end
end R493
