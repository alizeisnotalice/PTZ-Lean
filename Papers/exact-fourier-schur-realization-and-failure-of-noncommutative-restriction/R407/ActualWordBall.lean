import R407.ActualTree
open scoped Pointwise
open Filter Topology
namespace R407
open FreeGroup Finset
noncomputable section

def wordShell : ℕ → Finset FreeRankTwo
  | 0 => {1}
  | n+1 => allChildren (wordShell n)

lemma mem_wordShell (n : ℕ) (w : FreeRankTwo) :
    w∈wordShell n ↔ w.norm=n := by
  induction n generalizing w with
  | zero => simp [wordShell,FreeGroup.norm_eq_zero]
  | succ n ih =>
    change w∈allChildren (wordShell n) ↔ w.norm=n+1
    rw [mem_allChildren]
    constructor
    · rintro ⟨u,hu,h⟩
      rw [child_norm h,(ih u).mp hu]
    · intro hw
      have hne : w≠1 := by
        intro he
        rw [he,FreeGroup.norm_one] at hw
        omega
      obtain ⟨u,hu⟩ := parent_exists hne
      have hn := child_norm hu
      exact ⟨u,(ih u).mpr (by omega),hu⟩

def wordBall : ℕ → Finset FreeRankTwo
  | 0 => {1}
  | n+1 => wordBall n ∪ wordShell (n+1)

lemma mem_wordBall (n : ℕ) (w : FreeRankTwo) :
    w∈wordBall n ↔ w.norm≤n := by
  induction n with
  | zero => simp [wordBall,FreeGroup.norm_eq_zero]
  | succ n ih =>
    simp only [wordBall,Finset.mem_union,ih,mem_wordShell]
    omega

lemma wordShell_card_succ (n : ℕ) :
    (wordShell (n+1)).card=4*3^n := by
  induction n with
  | zero =>
    change (allChildren {1}).card=_
    simp [allChildren_card]
  | succ n ih =>
    change (allChildren (wordShell (n+1))).card=_
    rw [allChildren_card,ih]
    have h : (1:FreeRankTwo) ∉ wordShell (n+1) := by simp [mem_wordShell]
    rw [if_neg h,add_zero,pow_succ]
    ring

theorem actual_wordBall_card (n : ℕ) :
    (wordBall n).card=2*3^n-1 := by
  induction n with
  | zero => simp [wordBall]
  | succ n ih =>
    change (wordBall n ∪ wordShell (n+1)).card=_
    rw [Finset.card_union_of_disjoint,ih,wordShell_card_succ,pow_succ]
    · have : 0<3^n := by positivity
      omega
    · rw [Finset.disjoint_left]
      intro w hw hw'
      have h := (mem_wordBall n w).mp hw
      have h' := (mem_wordShell (n+1) w).mp hw'
      omega

lemma wordBall_nonempty (n : ℕ) : (wordBall n).Nonempty := ⟨1,(mem_wordBall n 1).mpr (by simp)⟩

lemma wordBall_mul (R n : ℕ) : wordBall R * wordBall n = wordBall (R+n) := by
  ext w
  rw [Finset.mem_mul,mem_wordBall]
  constructor
  · rintro ⟨u,hu,v,hv,rfl⟩
    have h := (mem_wordBall R u).mp hu
    have h' := (mem_wordBall n v).mp hv
    exact (FreeGroup.norm_mul_le _ _).trans (by omega)
  · intro hw
    let L := w.toWord
    refine ⟨FreeGroup.mk (L.take R),?_,FreeGroup.mk (L.drop R),?_,?_⟩
    · rw [mem_wordBall]
      exact (FreeGroup.norm_mk_le).trans (by simp)
    · rw [mem_wordBall]
      apply (FreeGroup.norm_mk_le).trans
      simp [L]
      change w.toWord.length≤R+n at hw
      omega
    · rw [FreeGroup.mul_mk,List.take_append_drop,FreeGroup.mk_toWord]

lemma wordBall_one_mem (w : FreeRankTwo) :
    w∈wordBall 1 ↔ w=1 ∨ ∃ a : Letter,w=letter a := by
  rw [mem_wordBall]
  constructor
  · intro h
    cases hw : w.toWord with
    | nil => exact Or.inl (toWord_eq_nil_iff.mp hw)
    | cons a l =>
      have h' : l.length=0 := by
        unfold FreeGroup.norm at h
        rw [hw] at h
        simp only [List.length_cons] at h
        omega
      have hl : l=[] := List.length_eq_zero_iff.mp h'
      exact Or.inr ⟨a,FreeGroup.toWord_injective (by rw [hw,hl,toWord_letter])⟩
  · rintro (rfl | ⟨a,rfl⟩)
    · simp
    · rw [norm_letter]

lemma closedNeighbors_eq (U : Finset FreeRankTwo) :
    closedNeighbors U = wordBall 1 * U := by
  ext w
  rw [mem_closedNeighbors,Finset.mem_mul]
  constructor
  · rintro (h | ⟨u,hu,a,rfl⟩)
    · exact ⟨1,(wordBall_one_mem 1).mpr (Or.inl rfl),w,h,one_mul _⟩
    · exact ⟨letter a,(wordBall_one_mem _).mpr (Or.inr ⟨a,rfl⟩),u,hu,rfl⟩
  · rintro ⟨a,ha,u,hu,rfl⟩
    rcases (wordBall_one_mem _).mp ha with rfl | ⟨a,rfl⟩
    · exact Or.inl (by simpa using hu)
    · exact Or.inr ⟨u,hu,a,rfl⟩

theorem actual_wordBall_expansion (R : ℕ) (U : Finset FreeRankTwo) (hU: U.Nonempty) :
    3^R*U.card+3^R-1≤(wordBall R*U).card := by
  induction R with
  | zero =>
    simp [wordBall]
  | succ R ih =>
    have hnon : (wordBall R*U).Nonempty := by
      obtain ⟨u,hu⟩ := hU
      exact ⟨u,Finset.mem_mul.mpr ⟨1,(mem_wordBall _ 1).mpr (by simp),u,hu,by simp⟩⟩
    have hstep := closedNeighbors_card (wordBall R*U) hnon
    rw [closedNeighbors_eq,← mul_assoc,wordBall_mul] at hstep
    rw [Nat.add_comm 1 R] at hstep
    have hpow : 0<3^R := by positivity
    rw [pow_succ,show 3^R*3*U.card = 3*(3^R*U.card) by ring]
    omega

lemma invMulSet_wordBall (R:ℕ) (U : Finset FreeRankTwo) :
    invMulSet (wordBall R) U = wordBall R * U := by
  ext w
  rw [mem_invMulSet,Finset.mem_mul]
  constructor
  · rintro ⟨s,hs,u,hu,rfl⟩
    exact ⟨s⁻¹,(mem_wordBall _ _).mpr (by rwa [norm_inv_eq,← mem_wordBall]),u,hu,rfl⟩
  · rintro ⟨s,hs,u,hu,rfl⟩
    exact ⟨s⁻¹,(mem_wordBall _ _).mpr (by rwa [norm_inv_eq,← mem_wordBall]),u,hu,by simp⟩

lemma actual_expansionRatio_ge (R : ℕ) (U : Finset FreeRankTwo) (hU: U.Nonempty) :
    (3:ℝ)^R≤expansionRatio (wordBall R) U := by
  have h := actual_wordBall_expansion R U hU
  have hpow : 0<3^R := by positivity
  have h' : 3^R*U.card≤(wordBall R*U).card := by omega
  rw [expansionRatio,invMulSet_wordBall,le_div_iff₀ (by exact_mod_cast hU.card_pos)]
  exact_mod_cast h'

lemma actual_wordBall_ratio (R n : ℕ) :
    expansionRatio (wordBall R) (wordBall n) = freeBallCard 3 (R+n) / freeBallCard 3 n := by
  rw [expansionRatio,invMulSet_wordBall,wordBall_mul,actual_wordBall_card,actual_wordBall_card,
    freeBallCard_three,freeBallCard_three]
  have h (i : ℕ) : 1≤2*3^i := by
    have : 0<3^i := by positivity
    omega
  simp only [Nat.cast_sub (h _),Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]

theorem actual_wordBall_expansion_inf (R : ℕ) :
    sInf {a : ℝ | ∃ U:Finset FreeRankTwo,U.Nonempty ∧ a=expansionRatio (wordBall R) U} = (3:ℝ)^R := by
  have hnon : ({a : ℝ | ∃ U:Finset FreeRankTwo,U.Nonempty ∧ a=expansionRatio (wordBall R) U}:Set ℝ).Nonempty :=
    ⟨_,wordBall 0,wordBall_nonempty 0,rfl⟩
  have hb : BddBelow ({a : ℝ | ∃ U:Finset FreeRankTwo,U.Nonempty ∧ a=expansionRatio (wordBall R) U}:Set ℝ) := by
    refine ⟨3^R,?_⟩
    rintro x ⟨U,hU,rfl⟩
    exact actual_expansionRatio_ge R U hU
  apply le_antisymm
  · apply ge_of_tendsto (tendsto_freeBallCard_ratio 3 R (by norm_num))
    apply Filter.Eventually.of_forall
    intro n
    rw [← actual_wordBall_ratio]
    exact csInf_le hb ⟨wordBall n,wordBall_nonempty n,rfl⟩
  · apply le_csInf hnon
    rintro x ⟨U,hU,rfl⟩
    exact actual_expansionRatio_ge R U hU

theorem actual_wordBall_overlap_sup (R : ℕ) :
    sSup {a : ℝ | ∃ U:Finset FreeRankTwo,U.Nonempty ∧ a=overlapRatio (wordBall R) U} = ((3:ℝ)^R)⁻¹ := by
  have hpos : 0<(3:ℝ)^R := by positivity
  have hopt : ∀ ε>0,∃ W:Finset FreeRankTwo,W.Nonempty ∧ expansionRatio (wordBall R) W ≤ 3^R+ε := by
    intro ε hε
    have ht := tendsto_freeBallCard_ratio 3 R (by norm_num)
    have he := (tendsto_order.mp ht).2 _ (show (3:ℝ)^R<3^R+ε by linarith)
    obtain ⟨n,hn⟩ := he.exists
    exact ⟨wordBall n,wordBall_nonempty n,by rw [actual_wordBall_ratio]; exact hn.le⟩
  have hr := overlap_eq_inv_expansion (wordBall_nonempty R) hpos (actual_expansionRatio_ge R) hopt
  have hs : BddAbove ({a : ℝ | ∃ U:Finset FreeRankTwo,U.Nonempty ∧ a=overlapRatio (wordBall R) U}:Set ℝ) := by
    refine ⟨(3^R:ℝ)⁻¹,?_⟩
    rintro x ⟨U,hU,rfl⟩
    exact hr.1 U hU
  have hn : ({a : ℝ | ∃ U:Finset FreeRankTwo,U.Nonempty ∧ a=overlapRatio (wordBall R) U}:Set ℝ).Nonempty :=
    ⟨_,wordBall 0,wordBall_nonempty 0,rfl⟩
  apply le_antisymm
  · apply csSup_le hn
    rintro x ⟨U,hU,rfl⟩
    exact hr.1 U hU
  · by_contra! h
    obtain ⟨V,hV,hV'⟩ := hr.2 ((((3:ℝ)^R)⁻¹-sSup {a : ℝ | ∃ U:Finset FreeRankTwo,U.Nonempty ∧ a=overlapRatio (wordBall R) U})/2) (by linarith)
    have hV'' := le_csSup hs (show overlapRatio (wordBall R) V ∈ {a:ℝ|∃ W:Finset FreeRankTwo,W.Nonempty ∧ a=overlapRatio (wordBall R) W} from ⟨V,hV,rfl⟩)
    linarith

end
end R407
