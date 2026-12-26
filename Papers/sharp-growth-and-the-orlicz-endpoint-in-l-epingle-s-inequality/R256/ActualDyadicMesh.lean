import R256.ActualGaussianBlocks

namespace R256.Actual
open Set MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal BigOperators

def meshSpan (N a b : ℕ) : Finset (Fin N) :=
  Finset.univ.filter (fun i => a ≤ i.val ∧ i.val < b)

@[simp] theorem mem_meshSpan {N a b : ℕ} {i : Fin N} :
    i ∈ meshSpan N a b ↔ a ≤ i.val ∧ i.val < b := by simp [meshSpan]

theorem meshSpan_card {N a b : ℕ} (hb : b ≤ N) : (meshSpan N a b).card = b-a := by
  have h : (meshSpan N a b).map Fin.valEmbedding = Finset.Ico a b := by
    ext j
    rw [Finset.mem_map, Finset.mem_Ico]
    constructor
    · rintro ⟨i,hi,rfl⟩
      exact mem_meshSpan.mp hi
    · intro hj
      exact ⟨⟨j,hj.2.trans_le hb⟩,mem_meshSpan.mpr hj,rfl⟩
  rw [← Nat.card_Ico, ← h, Finset.card_map]

def dyadStart (i k : ℕ) : ℕ := i / 2^k * 2^k
def dyadEnd (i k : ℕ) : ℕ := dyadStart i k + 2^k
def dyadBlock (J : ℕ) (i : Fin (2^J)) (k : ℕ) : Finset (Fin (2^J)) :=
  meshSpan (2^J) (dyadStart i.val k) (dyadEnd i.val k)

theorem dyad_start_le (i k : ℕ) : dyadStart i k ≤ i :=
  Nat.div_mul_le_self _ _

theorem lt_dyad_end (i k : ℕ) : i < dyadEnd i k := by
  unfold dyadEnd dyadStart
  have h := Nat.div_add_mod i (2^k)
  have h2 := Nat.mod_lt i (show 0 < (2:ℕ)^k by positivity)
  rw [mul_comm] at h
  omega

theorem dyad_end_le {J k i : ℕ} (hk : k ≤ J) (hi : i < 2^J) : dyadEnd i k ≤ 2^J := by
  unfold dyadEnd dyadStart
  have hpow : 2^J = 2^(J-k) * 2^k := (Nat.pow_sub_mul_pow 2 hk).symm
  have hq := (Nat.div_lt_iff_lt_mul (show 0 < (2:ℕ)^k by positivity)).mpr
    (show i < 2^(J-k)*2^k by rwa [← hpow])
  rw [← Nat.succ_mul, hpow]
  exact Nat.mul_le_mul_right (2^k) (Nat.succ_le_of_lt hq)

theorem dyad_card (J : ℕ) (i : Fin (2^J)) {k : ℕ} (hk : k ≤ J) :
    (dyadBlock J i k).card = 2^k := by
  rw [dyadBlock, meshSpan_card (dyad_end_le hk i.isLt),dyadEnd,Nat.add_sub_cancel_left]

theorem dyad_contains (J : ℕ) (i : Fin (2^J)) (k : ℕ) :
    i ∈ dyadBlock J i k := mem_meshSpan.mpr ⟨dyad_start_le ..,lt_dyad_end ..⟩

theorem dyad_mem_iff_div (J : ℕ) (i j : Fin (2^J)) (k : ℕ) :
    j ∈ dyadBlock J i k ↔ j.val / 2^k = i.val / 2^k := by
  rw [dyadBlock,mem_meshSpan]
  change (i.val / 2^k * 2^k ≤ j.val ∧ j.val < i.val / 2^k * 2^k + 2^k) ↔ _
  rw [← Nat.succ_mul, Nat.succ_eq_add_one]
  constructor
  · exact fun h => Nat.div_eq_of_lt_le h.1 h.2
  · intro h
    rw [← h]
    exact ⟨Nat.div_mul_le_self ..,
      (Nat.div_lt_iff_lt_mul (show 0 < (2:ℕ)^k by positivity)).mp (Nat.lt_succ_self _)⟩

theorem dyad_mem_transfer (J : ℕ) (i j : Fin (2^J)) {k l : ℕ} (hkl : k ≤ l)
    (hj : j ∈ dyadBlock J i k) : j ∈ dyadBlock J i l := by
  rw [dyad_mem_iff_div] at hj ⊢
  have hpow : (2:ℕ)^l = 2^k * 2^(l-k) := by rw [mul_comm, Nat.pow_sub_mul_pow 2 hkl]
  rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hj]

theorem dyad_mono (J : ℕ) (i : Fin (2^J)) : Monotone (dyadBlock J i) :=
  fun _ _ hkl j hj => dyad_mem_transfer J i j hkl hj

theorem dyad_same_of_mem (J : ℕ) (i j : Fin (2^J)) (k : ℕ)
    (hj : j ∈ dyadBlock J i k) : dyadBlock J j k = dyadBlock J i k := by
  ext z
  rw [dyad_mem_iff_div,dyad_mem_iff_div, (dyad_mem_iff_div J i j k).mp hj]

theorem dyad_laminar (J : ℕ) (i j : Fin (2^J)) {k l : ℕ} (hkl : k ≤ l) :
    Disjoint (dyadBlock J i k) (dyadBlock J j l) ∨ dyadBlock J i k ⊆ dyadBlock J j l := by
  by_cases h : Disjoint (dyadBlock J i k) (dyadBlock J j l)
  · exact Or.inl h
  · push_neg at h
    rw [Finset.disjoint_left] at h
    push_neg at h
    obtain ⟨z,hzi,hzj⟩ := h
    have hzi' := dyad_mem_transfer J i z hkl hzi
    apply Or.inr
    rw [← dyad_same_of_mem J j z l hzj, dyad_same_of_mem J i z l hzi']
    exact dyad_mono J i hkl

def siblingBlock (J : ℕ) (i : Fin (2^J)) (k : ℕ) : Finset (Fin (2^J)) :=
  dyadBlock J i (k+1) \ dyadBlock J i k

theorem sibling_card (J : ℕ) (i : Fin (2^J)) {k : ℕ} (hk : k + 1 ≤ J) :
    (siblingBlock J i k).card = 2^k := by
  rw [siblingBlock, Finset.card_sdiff (dyad_mono J i (Nat.le_succ k)),
      dyad_card J i hk,dyad_card J i (Nat.le_of_succ_le hk),pow_succ]
  omega

theorem siblings_disjoint (J : ℕ) (i : Fin (2^J)) :
    Pairwise fun k l => Disjoint (siblingBlock J i k) (siblingBlock J i l) := by
  intro k l hkl
  rcases lt_or_gt_of_ne hkl with h | h
  · apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact (Finset.mem_sdiff.mp hz').2
      (dyad_mono J i (Nat.succ_le_of_lt h) (Finset.mem_sdiff.mp hz).1)
  · apply Finset.disjoint_left.mpr
    intro z hz hz'
    exact (Finset.mem_sdiff.mp hz).2
      (dyad_mono J i (Nat.succ_le_of_lt h) (Finset.mem_sdiff.mp hz').1)

theorem meshSpan_increment (N a b : ℕ) (x : GSpace N) (hab : a ≤ b) :
    gPartial N b x - gPartial N a x = ∑ i ∈ meshSpan N a b, x i := by
  unfold gPartial meshSpan
  rw [← Finset.sum_sub_distrib,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hia : i.val < a
  · have hib : i.val < b := hia.trans_le hab
    simp [hia,hib,not_le_of_gt hia]
  · by_cases hib : i.val < b
    · simp [hia,hib,not_lt.mp hia]
    · simp [hia,hib]

end R256.Actual
