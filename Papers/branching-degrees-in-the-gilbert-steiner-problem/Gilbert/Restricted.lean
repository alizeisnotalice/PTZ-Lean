import Gilbert.Degree
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
variable {ι : Type*}

/-- If every mass is at most R times every other, the number of nonempty
dyadic shells is at most 1+ceil(log₂ R); floor/ceil endpoints are retained. -/
theorem shell_count_ratio (s : Finset ι) (m : ι → ℝ) (pos : ∀ i ∈ s, 0 < m i) {R : ℝ} (hR : 1≤R)
    (ratio : ∀ i ∈ s, ∀ j ∈ s, m i ≤ R*m j) :
    (s.image (fun i => shellLabel (m i))).card ≤ 1+⌈Real.logb 2 R⌉₊ := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨a,ha,hmin⟩ := s.exists_min_image m hs
    let Q : ℕ := ⌈Real.logb 2 R⌉₊
    have rpos : 0<R := by linarith
    have incl : s.image (fun i => shellLabel (m i)) ⊆ Finset.Icc (shellLabel (m a)) (shellLabel (m a)+(Q:ℤ)) := by
      intro w hw; obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
      apply Finset.mem_Icc.mpr
      refine ⟨Int.floor_le_floor (Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (pos _ ha) (hmin _ hi)),?_⟩
      have hstep := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (pos _ hi) (ratio _ hi _ ha)
      rw [Real.logb_mul rpos.ne' (pos a ha).ne'] at hstep
      have ceil := Nat.le_ceil (Real.logb 2 R)
      have hbound : Real.logb 2 (m i) ≤ Real.logb 2 (m a)+((Q:ℤ):ℝ) := by
        push_cast; change Real.logb 2 (m i) ≤ Real.logb 2 (m a)+(Q:ℝ)
        linarith
      have h := Int.floor_le_floor hbound
      rwa [Int.floor_add_intCast] at h
    have h := Finset.card_le_card incl
    rw [Int.card_Icc] at h
    change _ ≤ 1+Q
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

namespace Network
variable {d : ℕ} (G : Network d)
theorem outgoing_count_limits {p : ℝ} (hp : 1/2<p) (hp' : p<1) (hd : 0<d)
    (opt : G.IsOptimal p) (v : Space d) {H : ℕ} {R : ℝ} (hR : 1≤R)
    (restr : G.restricted v (some H) (some R)) :
    (((Finset.univ.filter fun j => G.tail j=v).card):ℝ) ≤
        (min (spacing d p) (min H (1+⌈Real.logb 2 R⌉₊)):ℕ)*oneClassCap d p := by
  classical
  let s := Finset.univ.filter (fun i => G.tail i=v)
  let f (j : Fin G.n) := classIndex d p (G.mass j)
  have inc : ∀ j ∈ s, G.tail j=v ∨ G.head j=v := fun _ hj => Or.inl (Finset.mem_filter.mp hj).2
  have upper := G.count_by_occupied v hp hp' hd opt s inc
  have K := blockK_pos hp
  have cap : 0≤oneClassCap d p := Real.rpow_nonneg (by positivity) _
  apply upper.trans (mul_le_mul_of_nonneg_right _ cap)
  exact_mod_cast (show (s.image f).card ≤ min (spacing d p) (min H (1+⌈Real.logb 2 R⌉₊)) by
    apply le_min
    · have L := spacing_pos d p
      have incl : s.image f ⊆ Finset.Icc (0:ℤ) ((spacing d p:ℤ)-1) := by
        intro y hy; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
        refine Finset.mem_Icc.mpr ⟨Int.emod_nonneg _ (by exact_mod_cast L.ne'),?_⟩
        change shellLabel (G.mass i) % (spacing d p:ℤ) ≤ _
        have := Int.emod_lt_of_pos (shellLabel (G.mass i)) (by exact_mod_cast L : (0:ℤ)<spacing d p)
        omega
      have Q := Finset.card_le_card incl
      rw [Int.card_Icc] at Q; omega
    · apply le_min
      · have h := restr.1 H (by simp)
        have h' : (s.image f).card ≤ (s.image G.mass).card := by
          change (s.image ((classIndex d p) ∘ G.mass)).card ≤ _
          rw [←Finset.image_image]; exact Finset.card_image_le
        exact h'.trans h
      · let k (j : Fin G.n) := shellLabel (G.mass j)
        have h := shell_count_ratio s G.mass (fun i _ => G.positive i) hR (fun i hi j hj =>
          restr.2 R (by simp) _ (Finset.mem_image_of_mem G.mass hi) _ (Finset.mem_image_of_mem G.mass hj))
        have h' : (s.image f).card ≤ (s.image k).card := by
          change (s.image ((fun z : ℤ => z%(spacing d p:ℤ)) ∘ k)).card ≤ _
          rw [←Finset.image_image]; exact Finset.card_image_le
        exact h'.trans h)
end Network
end GS
