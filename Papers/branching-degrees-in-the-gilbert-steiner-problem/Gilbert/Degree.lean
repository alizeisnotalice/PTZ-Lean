import Gilbert.Dyadic
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS
def classIndex (d : ℕ) (p m : ℝ) : ℤ := shellLabel m % (spacing d p:ℤ)
def oneClassCap (d : ℕ) (p : ℝ) := (2*blockK p*d)^(1/(2*(1-p)))

namespace Network
variable {d : ℕ} (G : Network d)

lemma two_angle (v : Space d) {p : ℝ} (hp : 1/2<p) (hp' : p<1) (opt : G.IsOptimal p)
    {i j : Fin G.n} (hi : G.tail i=v ∨ G.head i=v) (hj : G.tail j=v ∨ G.head j=v) (hne : i≠j) :
    ⟪G.outward v i,G.outward v j⟫ ≤ p*(G.mass j/G.mass i)^(1-p) := by
  apply weighted_pair_angle _ _ (G.outward_unit v i hi) (G.outward_unit v j hj)
    (G.positive i) (G.positive j) hp hp'
  simpa only [Finset.sum_insert (Finset.notMem_singleton.mpr hne),Finset.sum_singleton] using
    G.split_unsigned p (by linarith) opt v {i,j}

theorem card_per_class (v : Space d) {p : ℝ} (hp : 1/2<p) (hp' : p<1) (hd : 0<d)
    (opt : G.IsOptimal p) (s : Finset (Fin G.n)) (incident : ∀ i ∈ s,G.tail i=v ∨ G.head i=v)
    (c : ℤ) (same : ∀ i ∈ s,classIndex d p (G.mass i)=c) : (s.card:ℝ) ≤ oneClassCap d p := by
  classical
  let key (i : Fin G.n) := shellLabel (G.mass i)
  apply separated_class_card s (s.image key) key shellScale (fun i hi => Finset.mem_image_of_mem _ hi)
    (G.outward v) G.mass (fun i hi => G.outward_unit v i (incident i hi)) hp hp' hd
    (fun r _ => Real.rpow_pos_of_pos (by norm_num) _) (fun i _ => shell_bounds (G.positive i))
    (fun t _ => G.split_unsigned p (by linarith) opt v t)
  have ordered (i : Fin G.n) (hi : i ∈ s) (j : Fin G.n) (hj : j ∈ s) (H : key i<key j) :
      ⟪G.outward v j,G.outward v i⟫ ≤ 1/(2*(d:ℝ)) := by
    have hne : j≠i := by rintro rfl; exact lt_irrefl _ H
    have gap := residue_gap H ((same i hi).trans (same j hj).symm)
    have ratio := scale_ratio (G.positive i) (G.positive j) gap
    exact ((G.two_angle v hp hp' opt (incident j hj) (incident i hi) hne).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (div_nonneg (G.positive i).le (G.positive j).le) ratio (by linarith)) (by linarith))).trans
      (spacing_angle hp hp' hd)
  intro i hi j hj hne
  rcases lt_or_gt_of_ne hne with h|h
  · rw [real_inner_comm]; exact ordered _ hi _ hj h
  · exact ordered _ hj _ hi h

/-- Arbitrary family of incident edges of a truly optimal finite network, with
exact multiplicative dependence on the number of **occupied** residue classes. -/
theorem count_by_occupied (v : Space d) {p : ℝ} (hp : 1/2<p) (hp' : p<1) (hd : 0<d)
    (opt : G.IsOptimal p) (s : Finset (Fin G.n)) (incident : ∀ i ∈ s,G.tail i=v ∨ G.head i=v) :
    (s.card:ℝ) ≤ ((s.image (fun i => classIndex d p (G.mass i))).card:ℝ) * oneClassCap d p := by
  classical
  let f (i : Fin G.n) := classIndex d p (G.mass i)
  let C := s.image f
  have counts := Finset.card_eq_sum_card_fiberwise (s:=s) (t:=C) (f:=f) (fun i hi => Finset.mem_image_of_mem _ hi)
  have castcounts : (s.card:ℝ) = ∑ c ∈ C, ((s.filter fun i => f i=c).card:ℝ) := by exact_mod_cast counts
  rw [castcounts]
  have h := C.sum_le_card_nsmul (fun c => ((s.filter fun i => f i=c).card:ℝ))
    (oneClassCap d p) (fun c _ => G.card_per_class v hp hp' hd opt _ (fun i hi => incident i (Finset.mem_filter.mp hi).1) c
      (fun _ hi => (Finset.mem_filter.mp hi).2))
  simpa [C,f] using h

/-- Proposition 2.2, the full unrestricted all-vertex degree upper bound, not
merely stars, equal masses, or a relaxed vector-family theorem. -/
theorem degree_upper (v : Space d) {p : ℝ} (hp : 1/2<p) (hp' : p<1) (hd : 0<d)
    (opt : G.IsOptimal p) : (G.degree v:ℝ) ≤ spacing d p * oneClassCap d p := by
  classical
  let s := Finset.univ.filter (fun i => G.tail i=v ∨ G.head i=v)
  have cap := G.count_by_occupied v hp hp' hd opt s (fun _ hi => (Finset.mem_filter.mp hi).2)
  have K := blockK_pos hp
  have capNonneg : 0 ≤ oneClassCap d p := Real.rpow_nonneg (by positivity) _
  apply cap.trans (mul_le_mul_of_nonneg_right _ capNonneg)
  let L := spacing d p
  have hL : (0:ℤ)<L := by exact_mod_cast spacing_pos d p
  have incl : s.image (fun i => classIndex d p (G.mass i)) ⊆ Finset.Icc (0:ℤ) ((L:ℤ)-1) := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_Icc.mpr ⟨Int.emod_nonneg _ hL.ne', by
      have := Int.emod_lt_of_pos (shellLabel (G.mass i)) hL
      change shellLabel (G.mass i) % (L:ℤ) ≤ (L:ℤ)-1; omega⟩
  have ci := Finset.card_le_card incl
  rw [Int.card_Icc] at ci
  have hl : (((L:ℤ)-1+1-0).toNat) = L := by omega
  rw [hl] at ci
  exact_mod_cast ci
end Network
end GS
