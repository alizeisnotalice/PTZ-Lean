import Caloric.ActualAbsorbingCantor
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Literal finite grid-window counting in the deterministic anchor
lemma. The accepted onsets are arbitrary separated real locations,
not idealized equally-spaced cells. Draft. -/
noncomputable section
open scoped BigOperators
namespace Caloric.Actual
open Set Finset Real
local instance (p : Prop) : Decidable p := Classical.propDecidable p

/-- Exact elementary packing bound for a finite separated subset of
a real interval. A sorted enumeration gives the successive
increments; no grid approximation of window positions. -/
theorem real_separated_card_bound {S : Finset ℝ} {l r d : ℝ}
    (hd : 0<d) (hlr : l≤r) (hS : ∀x∈S,l≤x ∧ x≤r)
    (hgap : ∀x∈S,∀y∈S,x<y→d≤y-x) :
    (S.card:ℝ)≤(r-l)/d+1 := by
  by_cases h0 : S.card=0
  · rw [h0,Nat.cast_zero]
    positivity
  let k := S.card
  have hk : 0<k := Nat.pos_of_ne_zero h0
  let f := S.orderEmbOfFin (show S.card=k from rfl)
  have hmem (i : Fin k) : f i∈S := S.orderEmbOfFin_mem _ _
  let e0 : Fin k := ⟨0,hk⟩
  have hsteps : ∀ j : ℕ,∀ hj : j<k, f e0+(j:ℝ)*d≤f ⟨j,hj⟩ := by
    intro j
    induction j with
    | zero => intro hj; simp [e0]
    | succ j ih =>
      intro hj
      let hprev : j<k := Nat.lt_of_succ_lt hj
      have hprev' := ih hprev
      have hlt : f ⟨j,hprev⟩<f ⟨j+1,hj⟩ := f.strictMono (by exact Nat.lt_succ_self j)
      have h := hgap _ (hmem _) _ (hmem _) hlt
      push_cast
      linarith
  have hl := (hS _ (hmem e0)).1
  have hlast := hsteps (k-1) (by omega)
  have hr := (hS _ (hmem ⟨k-1,by omega⟩)).2
  have hh : ((k:ℝ)-1)*d≤r-l := by
    rw [Nat.cast_sub (by omega : 1≤k)] at hlast
    push_cast at hlast
    linarith
  have hb : (k:ℝ)-1≤(r-l)/d := (le_div_iff₀ hd).2 hh
  change (k:ℝ)≤_
  linarith

def closedGridInterval (a r : ℝ) (j : ℕ) : Set ℝ :=
  Icc (a+(j:ℝ)*r) (a+((j:ℝ)+1)*r)

def contaminatedCells (a r : ℝ) (B : ℕ) (onset : ℤ→ℝ) : Finset ℕ := by
  classical
  exact (range B).filter (fun j=>∃ k : ℤ,(closedGridInterval a r j∩Ioo (onset k) (onset k+r)).Nonempty)

theorem contaminated_cell_onset_bounds {a r : ℝ} (hr : 0<r) {B : ℕ} {j : ℕ}
    (hj : j<B) {v : ℝ} (h : (closedGridInterval a r j∩Ioo v (v+r)).Nonempty) :
    a-r≤v ∧ v≤a+(B:ℝ)*r ∧
      v-r≤a+(j:ℝ)*r ∧ a+(j:ℝ)*r≤v+r := by
  obtain ⟨w,hGrid,hWin⟩ := h
  have hG1 : a+(j:ℝ)*r≤w := hGrid.1
  have hG2 : w≤a+((j:ℝ)+1)*r := hGrid.2
  have hW1 : v<w := hWin.1
  have hW2 : w<v+r := hWin.2
  have hjR : (j:ℝ)+1≤B := by exact_mod_cast Nat.succ_le_of_lt hj
  have hh := mul_le_mul_of_nonneg_right hjR hr.le
  refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [mul_nonneg (by positivity : 0≤(j:ℝ)) hr.le]

/-- For a single window, no more than three closed grid cells meet
its open interior. This is the conservative bound in the manuscript. -/
theorem one_window_three_cells {a r : ℝ} (hr : 0<r) (B : ℕ) (v : ℝ) :
    ((range B).filter (fun j=> (closedGridInterval a r j∩Ioo v (v+r)).Nonempty)).card≤3 := by
  classical
  let S := (range B).filter (fun j=> (closedGridInterval a r j∩Ioo v (v+r)).Nonempty)
  let e (j : ℕ) : ℝ := a+(j:ℝ)*r
  have he : Function.Injective e := by
    intro i j h
    unfold e at h
    have he' : (i:ℝ)*r=(j:ℝ)*r := add_left_cancel h
    have h' : (i:ℝ)=(j:ℝ) := mul_right_cancel₀ hr.ne' he'
    exact_mod_cast h'
  have hcard : (S.image e).card=S.card := card_image_of_injective _ he
  have hS (x : ℝ) (hx : x∈S.image e) : v-r≤x ∧ x≤v+r := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have h := mem_filter.mp hj
    exact (contaminated_cell_onset_bounds hr (mem_range.mp h.1) h.2).2.2
  have hgap (x : ℝ) (hx : x∈S.image e) (y : ℝ) (hy : y∈S.image e) (hxy : x<y) :
      r≤y-x := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have hij : i<j := by
      by_contra! h
      have hh := mul_le_mul_of_nonneg_right (show (j:ℝ) ≤ (i:ℝ) from by exact_mod_cast h) hr.le
      unfold e at hxy
      linarith
    have hh : (i:ℝ)+1≤j := by exact_mod_cast Nat.succ_le_of_lt hij
    unfold e
    nlinarith [mul_le_mul_of_nonneg_right hh hr.le]
  have h := real_separated_card_bound hr (by linarith : v-r≤v+r) hS hgap
  rw [hcard] at h
  have hh : ((v+r)-(v-r))/r+1=3 := by field_simp [hr.ne'] <;> ring
  rw [hh] at h
  exact_mod_cast h

/-- Every contaminated cell chooses one actually overlapping window.
The selected onset positions are themselves separated; combining
the two exact counts gives 3(B/P+2), valid for arbitrary phases. -/
theorem contaminatedCells_bound {a r P : ℝ} (hr : 0<r) (hP1 : 1≤P)
    (B : ℕ) (onset : ℤ→ℝ)
    (hsep : ∀ i j : ℤ,i<j→P*r≤onset j-onset i) :
    ((contaminatedCells a r B onset).card:ℝ)≤3*((B:ℝ)/P+2) := by
  classical
  have hP : 0<P := zero_lt_one.trans_le hP1
  let S := contaminatedCells a r B onset
  have hW (j : ℕ) (hj : j∈S) :
      ∃ k : ℤ,(closedGridInterval a r j∩Ioo (onset k) (onset k+r)).Nonempty := by
    exact (mem_filter.mp hj).2
  let f (j : ℕ) : ℤ := if hj:j∈S then (hW j hj).choose else 0
  have hf (j : ℕ) (hj : j∈S) :
      (closedGridInterval a r j∩Ioo (onset (f j)) (onset (f j)+r)).Nonempty := by
    simpa [f,hj] using (hW j hj).choose_spec
  let J := S.image f
  have hcard : S.card≤3*J.card := by
    apply card_le_mul_card_image S 3
    intro i hi
    apply (card_le_card (t:=(range B).filter (fun j=>
      (closedGridInterval a r j∩Ioo (onset i) (onset i+r)).Nonempty)) _).trans
      (one_window_three_cells hr B (onset i))
    intro j hj
    obtain ⟨hjS,hji⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨(mem_filter.mp hjS).1,by simpa [hji] using hf j hjS⟩
  have hinj : Function.Injective onset := by
    intro i j he
    by_contra hn
    rcases lt_or_gt_of_ne hn with h|h
    · have hh := hsep i j h
      rw [he,sub_self] at hh
      exact (mul_pos hP hr).not_ge hh
    · have hh := hsep j i h
      rw [he,sub_self] at hh
      exact (mul_pos hP hr).not_ge hh
  have hJ : (J.image onset).card=J.card := card_image_of_injective _ hinj
  have hBounds (x : ℝ) (hx : x∈J.image onset) :
      a-r≤x ∧ x≤a+(B:ℝ)*r := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have hh := contaminated_cell_onset_bounds hr (mem_range.mp (mem_filter.mp hj).1) (hf j hj)
    exact ⟨hh.1,hh.2.1⟩
  have hJG (x : ℝ) (hx : x∈J.image onset) (y : ℝ) (hy : y∈J.image onset) (hxy : x<y) :
      P*r≤y-x := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have hij : i<j := by
      by_contra! hh
      rcases eq_or_lt_of_le hh with he|he
      · subst j; exact lt_irrefl _ hxy
      · linarith [hsep j i he,mul_pos hP hr]
    exact hsep i j hij
  have h := real_separated_card_bound (mul_pos hP hr)
    (by nlinarith [mul_nonneg (show 0≤(B:ℝ) by positivity) hr.le]) hBounds hJG
  rw [hJ] at h
  have hh : (a+(B:ℝ)*r-(a-r))/(P*r)+1≤(B:ℝ)/P+2 := by
    have he : (a+(B:ℝ)*r-(a-r))/(P*r)+1=((B:ℝ)+1)/P+1 := by field_simp [hr.ne',hP.ne'] <;> ring
    rw [he]
    have hh := (div_le_iff₀ hP).mpr (show 1≤1*P by simpa using hP1)
    rw [add_div]
    linarith
  have hcard' : (S.card:ℝ)≤3*(J.card:ℝ) := by exact_mod_cast hcard
  nlinarith

end Caloric.Actual
