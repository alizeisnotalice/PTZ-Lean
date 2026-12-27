import PlanarFourier.DyadicGrid
namespace PlanarFourier.OST
namespace Dyadic
open Set
noncomputable section

def ancestor (I:Dyadic):ℕ→Dyadic
  | 0 => I
  | n+1 => (ancestor I n).parent

@[simp] lemma ancestor_zero (I:Dyadic):I.ancestor 0=I:=rfl
@[simp] lemma ancestor_succ (I:Dyadic)(n:ℕ):I.ancestor (n+1)=(I.ancestor n).parent:=rfl
lemma ancestor_scale (I:Dyadic)(n:ℕ):(I.ancestor n).scale=I.scale+n:=by
  induction n with
  | zero => simp
  | succ n ih => rw [ancestor_succ,parent,ih];push_cast;ring
lemma subset_ancestor (I:Dyadic)(n:ℕ):I.cell⊆(I.ancestor n).cell:=by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih => exact ih.trans ((I.ancestor n).subset_parent)
lemma subset_of_nondisjoint_scale_le {I J:Dyadic}(h:I.scale≤J.scale)
    (hne:(I.cell∩J.cell).Nonempty):I.cell⊆J.cell:=by
  let n:ℕ:=(J.scale-I.scale).toNat
  have hn:(n:ℤ)=J.scale-I.scale:=Int.toNat_of_nonneg (sub_nonneg.mpr h)
  have hs:(I.ancestor n).scale=J.scale:=by rw [ancestor_scale,hn];ring
  have he:I.ancestor n=J:=by
    by_contra hh
    obtain ⟨x,hx,hy⟩:=hne
    exact Set.disjoint_left.mp (same_scale_disjoint hs hh) (subset_ancestor I n hx) hy
  simpa [he] using subset_ancestor I n
lemma nested_or_disjoint (I J:Dyadic):I.cell⊆J.cell∨J.cell⊆I.cell∨Disjoint I.cell J.cell:=by
  by_cases hd:Disjoint I.cell J.cell
  · exact Or.inr (Or.inr hd)
  · have hne:(I.cell∩J.cell).Nonempty:=by
      by_contra he
      apply hd
      exact Set.disjoint_left.mpr (fun x hx hy=>he ⟨x,hx,hy⟩)
    rcases le_total I.scale J.scale with h|h
    · exact Or.inl (subset_of_nondisjoint_scale_le h hne)
    · exact Or.inr (Or.inl (subset_of_nondisjoint_scale_le h (by simpa [inter_comm] using hne)))
lemma subset_bounds {I J:Dyadic}(h:I.cell⊆J.cell):J.lo≤I.lo∧I.hi≤J.hi:=by
  have hlo : I.lo∈I.cell:=⟨le_rfl,I.lo_lt_hi⟩
  refine ⟨(h hlo).1,?_⟩
  by_contra hh
  have hJ : J.hi<I.hi:=lt_of_not_ge hh
  have hmem:max I.lo J.hi∈I.cell:=⟨le_max_left _ _,max_lt I.lo_lt_hi hJ⟩
  exact (not_lt_of_ge (le_max_right _ _)) (h hmem).2
lemma len_le_of_subset {I J:Dyadic}(h:I.cell⊆J.cell):I.len≤J.len:=by
  have hb:=subset_bounds h
  rw [I.hi_eq_lo_add,J.hi_eq_lo_add] at hb
  linarith [hb.1,hb.2]
lemma scale_le_of_subset {I J:Dyadic}(h:I.cell⊆J.cell):I.scale≤J.scale:=by
  apply (zpow_le_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mp
  exact len_le_of_subset h
lemma cell_subset_of_bounds {I J:Dyadic}(hlo:J.lo≤I.lo)(hhi:I.hi≤J.hi):I.cell⊆J.cell:=
  fun _ h=>⟨hlo.trans h.1,h.2.trans_le hhi⟩

end
end Dyadic
end PlanarFourier.OST
