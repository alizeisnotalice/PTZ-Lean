import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
namespace PlanarFourier.OST
open Set
open scoped Classical Topology
noncomputable section

/-- A literal half-open dyadic interval [2^scale index,2^scale(index+1)). -/
structure Dyadic where
  scale : ℤ
  index : ℤ
deriving DecidableEq

namespace Dyadic

def len (I:Dyadic):ℝ := (2:ℝ)^I.scale
def lo (I:Dyadic):ℝ := (I.index:ℝ)*I.len
def hi (I:Dyadic):ℝ := ((I.index:ℝ)+1)*I.len
def center (I:Dyadic):ℝ := I.lo+I.len/2
def cell (I:Dyadic):Set ℝ := Ico I.lo I.hi
def right (I:Dyadic):Bool := decide (I.index%2=1)
def parent (I:Dyadic):Dyadic := ⟨I.scale+1,I.index/2⟩
def leftChild (I:Dyadic):Dyadic := ⟨I.scale-1,2*I.index⟩
def rightChild (I:Dyadic):Dyadic := ⟨I.scale-1,2*I.index+1⟩
def reflect (I:Dyadic):Dyadic := ⟨I.scale,-I.index-1⟩
def dilate (I:Dyadic)(C:ℝ):Set ℝ := Ico (I.center-C*I.len/2) (I.center+C*I.len/2)
def closedDilate (I:Dyadic)(C:ℝ):Set ℝ := Icc (I.center-C*I.len/2) (I.center+C*I.len/2)
def translate (I:Dyadic)(k:ℤ):Dyadic := ⟨I.scale,I.index+k⟩
def bounded (I:Dyadic)(M:ℤ):Prop := -(2:ℝ)^M≤I.lo ∧ I.hi≤(2:ℝ)^M

@[simp] lemma len_pos (I:Dyadic):0<I.len:=by unfold len; positivity
@[simp] lemma len_ne_zero (I:Dyadic):I.len≠0:=I.len_pos.ne'
lemma hi_eq_lo_add (I:Dyadic):I.hi=I.lo+I.len:=by simp [hi,lo];ring
lemma lo_lt_hi (I:Dyadic):I.lo<I.hi:=by rw [hi_eq_lo_add]; linarith [I.len_pos]
lemma center_eq_average (I:Dyadic):I.center=(I.lo+I.hi)/2:=by rw [hi_eq_lo_add];simp [center];ring
lemma cell_measurable (I:Dyadic):MeasurableSet I.cell:= measurableSet_Ico
lemma cell_nonempty (I:Dyadic):I.cell.Nonempty:=⟨I.lo,le_rfl,I.lo_lt_hi⟩
lemma len_parent (I:Dyadic):I.parent.len=2*I.len:=by
  simp only [parent,len]; rw [zpow_add₀ (by norm_num: (2:ℝ)≠0)];norm_num;ring
lemma len_leftChild (I:Dyadic):I.leftChild.len=I.len/2:=by
  simp only [leftChild,len];rw [sub_eq_add_neg,zpow_add₀ (by norm_num:(2:ℝ)≠0)];norm_num;ring
lemma len_rightChild (I:Dyadic):I.rightChild.len=I.len/2:=by
  simp only [rightChild,len];rw [sub_eq_add_neg,zpow_add₀ (by norm_num:(2:ℝ)≠0)];norm_num;ring
lemma lo_leftChild (I:Dyadic):I.leftChild.lo=I.lo:=by
  rw [lo, len_leftChild];simp [leftChild,lo];ring
lemma hi_rightChild (I:Dyadic):I.rightChild.hi=I.hi:=by
  rw [hi,len_rightChild];simp [rightChild,hi];ring
lemma hi_leftChild (I:Dyadic):I.leftChild.hi=I.center:=by
  rw [hi_eq_lo_add,lo_leftChild,len_leftChild];rfl
lemma lo_rightChild (I:Dyadic):I.rightChild.lo=I.center:=by
  rw [lo,len_rightChild];simp [rightChild,center,lo];ring
lemma leftChild_subset (I:Dyadic):I.leftChild.cell⊆I.cell:=by
  intro x hx
  change I.leftChild.lo≤x∧x<I.leftChild.hi at hx
  change I.lo≤x∧x<I.hi
  rw [lo_leftChild,hi_leftChild] at hx
  exact ⟨hx.1,hx.2.trans (by rw [hi_eq_lo_add];unfold center;linarith [I.len_pos])⟩
lemma rightChild_subset (I:Dyadic):I.rightChild.cell⊆I.cell:=by
  intro x hx
  change I.rightChild.lo≤x∧x<I.rightChild.hi at hx
  change I.lo≤x∧x<I.hi
  rw [lo_rightChild,hi_rightChild] at hx
  exact ⟨(show I.lo≤I.center by unfold center;linarith [I.len_pos]).trans hx.1,hx.2⟩
lemma cell_child_union (I:Dyadic):I.leftChild.cell∪I.rightChild.cell=I.cell:=by
  ext x
  change (I.leftChild.lo≤x∧x<I.leftChild.hi)∨(I.rightChild.lo≤x∧x<I.rightChild.hi) ↔ I.lo≤x∧x<I.hi
  rw [lo_leftChild,hi_leftChild,lo_rightChild,hi_rightChild]
  by_cases hx:x<I.center
  · have hh:I.center<I.hi:=by rw [hi_eq_lo_add];unfold center;linarith [I.len_pos]
    constructor
    · rintro (h|h); exact ⟨h.1,h.2.trans hh⟩;exact False.elim (not_le_of_gt hx h.1)
    · intro h;exact Or.inl ⟨h.1,hx⟩
  · have hh:I.lo≤I.center:=by unfold center;linarith [I.len_pos]
    constructor
    · rintro (h|h); exact False.elim (hx h.2);exact ⟨hh.trans h.1,h.2⟩
    · intro h;exact Or.inr ⟨le_of_not_gt hx,h.2⟩
lemma parent_lower (I:Dyadic):I.parent.lo = I.lo-(if I.right then I.len else 0):=by
  rw [lo,len_parent]
  simp only [parent,lo,right]
  have hm:=Int.emod_add_ediv I.index 2
  have h0:=Int.emod_nonneg I.index (by norm_num: (2:ℤ)≠0)
  have h2:=Int.emod_lt_of_pos I.index (by norm_num: (0:ℤ)<2)
  by_cases h:I.index%2=1
  · simp [h]
    have he:(2:ℝ)*(I.index/2:ℤ)=I.index-1:=by exact_mod_cast (show 2*(I.index/2)=I.index-1 by omega)
    calc
      (↑(I.index / 2):ℝ)*(2*I.len)=(2*↑(I.index/2:ℤ))*I.len:=by ring
      _=_:=by rw [he];ring
  · simp [h]
    have he:(2:ℝ)*(I.index/2:ℤ)=I.index:=by exact_mod_cast (show 2*(I.index/2)=I.index by omega)
    calc
      (↑(I.index / 2):ℝ)*(2*I.len)=(2*↑(I.index/2:ℤ))*I.len:=by ring
      _=_:=by rw [he]
lemma parent_upper (I:Dyadic):I.parent.hi = I.hi+(if I.right then 0 else I.len):=by
  rw [hi_eq_lo_add,parent_lower,len_parent,I.hi_eq_lo_add]
  cases h:I.right <;> simp [h] <;> ring
lemma subset_parent (I:Dyadic):I.cell⊆I.parent.cell:=by
  intro x hx
  change I.lo≤x∧x<I.hi at hx
  change I.parent.lo≤x∧x<I.parent.hi
  rw [parent_lower,parent_upper]
  cases h:I.right <;> simp [h] <;> constructor <;> linarith [hx.1,hx.2,I.len_pos]
lemma reflect_len (I:Dyadic):I.reflect.len=I.len:=rfl
lemma reflect_lo (I:Dyadic):I.reflect.lo = -I.hi:=by simp [reflect,lo,hi,len];ring
lemma reflect_hi (I:Dyadic):I.reflect.hi = -I.lo:=by simp [reflect,lo,hi,len]
lemma reflect_center (I:Dyadic):I.reflect.center = -I.center:=by
  rw [center_eq_average,reflect_lo,reflect_hi,center_eq_average];ring
lemma reflect_reflect (I:Dyadic):I.reflect.reflect=I:=by cases I; simp [reflect]
lemma translate_lo (I:Dyadic)(k:ℤ): (I.translate k).lo=I.lo+(k:ℝ)*I.len:=by simp [translate,lo,len];ring
lemma translate_hi (I:Dyadic)(k:ℤ): (I.translate k).hi=I.hi+(k:ℝ)*I.len:=by simp [translate,hi,len];ring
lemma translate_len (I:Dyadic)(k:ℤ): (I.translate k).len=I.len:=rfl
lemma same_scale_disjoint {I J:Dyadic}(hs:I.scale=J.scale)(hne:I≠J):Disjoint I.cell J.cell:=by
  have hlen:I.len=J.len:=by simp [len,hs]
  have hij:I.index≠J.index:=by intro h;apply hne;cases I;cases J; simp_all
  refine Set.disjoint_left.mpr ?_
  intro x hx hy
  change I.lo≤x∧x<I.hi at hx
  change J.lo≤x∧x<J.hi at hy
  by_cases h:I.index<J.index
  · have hab:(I.index:ℝ)+1≤(J.index:ℝ):=by exact_mod_cast (show I.index+1≤J.index by omega)
    have H:I.hi≤J.lo:=by unfold hi lo;rw [←hlen];exact mul_le_mul_of_nonneg_right hab I.len_pos.le
    linarith [hx.2,hy.1]
  · have hab:(J.index:ℝ)+1≤(I.index:ℝ):=by exact_mod_cast (show J.index+1≤I.index by omega)
    have H:J.hi≤I.lo:=by unfold hi lo;rw [←hlen];exact mul_le_mul_of_nonneg_right hab I.len_pos.le
    linarith [hy.2,hx.1]
lemma len_le_of_scale_le {I J:Dyadic}(h:I.scale≤J.scale):I.len≤J.len:=by
  unfold len
  exact (zpow_le_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).2 h

/-- The actual cell at a given scale containing the specified point. -/
def cellAt (k:ℤ)(x:ℝ):Dyadic := ⟨k,⌊x/(2:ℝ)^k⌋⟩
lemma mem_cellAt (k:ℤ)(x:ℝ):x∈(cellAt k x).cell:=by
  have hp:0<(2:ℝ)^k:=by positivity
  exact ⟨(le_div_iff₀ hp).mp (Int.floor_le _),(div_lt_iff₀ hp).mp (Int.lt_floor_add_one _)⟩
lemma cellAt_eq_of_mem {I:Dyadic}{x:ℝ}(hx:x∈I.cell):cellAt I.scale x=I:=by
  by_contra h
  exact Set.disjoint_left.mp (same_scale_disjoint (I:=cellAt I.scale x) (J:=I) rfl h) (mem_cellAt I.scale x) hx

end Dyadic
end
end PlanarFourier.OST
