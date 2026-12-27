import PlanarFourier.OSTFullMaximal
import PlanarFourier.OSTTreeFinite
import PlanarFourier.OSTDensityGeometry
import PlanarFourier.OSTTimeWeightIntegral
namespace PlanarFourier.OST
open Set Finset MeasureTheory Real Metric
open scoped Classical ENNReal BigOperators
noncomputable section

def noTileFive {ρ:TreeClass}(A:Finset (MultiTile ρ))(J:Dyadic):Prop:=
  ∀ P∈A,¬P.time.cell⊆J.dilate 5

lemma parent_leftChild_eq (I:Dyadic):I.leftChild.parent=I:=by
  cases I with | mk k i => apply Dyadic.ext <;> simp [Dyadic.leftChild,Dyadic.parent] <;> omega
lemma parent_rightChild_eq (I:Dyadic):I.rightChild.parent=I:=by
  cases I with | mk k i => apply Dyadic.ext <;> simp [Dyadic.rightChild,Dyadic.parent] <;> omega

lemma five_dilate_subset_parent (I:Dyadic):I.dilate 5⊆I.parent.dilate 5:=by
  have hb:=Dyadic.subset_bounds (Dyadic.subset_parent I)
  rw [I.hi_eq_lo_add,I.parent.hi_eq_lo_add,I.len_parent] at hb
  apply ico_subset_of_bounds
  all_goals
    unfold Dyadic.center
    rw [I.len_parent]
    linarith [hb.1,hb.2,I.len_pos]

lemma noTileFive_bottom {ρ:TreeClass}(A:Finset (MultiTile ρ))(I:Dyadic)
    (hscale:∀ P∈A,I.scale+3≤P.time.scale):noTileFive A I:=by
  intro P hP hsub
  have hlen:8*I.len≤P.time.len:=by
    have h := (zpow_le_zpow_iff_right₀ (by norm_num:(1:ℝ)<2)).mpr (hscale P hP)
    rw [zpow_add₀ (by norm_num:(2:ℝ)≠0)] at h
    norm_num at h
    unfold Dyadic.len;linarith
  have hbound:=ico_subset_bounds P.time.lo_lt_hi hsub
  unfold Dyadic.dilate at hbound
  rw [P.time.hi_eq_lo_add] at hbound
  linarith [hbound.1,hbound.2,I.len_pos]

/-- Finite true stopping partition. Each dyadic leaf has no actual
selected tile in its 5-dilate, but its parent has one. This will
give the good point witness from any actual tile that meets the
full maximal good set. -/
theorem exists_five_partition {ρ:TreeClass}(A:Finset (MultiTile ρ))(I:Dyadic)(D:ℕ)
    (hbottom:∀ P∈A,I.scale-(D:ℤ)+3≤P.time.scale)
    (hparent:¬noTileFive A I.parent):
    ∃ R:Finset Dyadic,(R:Set Dyadic).PairwiseDisjoint Dyadic.cell ∧
      (⋃ J∈R,J.cell)=I.cell ∧
      (∀ J∈R,J.cell⊆I.cell ∧ noTileFive A J ∧ ¬noTileFive A J.parent) := by
  classical
  induction D generalizing I with
  | zero =>
    have hb:noTileFive A I:=noTileFive_bottom A I (fun P hP=>by have h:=hbottom P hP;push_cast at h;omega)
    exact ⟨{I},by simp,by simp,by intro J hJ;have he:=mem_singleton.mp hJ;subst J;exact ⟨Subset.rfl,hb,hparent⟩⟩
  | succ D ih =>
    by_cases hI:noTileFive A I
    · exact ⟨{I},by simp,by simp,by intro J hJ;have he:=mem_singleton.mp hJ;subst J;exact ⟨Subset.rfl,hI,hparent⟩⟩
    · have hL:∀ P∈A,I.leftChild.scale-(D:ℤ)+3≤P.time.scale:=by intro P hP;have h:=hbottom P hP;change I.scale-1-(D:ℤ)+3≤P.time.scale;push_cast at h;omega
      have hR:∀ P∈A,I.rightChild.scale-(D:ℤ)+3≤P.time.scale:=by intro P hP;have h:=hbottom P hP;change I.scale-1-(D:ℤ)+3≤P.time.scale;push_cast at h;omega
      obtain ⟨L,hLD,hLC,hL'⟩:=ih I.leftChild hL (by rw [parent_leftChild_eq];exact hI)
      obtain ⟨R,hRD,hRC,hR'⟩:=ih I.rightChild hR (by rw [parent_rightChild_eq];exact hI)
      have hChild:Disjoint I.leftChild.cell I.rightChild.cell:=by
        apply Set.disjoint_left.mpr
        intro x hx hy
        change I.leftChild.lo≤x∧x<I.leftChild.hi at hx
        change I.rightChild.lo≤x∧x<I.rightChild.hi at hy
        rw [I.hi_leftChild] at hx
        rw [I.lo_rightChild] at hy
        exact not_lt_of_ge hy.1 hx.2
      have hLR:∀ J∈L,∀ K∈R,Disjoint J.cell K.cell:=by
        intro J hJ K hK
        exact hChild.mono ((hL' J hJ).1) ((hR' K hK).1)
      refine ⟨L∪R,?_,?_,?_⟩
      · intro J hJ K hK hne
        rcases mem_union.mp hJ with hJ|hJ <;> rcases mem_union.mp hK with hK|hK
        · exact hLD hJ hK hne
        · exact hLR J hJ K hK
        · exact (hLR K hK J hJ).symm
        · exact hRD hJ hK hne
      · have hu:(⋃ J∈L∪R,J.cell)=(⋃ J∈L,J.cell)∪(⋃ J∈R,J.cell):=by
          ext x
          constructor
          · intro hx
            obtain ⟨J,hJ,hx⟩:=mem_iUnion₂.mp hx
            rcases Finset.mem_union.mp hJ with h|h
            · exact Or.inl (mem_iUnion₂.mpr ⟨J,h,hx⟩)
            · exact Or.inr (mem_iUnion₂.mpr ⟨J,h,hx⟩)
          · intro hx
            rcases hx with hx|hx
            · obtain ⟨J,hJ,hx⟩:=mem_iUnion₂.mp hx
              exact mem_iUnion₂.mpr ⟨J,Finset.mem_union.mpr (Or.inl hJ),hx⟩
            · obtain ⟨J,hJ,hx⟩:=mem_iUnion₂.mp hx
              exact mem_iUnion₂.mpr ⟨J,Finset.mem_union.mpr (Or.inr hJ),hx⟩
        rw [hu,hLC,hRC,I.cell_child_union]
      · intro J hJ
        rcases mem_union.mp hJ with hJ|hJ
        · exact ⟨((hL' J hJ).1).trans (I.leftChild_subset),(hL' J hJ).2⟩
        · exact ⟨((hR' J hJ).1).trans (I.rightChild_subset),(hR' J hJ).2⟩

/-- A parent-failure witness supplies an actual good point within
a fixed multiple of J, giving local L¹ bounds for averages. -/
theorem five_partition_cell_mass {ρ:TreeClass}{A:Finset (MultiTile ρ)}{J:Dyadic}
    {F:Set ℝ}{lam:ℝ}(hlam:0<lam)(hGood:∀ P∈A,¬P.time.cell⊆fullMaxBad F lam)
    (hparent:¬noTileFive A J.parent):
    volume (F∩J.cell)≤ENNReal.ofReal (12*lam*J.len):=by
  unfold noTileFive at hparent
  push_neg at hparent
  obtain ⟨P,hP,hsub⟩:=hparent
  have hgood:=hGood P hP
  obtain ⟨x,hx,hxgood⟩:=not_subset.mp hgood
  have hx':x∈J.parent.dilate 5:=hsub hx
  have hcenter:|J.center-J.parent.center|≤J.len/2:=by
    have hb:=Dyadic.subset_bounds (Dyadic.subset_parent J)
    rw [J.hi_eq_lo_add,J.parent.hi_eq_lo_add,J.len_parent] at hb
    unfold Dyadic.center
    rw [J.len_parent,abs_le]
    constructor <;> linarith [hb.1,hb.2]
  have hxd:|x-J.parent.center|≤5*J.len:=by
    change J.parent.center-5*J.parent.len/2≤x∧x<J.parent.center+5*J.parent.len/2 at hx'
    rw [J.len_parent] at hx'
    rw [abs_le]
    constructor <;> linarith [hx'.1,hx'.2]
  have hxJ:x∈closedBall J.center (6*J.len):=by
    change |x-J.center|≤6*J.len
    have hh:=abs_add (x-J.parent.center) (J.parent.center-J.center)
    rw [show x-J.parent.center+(J.parent.center-J.center)=x-J.center by ring,abs_sub_comm J.parent.center J.center] at hh
    linarith [hxd,hcenter,J.len_pos]
  have hbound:=good_closedBall_bound hlam (mul_pos (by norm_num) J.len_pos) hxJ hxgood
  have hsubJ:J.cell⊆closedBall J.center (6*J.len):=by
    intro z hz
    change |z-J.center|≤6*J.len
    change J.lo≤z∧z<J.hi at hz
    rw [J.hi_eq_lo_add] at hz
    unfold Dyadic.center
    rw [abs_le]
    constructor <;> linarith [hz.1,hz.2,J.len_pos]
  exact (measure_mono (inter_subset_inter_right _ hsubJ)).trans (hbound.trans_eq (by congr 1;ring))

/-- If the time scale of the packet is no bigger than a no-tile
cell, its own time center is at least one cell length away from
every point of that cell. -/
theorem noTileFive_far {ρ:TreeClass}{A:Finset (MultiTile ρ)}{P:MultiTile ρ}{J:Dyadic}
    (hP:P∈A)(hJ:noTileFive A J)(hsize:P.time.len≤J.len){y:ℝ}(hy:y∈J.cell):
    J.len≤|y-P.time.center|:=by
  by_contra! hn
  have hy':|y-J.center|≤J.len/2:=by
    change J.lo≤y∧y<J.hi at hy
    rw [J.hi_eq_lo_add] at hy
    unfold Dyadic.center
    rw [abs_le]
    constructor <;> linarith [hy.1,hy.2]
  have hcenter:|P.time.center-J.center|≤3*J.len/2:=by
    have hh:=abs_add (P.time.center-y) (y-J.center)
    rw [show P.time.center-y+(y-J.center)=P.time.center-J.center by ring,abs_sub_comm P.time.center y] at hh
    linarith
  apply hJ P hP
  intro x hx
  have hx':|x-P.time.center|≤P.time.len/2:=by
    change P.time.lo≤x∧x<P.time.hi at hx
    rw [P.time.hi_eq_lo_add] at hx
    unfold Dyadic.center
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2]
  have hh:=abs_add (x-P.time.center) (P.time.center-J.center)
  rw [show x-P.time.center+(P.time.center-J.center)=x-J.center by ring] at hh
  have hfinal:|x-J.center|<5*J.len/2:=by linarith [hx',hcenter,hsize,J.len_pos]
  exact ⟨by linarith [(abs_lt.mp hfinal).1],by linarith [(abs_lt.mp hfinal).2]⟩

end
end PlanarFourier.OST
