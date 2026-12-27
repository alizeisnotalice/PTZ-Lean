import PlanarFourier.OSTGoodPartition
namespace PlanarFourier.OST
open Set Finset MeasureTheory Real
open scoped Classical ENNReal BigOperators
noncomputable section

lemma Dyadic.translate_center (I:Dyadic)(j:ℤ):(I.translate j).center=I.center+(j:ℝ)*I.len:=by
  unfold Dyadic.center
  rw [Dyadic.translate_lo,Dyadic.translate_len]
  ring
lemma threeRoot_cover (I:Dyadic):
    ((I.translate (-1)).cell∪I.cell)∪(I.translate 1).cell=I.dilate 3:=by
  ext x
  unfold Dyadic.cell Dyadic.dilate
  rw [Dyadic.translate_lo,Dyadic.translate_hi,Dyadic.translate_lo,Dyadic.translate_hi]
  rw [I.hi_eq_lo_add]
  norm_num
  unfold Dyadic.center
  constructor
  · rintro ((h|h)|h)<;>constructor<;>linarith [h.1,h.2,I.len_pos]
  · intro h
    by_cases ha:x<I.lo
    · exact Or.inl (Or.inl ⟨by linarith [h.1,I.len_pos],by linarith⟩)
    · by_cases hb:x<I.lo+I.len
      · exact Or.inl (Or.inr ⟨le_of_not_gt ha,hb⟩)
      · exact Or.inr ⟨by linarith [le_of_not_gt hb],by linarith [h.2,I.len_pos]⟩

lemma threeRoot_distinct (I:Dyadic){j k:ℤ}(h:j≠k):I.translate j≠I.translate k:=by
  intro he
  have h' := congrArg Dyadic.index he
  change I.index+j=I.index+k at h'
  exact h (by omega)
lemma threeRoot_disjoint (I:Dyadic){j k:ℤ}(h:j≠k):
    Disjoint (I.translate j).cell (I.translate k).cell:=
  Dyadic.same_scale_disjoint rfl (threeRoot_distinct I h)

lemma central_cell_subset_neighbor_parent_five (I:Dyadic)(j:ℤ)(hj:|j|≤1):
    I.cell⊆(I.translate j).parent.dilate 5:=by
  let J:=I.translate j
  have hJL:J.len=I.len:=rfl
  have hP:=Dyadic.subset_bounds (Dyadic.subset_parent J)
  rw [J.hi_eq_lo_add,J.parent.hi_eq_lo_add,J.len_parent] at hP
  have hcenter:|J.center-J.parent.center|≤I.len/2:=by
    unfold Dyadic.center
    rw [J.len_parent,hJL,abs_le]
    constructor<;>linarith [hP.1,hP.2,hJL]
  have hJI:|J.center-I.center|≤I.len:=by
    unfold J
    rw [I.translate_center,add_sub_cancel_left,abs_mul,abs_of_pos I.len_pos]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hj : |(j:ℝ)|≤1) I.len_pos.le).trans_eq (one_mul _)
  intro x hx
  have hdist:|x-I.center|≤I.len/2:=by
    change I.lo≤x∧x<I.hi at hx
    rw [I.hi_eq_lo_add] at hx
    unfold Dyadic.center
    rw [abs_le]
    constructor<;>linarith [hx.1,hx.2]
  have h1:=abs_add (x-I.center) (I.center-J.center)
  have h2:=abs_add (x-J.center) (J.center-J.parent.center)
  rw [show x-I.center+(I.center-J.center)=x-J.center by ring,abs_sub_comm I.center J.center] at h1
  rw [show x-J.center+(J.center-J.parent.center)=x-J.parent.center by ring] at h2
  have hh:|x-J.parent.center|≤2*I.len:=by linarith
  change J.parent.center-5*J.parent.len/2≤x∧x<J.parent.center+5*J.parent.len/2
  rw [J.len_parent,hJL]
  have hx':=abs_le.mp hh
  constructor<;>linarith [hx'.1,hx'.2,I.len_pos]

/-- Full finite partition of precisely 3I_T, including the two
adjacent dyadic roots even across the global zero-boundary. -/
theorem exact_three_top_partition {ρ:TreeClass}(A:Finset (MultiTile ρ))(I:Dyadic)
    (hne:A.Nonempty)(hSub:∀ P∈A,P.time.cell⊆I.cell):
    ∃ R:Finset Dyadic,(R:Set Dyadic).PairwiseDisjoint Dyadic.cell ∧
      (⋃ J∈R,J.cell)=I.dilate 3 ∧
      (∀ J∈R,noTileFive A J∧¬noTileFive A J.parent)∧
      ∑ J∈R,J.len=3*I.len:=by
  classical
  let root (j:ℤ):Dyadic:=I.translate j
  obtain ⟨P0,hP0⟩:=hne
  have hParent(j:ℤ)(hj:|j|≤1):¬noTileFive A (root j).parent:=by
    intro hh
    exact hh P0 hP0 ((hSub P0 hP0).trans (central_cell_subset_neighbor_parent_five I j hj))
  obtain ⟨P,hP,hmin⟩:=A.exists_min_image (fun P:MultiTile ρ=>P.time.scale) ⟨P0,hP0⟩
  let D:ℕ:=(I.scale+3-P.time.scale).toNat
  have hbottom (j:ℤ):∀ Q∈A,(root j).scale-(D:ℤ)+3≤Q.time.scale:=by
    intro Q hQ
    have hm:=hmin Q hQ
    change I.scale-(D:ℤ)+3≤Q.time.scale
    unfold D
    omega
  obtain ⟨L,hLD,hLC,hLS⟩:=exists_five_partition A (root (-1)) D (hbottom _) (hParent _ (by norm_num))
  obtain ⟨M,hMD,hMC,hMS⟩:=exists_five_partition A (root 0) D (hbottom _) (hParent _ (by norm_num))
  obtain ⟨U,hUD,hUC,hUS⟩:=exists_five_partition A (root 1) D (hbottom _) (hParent _ (by norm_num))
  let R:=L∪M∪U
  have hpairLM:∀ J∈L,∀ K∈M,Disjoint J.cell K.cell:=fun J hJ K hK=>
    (threeRoot_disjoint I (by norm_num:(-1:ℤ)≠0)).mono (hLS J hJ).1 (hMS K hK).1
  have hpairLU:∀ J∈L,∀ K∈U,Disjoint J.cell K.cell:=fun J hJ K hK=>
    (threeRoot_disjoint I (by norm_num:(-1:ℤ)≠1)).mono (hLS J hJ).1 (hUS K hK).1
  have hpairMU:∀ J∈M,∀ K∈U,Disjoint J.cell K.cell:=fun J hJ K hK=>
    (threeRoot_disjoint I (by norm_num:(0:ℤ)≠1)).mono (hMS J hJ).1 (hUS K hK).1
  have hD:(R:Set Dyadic).PairwiseDisjoint Dyadic.cell:=by
    intro J hJ K hK hne
    have hJ':J∈L∨J∈M∨J∈U:=by simpa [R,Finset.mem_union,or_assoc] using hJ
    have hK':K∈L∨K∈M∨K∈U:=by simpa [R,Finset.mem_union,or_assoc] using hK
    rcases hJ' with hJ|hJ|hJ <;> rcases hK' with hK|hK|hK
    · exact hLD hJ hK hne
    · exact hpairLM J hJ K hK
    · exact hpairLU J hJ K hK
    · exact (hpairLM K hK J hJ).symm
    · exact hMD hJ hK hne
    · exact hpairMU J hJ K hK
    · exact (hpairLU K hK J hJ).symm
    · exact (hpairMU K hK J hJ).symm
    · exact hUD hJ hK hne
  have hCover:(⋃ J∈R,J.cell)=I.dilate 3:=by
    have he:(⋃ J∈R,J.cell)=((⋃ J∈L,J.cell)∪(⋃ J∈M,J.cell))∪(⋃ J∈U,J.cell):=by
      ext x
      constructor
      · intro hx
        obtain ⟨J,hJ,hx⟩:=mem_iUnion₂.mp hx
        change J∈L∪M∪U at hJ
        rcases Finset.mem_union.mp hJ with h|h
        · rcases Finset.mem_union.mp h with h|h
          · exact Or.inl (Or.inl (mem_iUnion₂.mpr ⟨J,h,hx⟩))
          · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨J,h,hx⟩))
        · exact Or.inr (mem_iUnion₂.mpr ⟨J,h,hx⟩)
      · intro hx
        rcases hx with hx|hx
        · rcases hx with hx|hx
          · obtain ⟨J,hJ,hx⟩:=mem_iUnion₂.mp hx
            exact mem_iUnion₂.mpr ⟨J,Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hJ))),hx⟩
          · obtain ⟨J,hJ,hx⟩:=mem_iUnion₂.mp hx
            exact mem_iUnion₂.mpr ⟨J,Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hJ))),hx⟩
        · obtain ⟨J,hJ,hx⟩:=mem_iUnion₂.mp hx
          exact mem_iUnion₂.mpr ⟨J,Finset.mem_union.mpr (Or.inr hJ),hx⟩
    rw [he,hLC,hMC,hUC]
    have hz:root 0=I:=by cases I;simp [root,Dyadic.translate]
    rw [hz]
    exact threeRoot_cover I
  refine ⟨R,hD,hCover,?_,?_⟩
  · intro J hJ
    have hJ':J∈L∨J∈M∨J∈U:=by simpa [R,Finset.mem_union,or_assoc] using hJ
    rcases hJ' with hJ|hJ|hJ
    · exact (hLS J hJ).2
    · exact (hMS J hJ).2
    · exact (hUS J hJ).2
  · have h:=congrArg (volume:Measure ℝ) hCover
    rw [measure_biUnion_finset hD (fun J _=>J.cell_measurable),dilate_volume] at h
    simp_rw [Dyadic.cell_volume] at h
    rw [←ENNReal.ofReal_sum_of_nonneg (fun J _=>J.len_pos.le)] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (sum_nonneg (fun J _=>J.len_pos.le)) (mul_nonneg (by norm_num) I.len_pos.le)).mp h

end
end PlanarFourier.OST
