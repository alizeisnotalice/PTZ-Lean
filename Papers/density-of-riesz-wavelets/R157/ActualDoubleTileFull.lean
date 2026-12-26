import R157.ActualTileMapsCore
namespace R157
open Set Filter Real Finset MeasureTheory Metric
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ}{D:DilationData d}
lemma lowMap_val_image (T:TileData D)(S:Set (GoodH D)):
    Subtype.val '' (lowMap T '' S)=residue '' ((D.B⁻¹^T.r) '' (Subtype.val '' S)):=by
  rw [Set.image_image,Set.image_image,Set.image_image]
  rfl
lemma highMap_val_image (T:TileData D)(S:Set (GoodQ D)):
    Subtype.val '' (highMap T '' S)=(D.B⁻¹^T.p) '' (farRep T.k '' (Subtype.val '' S)):=by
  rw [Set.image_image,Set.image_image,Set.image_image]
  rfl
lemma aut_measurableEmbedding (B:Aut (d+1)):MeasurableEmbedding B:=B.toHomeomorph.measurableEmbedding
lemma lowMap_image_data (T:TileData D)(S:Set (GoodH D))(hS:MeasurableSet S):
    MeasurableSet (Subtype.val '' (lowMap T '' S))∧
    volume (Subtype.val '' (lowMap T '' S))=ENNReal.ofReal ((detAbs D.B)⁻¹^T.r)*hVolume D S:=by
  rw [lowMap_val_image,hVolume_apply]
  have hs:MeasurableSet ((D.B⁻¹^T.r) '' (Subtype.val '' S)):=
    (aut_measurableEmbedding _).measurableSet_image.mpr
      ((MeasurableEmbedding.subtype_coe (goodShell_measurable D)).measurableSet_image.mpr hS)
  have hI:Set.InjOn residue ((D.B⁻¹^T.r) '' (Subtype.val '' S)):=by
    apply (residue_injOn_small T.lowDiameter).mono
    exact Set.image_mono (fun x ⟨h,_,he⟩=> he ▸ h.2.2)
  obtain ⟨hM,hm⟩:=residue_measurable_image_measure hs hI
  exact ⟨hM,by rw [hm,dilation_image_measure,detAbs_pow,detAbs_inv]⟩
lemma highMap_image_data (T:TileData D)(S:Set (GoodQ D))(hS:MeasurableSet S):
    MeasurableSet (Subtype.val '' (highMap T '' S))∧
    volume (Subtype.val '' (highMap T '' S))=ENNReal.ofReal ((detAbs D.B)⁻¹^T.p)*qVolume D S:=by
  rw [highMap_val_image,qVolume_apply]
  have hs:MeasurableSet (Subtype.val '' S):=(MeasurableEmbedding.subtype_coe (goodCube_measurable D.B)).measurableSet_image.mpr hS
  obtain ⟨hM,hm⟩:=farRep_image_measure T.k hs (fun x ⟨q,_,he⟩=> he ▸ q.2.2)
  exact ⟨(aut_measurableEmbedding _).measurableSet_image.mpr hM,
    by rw [dilation_image_measure,detAbs_pow,detAbs_inv,hm]⟩
lemma lowMap_embedding (T:TileData D):MeasurableEmbedding (lowMap T) where
  injective := (lowMap T).injective
  measurable := (residue_measurable.comp ((D.B⁻¹^T.r).continuous.measurable.comp measurable_subtype_coe)).subtype_mk
  measurableSet_image' := fun {S} hS=>(MeasurableEmbedding.subtype_coe (goodCube_measurable D.B)).measurableSet_image.mp (lowMap_image_data T S hS).1
lemma highMap_embedding (T:TileData D):MeasurableEmbedding (highMap T) where
  injective := (highMap T).injective
  measurable := ((D.B⁻¹^T.p).continuous.measurable.comp ((farRep_measurable T.k).comp measurable_subtype_coe)).subtype_mk
  measurableSet_image' := fun {S} hS=>(MeasurableEmbedding.subtype_coe (goodShell_measurable D)).measurableSet_image.mp (highMap_image_data T S hS).1

def lowH (T:TileData D):Set (GoodH D):=revealLow (lowMap T) (highMap T)
def highQ (T:TileData D):Set (GoodQ D):=revealHigh (lowMap T) (highMap T)
def lowTile (T:TileData D):Set (X (d+1)):=(D.B⁻¹^T.r) '' (Subtype.val '' lowH T)
def highTile (T:TileData D):Set (X (d+1)):=farRep T.k '' (Subtype.val '' highQ T)
def waveletTile (T:TileData D):Set (X (d+1)):=lowTile T∪highTile T
lemma lowH_measurable (T:TileData D):MeasurableSet (lowH T):=
  revealLow_measurable _ _ (lowMap_embedding T) (highMap_embedding T)
lemma highQ_measurable (T:TileData D):MeasurableSet (highQ T):=
  revealHigh_measurable _ _ (lowMap_embedding T) (highMap_embedding T)
lemma lowTile_measurable (T:TileData D):MeasurableSet (lowTile T):=
  (aut_measurableEmbedding _).measurableSet_image.mpr
    ((MeasurableEmbedding.subtype_coe (goodShell_measurable D)).measurableSet_image.mpr (lowH_measurable T))
lemma highTile_measurable (T:TileData D):MeasurableSet (highTile T):=
  (farRep_image_measure T.k ((MeasurableEmbedding.subtype_coe (goodCube_measurable D.B)).measurableSet_image.mpr (highQ_measurable T))
    (fun x ⟨q,_,he⟩=>he ▸ q.2.2)).1
lemma waveletTile_measurable (T:TileData D):MeasurableSet (waveletTile T):=(lowTile_measurable T).union (highTile_measurable T)
lemma lowTile_shell (T:TileData D):lowTile T⊆(D.B⁻¹^T.r) '' goodShell D:=
  Set.image_mono (fun x ⟨h,_,he⟩=>he ▸ h.2)
lemma highTile_shell (T:TileData D):highTile T⊆(D.B^T.p) '' goodShell D:=by
  rintro _ ⟨_,⟨q,_,rfl⟩,rfl⟩
  exact T.farPlacement q.1 q.2
lemma lowTile_mass (T:TileData D):
    volume (lowTile T)≤ENNReal.ofReal ((detAbs D.B)⁻¹^T.r)*
      (1-ENNReal.ofReal ((detAbs D.B)⁻¹^(T.p+T.r)))⁻¹ *volume (goodShell D):=by
  have hC:0<(detAbs D.B)⁻¹:=inv_pos.mpr (detAbs_pos _)
  have hLt:(detAbs D.B)⁻¹<1:= (inv_lt_one₀ (detAbs_pos _)).2 (expansive_delta_gt_one D)
  have hρ:ENNReal.ofReal ((detAbs D.B)⁻¹^(T.p+T.r))<1:=by
    rw [←ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    exact pow_lt_one₀ hC.le hLt (by have :=T.hr;omega)
  have hStage:∀S:Set (GoodH D),MeasurableSet S→
      hVolume D (highMap T '' (lowMap T '' S))=
        ENNReal.ofReal ((detAbs D.B)⁻¹^(T.p+T.r))*hVolume D S:=by
    intro S hS
    rw [hVolume_apply,(highMap_image_data T _ ((lowMap_embedding T).measurableSet_image.mpr hS)).2,
      qVolume_apply,(lowMap_image_data T _ hS).2,←mul_assoc,←ENNReal.ofReal_mul (pow_nonneg hC.le _),←pow_add]
  unfold lowTile
  rw [dilation_image_measure,detAbs_pow,detAbs_inv,←hVolume_apply,lowH,
    revealLow_mass _ _ (lowMap_embedding T) (highMap_embedding T) _ _ hρ hStage,←mul_assoc]
  have hV : hVolume D (revealStage (lowMap T) (highMap T) 0) ≤ volume (goodShell D):=by
    rw [hVolume_apply]
    exact measure_mono (fun x ⟨h,_,he⟩=>he ▸ h.2)
  gcongr

end
end R157
namespace R157
open Set Filter Real Finset MeasureTheory Metric
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ}{D:DilationData d}

lemma lowTile_residues (T:TileData D):
    residue '' lowTile T=Subtype.val '' (lowMap T '' lowH T):=(lowMap_val_image T _).symm
lemma highTile_residues (T:TileData D):
    residue '' highTile T=Subtype.val '' highQ T:=by
  ext x
  constructor
  · rintro ⟨_,⟨_,⟨q,hq,rfl⟩,rfl⟩,rfl⟩
    exact ⟨q,hq,(farRep_residue T.k q.2.2).symm⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨farRep T.k q.1,⟨q.1,⟨q,hq,rfl⟩,rfl⟩,farRep_residue T.k q.2.2⟩
lemma tile_residue_partition (T:TileData D):
    residue '' waveletTile T=goodCube D.B:=by
  rw [waveletTile,Set.image_union,lowTile_residues,highTile_residues,←Set.image_union]
  change Subtype.val '' ((lowMap T '' revealLow (lowMap T) (highMap T))∪revealHigh (lowMap T) (highMap T))=_
  rw [(reveal_partition_Q _ _).2,Set.image_univ,Subtype.range_coe]
lemma low_high_residue_disjoint (T:TileData D):
    Disjoint (residue '' lowTile T) (residue '' highTile T):=by
  rw [lowTile_residues,highTile_residues]
  apply Set.disjoint_left.mpr
  rintro x ⟨q,hq,hx⟩ ⟨s,hs,hxs⟩
  have he:q=s:=Subtype.ext (hx.trans hxs.symm)
  exact Set.disjoint_left.mp (reveal_partition_Q (lowMap T) (highMap T)).1 hq (he.symm ▸ hs)
lemma waveletTile_residue_injective (T:TileData D):Set.InjOn residue (waveletTile T):=by
  intro x hx y hy he
  have hL:Set.InjOn residue (lowTile T):=
    (residue_injOn_small T.lowDiameter).mono ((lowTile_shell T).trans (Set.image_mono inter_subset_right))
  have hU:Set.InjOn residue (highTile T):=by
    rintro _ ⟨_,⟨q,hq,rfl⟩,rfl⟩ _ ⟨_,⟨s,hs,rfl⟩,rfl⟩ h
    rw [farRep_residue T.k q.2.2,farRep_residue T.k s.2.2] at h
    rw [h]
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact hL hx hy he
  · exact False.elim (Set.disjoint_left.mp (low_high_residue_disjoint T)
      (Set.mem_image_of_mem _ hx) (he.symm ▸ Set.mem_image_of_mem _ hy))
  · exact False.elim (Set.disjoint_left.mp (low_high_residue_disjoint T)
      (he.symm ▸ Set.mem_image_of_mem _ hy) (Set.mem_image_of_mem _ hx))
  · exact hU hx hy he
lemma low_high_disjoint (T:TileData D):Disjoint (lowTile T) (highTile T):=by
  exact Set.disjoint_left.mpr (fun x hx hy=>
    Set.disjoint_left.mp (low_high_residue_disjoint T) (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy))
lemma waveletTile_mass_eq (T:TileData D):volume (waveletTile T)=volume (goodCube D.B):=by
  have he:=(residue_measurable_image_measure (waveletTile_measurable T) (waveletTile_residue_injective T)).2
  rw [tile_residue_partition] at he
  exact he.symm

def orbitIndex (D:DilationData d)(x:X (d+1)):ℤ:=
  if h:x≠0 then Classical.choose (shell_unique_index D h) else 0
lemma orbitIndex_mem (D:DilationData d){x:X (d+1)}(h:x≠0):
    (D.B^(-orbitIndex D x)) x∈shell D:=by
  rw [orbitIndex,dif_pos h]
  exact (Classical.choose_spec (shell_unique_index D h)).1
lemma orbitIndex_eq (D:DilationData d){x:X (d+1)}(h:x≠0){j:ℤ}(hj:(D.B^(-j)) x∈shell D):
    orbitIndex D x=j:=by
  rw [orbitIndex,dif_pos h]
  exact ((Classical.choose_spec (shell_unique_index D h)).2 j hj).symm
lemma orbitIndex_measurable (D:DilationData d):Measurable (orbitIndex D):=by
  have H:∀j:ℤ,MeasurableSet (orbitIndex D ⁻¹' {j}) := by
    intro j
    have h:orbitIndex D ⁻¹' {j}=
      ({x:X (d+1)|x≠0}∩(D.B^(-j)) ⁻¹' shell D) ∪ (if j=0 then {0} else ∅):=by
      ext x
      by_cases hx:x=0
      · subst x
        by_cases hj:j=0
        · simp [orbitIndex,hj]
        · simp [orbitIndex,hj,Ne.symm hj]
      · simp only [Set.mem_preimage,Set.mem_singleton_iff,Set.mem_union,Set.mem_inter_iff,Set.mem_setOf_eq,hx,true_and]
        have hN:x∉(if j=0 then ({0}:Set (X (d+1))) else ∅):=by split_ifs <;> simp [hx]
        simp only [hN,or_false]
        exact ⟨fun he=>⟨hx,by rw [←he];exact orbitIndex_mem D hx⟩,fun he=>orbitIndex_eq D hx he.2⟩
    rw [h]
    exact ((measurableSet_singleton _).compl.inter ((D.B^(-j)).continuous.measurable (shell_measurable D))).union
      (by split_ifs <;> simp)
  intro s hs
  have he:orbitIndex D ⁻¹' s=⋃ j:s,orbitIndex D ⁻¹' {j.1}:=by
    ext x
    constructor
    · intro hx;exact Set.mem_iUnion.mpr ⟨⟨orbitIndex D x,hx⟩,rfl⟩
    · rintro hx
      obtain ⟨j,hj⟩:=Set.mem_iUnion.mp hx
      change orbitIndex D x=j.1 at hj
      change orbitIndex D x∈s
      rw [hj]
      exact j.2
  rw [he]
  exact MeasurableSet.iUnion (fun j=>H j.1)
def shellRep (D:DilationData d)(x:X (d+1)):X (d+1):=(D.B^(-orbitIndex D x)) x
lemma shellRep_measurable (D:DilationData d):Measurable (shellRep D):=by
  intro s hs
  have h:shellRep D ⁻¹' s=⋃j:ℤ,(orbitIndex D ⁻¹' {j})∩((D.B^(-j)) ⁻¹' s):=by
    ext x
    constructor
    · intro hx
      exact Set.mem_iUnion.mpr ⟨orbitIndex D x,rfl,hx⟩
    · intro hx
      obtain ⟨j,hj,hx⟩:=Set.mem_iUnion.mp hx
      change orbitIndex D x=j at hj
      simpa [shellRep,hj] using hx
  rw [h]
  exact MeasurableSet.iUnion (fun j=>(orbitIndex_measurable D (measurableSet_singleton j)).inter ((D.B^(-j)).continuous.measurable hs))
lemma shellRep_pow (D:DilationData d){x:X (d+1)}(hx:x∈shell D)(j:ℤ):
    shellRep D ((D.B^j) x)=x:=by
  have hX:(D.B^j) x≠0:=by intro h;exact shell_nonzero D hx ((D.B^j).injective (h.trans (map_zero _).symm))
  have he:(D.B^(-j)) ((D.B^j) x)=x:=by rw [←aut_mul_apply,←zpow_add,neg_add_cancel,zpow_zero];rfl
  rw [shellRep,orbitIndex_eq D hX (he.symm ▸ hx),he]
lemma low_shellRep_image (T:TileData D):shellRep D '' lowTile T=Subtype.val '' lowH T:=by
  have hr:∀h:GoodH D,shellRep D ((D.B⁻¹^T.r) h.1)=h.1:=by
    intro h
    have H:=shellRep_pow D h.2.2 (-(T.r:ℤ))
    simpa only [zpow_neg,zpow_natCast,←inv_pow] using H
  ext x
  constructor
  · rintro ⟨_,⟨_,⟨h,hh,rfl⟩,rfl⟩,rfl⟩
    exact ⟨h,hh,(hr h).symm⟩
  · rintro ⟨h,hh,rfl⟩
    exact ⟨(D.B⁻¹^T.r) h.1,Set.mem_image_of_mem _ (Set.mem_image_of_mem _ hh),hr h⟩
lemma high_shellRep_value (T:TileData D)(q:GoodQ D):
    shellRep D (farRep T.k q.1)=(highMap T q).1:=by
  obtain ⟨x,hx,he⟩:=T.farPlacement q.1 q.2
  have H:shellRep D (farRep T.k q.1)=x:=by
    rw [←he]
    exact_mod_cast shellRep_pow D hx.2 (T.p:ℤ)
  rw [H]
  change x=(D.B⁻¹^T.p) (farRep T.k q.1)
  rw [←he,←aut_mul_apply,inv_pow,inv_mul_cancel];rfl
lemma high_shellRep_image (T:TileData D):shellRep D '' highTile T=Subtype.val '' (highMap T '' highQ T):=by
  ext x
  constructor
  · rintro ⟨_,⟨_,⟨q,hq,rfl⟩,rfl⟩,rfl⟩
    exact ⟨highMap T q,⟨q,hq,rfl⟩,(high_shellRep_value T q).symm⟩
  · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
    exact ⟨farRep T.k q.1,⟨q.1,⟨q,hq,rfl⟩,rfl⟩,high_shellRep_value T q⟩
lemma tile_shellRep_partition (T:TileData D):shellRep D '' waveletTile T=goodShell D:=by
  rw [waveletTile,Set.image_union,low_shellRep_image,high_shellRep_image,←Set.image_union]
  change Subtype.val '' (revealLow (lowMap T) (highMap T)∪(highMap T '' revealHigh (lowMap T) (highMap T)))=_
  rw [(reveal_partition_H _ _).2,Set.image_univ,Subtype.range_coe]
lemma low_high_shellRep_disjoint (T:TileData D):
    Disjoint (shellRep D '' lowTile T) (shellRep D '' highTile T):=by
  rw [low_shellRep_image,high_shellRep_image]
  apply Set.disjoint_left.mpr
  rintro x ⟨h,hh,hx⟩ ⟨q,hq,hqx⟩
  have he:h=q:=Subtype.ext (hx.trans hqx.symm)
  exact Set.disjoint_left.mp (reveal_partition_H (lowMap T) (highMap T)).1 hh (he.symm ▸ hq)
lemma waveletTile_shellRep_injective (T:TileData D):Set.InjOn (shellRep D) (waveletTile T):=by
  have hL:Set.InjOn (shellRep D) (lowTile T):=by
    rintro _ ⟨_,⟨h,hh,rfl⟩,rfl⟩ _ ⟨_,⟨g,hg,rfl⟩,rfl⟩ he
    have H:∀u:GoodH D,shellRep D ((D.B⁻¹^T.r) u.1)=u.1:=by
      intro u
      simpa only [zpow_neg,zpow_natCast,←inv_pow] using shellRep_pow D u.2.2 (-(T.r:ℤ))
    rw [H h,H g] at he
    rw [he]
  have hU:Set.InjOn (shellRep D) (highTile T):=by
    rintro _ ⟨_,⟨q,hq,rfl⟩,rfl⟩ _ ⟨_,⟨s,hs,rfl⟩,rfl⟩ he
    rw [high_shellRep_value T q,high_shellRep_value T s] at he
    have hEq:q=s:=(highMap T).injective (Subtype.ext he)
    rw [hEq]
  intro x hx y hy he
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact hL hx hy he
  · exact False.elim (Set.disjoint_left.mp (low_high_shellRep_disjoint T)
      (Set.mem_image_of_mem _ hx) (he.symm ▸ Set.mem_image_of_mem _ hy))
  · exact False.elim (Set.disjoint_left.mp (low_high_shellRep_disjoint T)
      (he.symm ▸ Set.mem_image_of_mem _ hy) (Set.mem_image_of_mem _ hx))
  · exact hU hx hy he
end
end R157
namespace R157
open Set Filter Real Finset MeasureTheory Metric
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ}{D:DilationData d}
def hReflect (h:GoodH D):GoodH D:=⟨-h.1,goodShell_neg D h.2⟩
def qReflect (q:GoodQ D):GoodQ D:=⟨-q.1,goodCube_neg D.B q.2⟩
lemma hReflect_inv (h:GoodH D):hReflect (hReflect h)=h:=Subtype.ext (neg_neg _)
lemma qReflect_inv (q:GoodQ D):qReflect (qReflect q)=q:=Subtype.ext (neg_neg _)
lemma lowMap_reflect (T:TileData D)(h:GoodH D):lowMap T (hReflect h)=qReflect (lowMap T h):=by
  apply Subtype.ext
  change residue ((D.B⁻¹^T.r) (-h.1))= -residue ((D.B⁻¹^T.r) h.1)
  rw [map_neg]
  apply residue_neg_of_interior
  have H:=goodFreq_zpow D.B h.2.1 (-(T.r:ℤ))
  rw [zpow_neg,zpow_natCast,←inv_pow] at H
  exact fun i=>((goodFreq_residue D.B H).2 i).1
lemma highMap_reflect (T:TileData D)(q:GoodQ D):highMap T (qReflect q)=hReflect (highMap T q):=by
  apply Subtype.ext
  change (D.B⁻¹^T.p) (farRep T.k (-q.1))= -((D.B⁻¹^T.p) (farRep T.k q.1))
  have h0:q.1 0≠0:=by intro H;exact goodFreq_no_half D.B q.2.1 0 0 (by simpa using H)
  rw [farRep_neg T.k h0,map_neg]
lemma revealStage_reflect (T:TileData D)(n:ℕ)(h:GoodH D):
    hReflect h∈revealStage (lowMap T) (highMap T) n↔h∈revealStage (lowMap T) (highMap T) n:=by
  induction n generalizing h with
  |zero =>
    change (hReflect h∉Set.range (highMap T))↔h∉Set.range (highMap T)
    apply not_congr
    constructor
    · rintro ⟨q,hq⟩
      exact ⟨qReflect q,by rw [highMap_reflect,hq,hReflect_inv]⟩
    · rintro ⟨q,hq⟩
      exact ⟨qReflect q,by rw [highMap_reflect,hq]⟩
  |succ n ih=>
    change (hReflect h∈highMap T '' (lowMap T '' revealStage (lowMap T) (highMap T) n))↔_
    constructor
    · rintro ⟨q,⟨g,hg,hgq⟩,hq⟩
      refine ⟨qReflect q,⟨hReflect g,(ih g).2 hg,by rw [lowMap_reflect,hgq]⟩,?_⟩
      rw [highMap_reflect,hq,hReflect_inv]
    · rintro ⟨q,⟨g,hg,hgq⟩,hq⟩
      refine ⟨qReflect q,⟨hReflect g,(ih g).2 hg,by rw [lowMap_reflect,hgq]⟩,?_⟩
      rw [highMap_reflect,hq]
lemma lowH_reflect (T:TileData D)(h:GoodH D):hReflect h∈lowH T↔h∈lowH T:=by
  simp only [lowH,revealLow,Set.mem_iUnion,revealStage_reflect]
lemma highQ_reflect (T:TileData D)(q:GoodQ D):qReflect q∈highQ T↔q∈highQ T:=by
  change (qReflect q∉lowMap T '' lowH T)↔q∉lowMap T '' lowH T
  apply not_congr
  constructor
  · rintro ⟨h,hh,hq⟩
    exact ⟨hReflect h,(lowH_reflect T h).2 hh,by rw [lowMap_reflect,hq,qReflect_inv]⟩
  · rintro ⟨h,hh,hq⟩
    exact ⟨hReflect h,(lowH_reflect T h).2 hh,by rw [lowMap_reflect,hq]⟩
lemma lowTile_neg (T:TileData D){x:X (d+1)}(hx:x∈lowTile T):-x∈lowTile T:=by
  obtain ⟨_,⟨h,hh,rfl⟩,rfl⟩:=hx
  refine ⟨(hReflect h).1,⟨hReflect h,(lowH_reflect T h).2 hh,rfl⟩,?_⟩
  exact map_neg _ _
lemma highTile_neg (T:TileData D){x:X (d+1)}(hx:x∈highTile T):-x∈highTile T:=by
  obtain ⟨_,⟨q,hq,rfl⟩,rfl⟩:=hx
  refine ⟨(qReflect q).1,⟨qReflect q,(highQ_reflect T q).2 hq,rfl⟩,?_⟩
  have h0:q.1 0≠0:=by intro H;exact goodFreq_no_half D.B q.2.1 0 0 (by simpa using H)
  exact farRep_neg T.k h0
lemma waveletTile_neg (T:TileData D){x:X (d+1)}(hx:x∈waveletTile T):-x∈waveletTile T:=by
  rcases hx with hx|hx
  · exact Or.inl (lowTile_neg T hx)
  · exact Or.inr (highTile_neg T hx)
end
end R157
namespace R157
open Set Filter Real Finset MeasureTheory Metric
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ}{D:DilationData d}
def deletedFrequency (T:TileData D):Set (X (d+1)):=
  (⋃q:ℕ,(D.B⁻¹^(q+1)) '' waveletTile T)∪residue ⁻¹' (residue '' lowTile T)
lemma tile_mass_one (T:TileData D):volume (waveletTile T)=1:=by
  rw [waveletTile_mass_eq,goodCube,goodCube_volume]
lemma lowTile_residue_measure (T:TileData D):
    MeasurableSet (residue '' lowTile T) ∧ volume (residue '' lowTile T)=volume (lowTile T):=
  residue_measurable_image_measure (lowTile_measurable T)
    ((waveletTile_residue_injective T).mono Set.subset_union_left)
lemma deletedFrequency_measurable (T:TileData D):MeasurableSet (deletedFrequency T):=
  (MeasurableSet.iUnion (fun q=>(aut_measurableEmbedding _).measurableSet_image.mpr (waveletTile_measurable T))).union
    (residue_measurable (lowTile_residue_measure T).1)
lemma highTile_mass_le_one (T:TileData D):volume (highTile T)≤1:=by
  rw [←tile_mass_one T]
  exact measure_mono Set.subset_union_right
lemma lowTile_mass_le_one (T:TileData D):volume (lowTile T)≤1:=by
  rw [←tile_mass_one T]
  exact measure_mono Set.subset_union_left
lemma high_dilate_escape (T:TileData D){R:ℝ}{s:ℕ}(hs:s≤T.p)
    (hAvoid:∀k:ℕ,T.p-s≤k→Disjoint ((D.B^k) '' shell D) (closedBall (0:X (d+1)) R))
    (j:ℕ):Disjoint ((D.B^j) '' highTile T) (closedBall (0:X (d+1)) R):=by
  apply (hAvoid (j+T.p) (by omega)).mono_left
  intro x hx
  obtain ⟨y,hy,rfl⟩:=hx
  obtain ⟨z,hz,he⟩:=highTile_shell T hy
  exact ⟨z,hz.2,by rw [pow_add,aut_mul_apply,he]⟩
lemma negative_high_escape (T:TileData D){R:ℝ}{s:ℕ}(hs:s≤T.p)
    (hAvoid:∀k:ℕ,T.p-s≤k→Disjoint ((D.B^k) '' shell D) (closedBall (0:X (d+1)) R))
    {q:ℕ}(hq:q≤s):Disjoint ((D.B⁻¹^q) '' highTile T) (closedBall (0:X (d+1)) R):=by
  apply (hAvoid (T.p-q) (by omega)).mono_left
  intro x hx
  obtain ⟨y,hy,rfl⟩:=hx
  obtain ⟨z,hz,rfl⟩:=highTile_shell T hy
  refine ⟨z,hz.2,?_⟩
  rw [←aut_mul_apply]
  have hP:D.B^T.p=D.B^q*D.B^(T.p-q):=by rw [←pow_add];congr 1;omega
  rw [hP,inv_pow,←mul_assoc,inv_mul_cancel,one_mul]
lemma geometric_negative_sum (D:DilationData d)(s:ℕ):
    (∑' q:ℕ,ENNReal.ofReal ((detAbs D.B)⁻¹^(q+s+1)))=
      ENNReal.ofReal ((detAbs D.B)⁻¹^(s+1))*(1-ENNReal.ofReal ((detAbs D.B)⁻¹))⁻¹:=by
  have h0:0≤(detAbs D.B)⁻¹:=(inv_pos.mpr (detAbs_pos _)).le
  have hE:∀n:ℕ,ENNReal.ofReal ((detAbs D.B)⁻¹^n)=(ENNReal.ofReal ((detAbs D.B)⁻¹))^n:=by
    intro n;induction n with
    |zero=>simp
    |succ n ih=>rw [pow_succ,ENNReal.ofReal_mul (pow_nonneg h0 _),ih,pow_succ]
  calc
    _=(∑' q:ℕ,ENNReal.ofReal ((detAbs D.B)⁻¹^(s+1))*(ENNReal.ofReal ((detAbs D.B)⁻¹))^q):=by
      apply tsum_congr
      intro q
      rw [show q+s+1=s+1+q by omega,pow_add,ENNReal.ofReal_mul (pow_nonneg h0 _),hE q]
    _=_:=by rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric]

/-- Actual cut budget at any fixed chosen p,r,s. The constants are
genuine volume and geometric sums, no probabilistic surrogate. -/
lemma deletedFrequency_budget (T:TileData D){K:Set (X (d+1))}{R:ℝ}{n s:ℕ}
    (hK:∀x∈K,‖x‖≤R)(hn:R+1≤n)(hs:s≤T.p)
    (hAvoid:∀k:ℕ,T.p-s≤k→Disjoint ((D.B^k) '' shell D) (closedBall (0:X (d+1)) R)):
    volume (K∩deletedFrequency T)≤
      (∑' q:ℕ,ENNReal.ofReal ((detAbs D.B)⁻¹^(q+s+1)))+
      (((∑' q:ℕ,ENNReal.ofReal ((detAbs D.B)⁻¹^(q+1)))+(latticeBox (d+1) n).card)*volume (lowTile T)):=by
  have hKball:K⊆closedBall (0:X (d+1)) R:=fun x hx=>by simpa [Metric.mem_closedBall,dist_zero_right] using hK x hx
  let A:=fun q:ℕ=>(D.B⁻¹^(q+s+1)) '' highTile T
  let B:=fun q:ℕ=>(D.B⁻¹^(q+1)) '' lowTile T
  have hSub:K∩deletedFrequency T⊆(⋃q,A q)∪(⋃q,B q)∪(K∩residue ⁻¹' (residue '' lowTile T)):=by
    intro x hx
    rcases hx.2 with hh|hh
    · obtain ⟨q,⟨y,hy,he⟩⟩:=Set.mem_iUnion.mp hh
      rcases hy with hL|hU
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨q,y,hL,he⟩))
      · by_cases hq:q+1≤s
        · exact False.elim (Set.disjoint_left.mp (negative_high_escape T hs hAvoid hq) ⟨y,hU,he⟩ (hKball hx.1))
        · exact Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨q-s,y,hU,by rw [show q-s+s+1=q+1 by omega];exact he⟩))
    · exact Or.inr ⟨hx.1,hh⟩
  have hA:volume (⋃q,A q)≤∑' q:ℕ,ENNReal.ofReal ((detAbs D.B)⁻¹^(q+s+1)):=by
    refine (measure_iUnion_le A).trans (ENNReal.tsum_le_tsum (fun q=>?_))
    unfold A
    rw [dilation_image_measure,detAbs_pow,detAbs_inv]
    have h:=highTile_mass_le_one T
    calc
      _≤ENNReal.ofReal ((detAbs D.B)⁻¹^(q+s+1))*1:=by gcongr
      _=_:=mul_one _
  have hB:volume (⋃q,B q)≤(∑' q:ℕ,ENNReal.ofReal ((detAbs D.B)⁻¹^(q+1)))*volume (lowTile T):=by
    refine (measure_iUnion_le B).trans ?_
    rw [←ENNReal.tsum_mul_right]
    apply le_of_eq
    apply tsum_congr
    intro q
    unfold B
    rw [dilation_image_measure,detAbs_pow,detAbs_inv]
  have hE:=periodic_cut_measure hK hn (lowTile_residue_measure T).1
  rw [(lowTile_residue_measure T).2] at hE
  calc
    _≤volume ((⋃q,A q)∪(⋃q,B q)∪(K∩residue ⁻¹' (residue '' lowTile T))):=measure_mono hSub
    _≤volume (⋃q,A q)+volume (⋃q,B q)+volume (K∩residue ⁻¹' (residue '' lowTile T)):=
      (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
    _≤_:=by rw [add_mul,←add_assoc];exact add_le_add (add_le_add hA hB) hE
end
end R157
namespace R157
open Set Filter Real Finset MeasureTheory Metric
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ}

lemma shell_volume_finite (D:DilationData d):volume (goodShell D)≠⊤:=by
  apply ne_top_of_le_ne_top (show volume (closedBall (0:X (d+1)) ‖D.B.toContinuousLinearMap‖)≠⊤ from measure_closedBall_lt_top.ne)
  exact measure_mono (fun x hx=>by simpa [Metric.mem_closedBall,dist_zero_right] using (shell_norm_bounds D hx.2).2)
lemma low_shell_diameter_eventually (D:DilationData d):
    ∀ᶠr:ℕ in atTop,∀x∈(D.B⁻¹^r) '' shell D,∀y∈(D.B⁻¹^r) '' shell D,dist x y<1:=by
  let M:ℝ:=1+2*‖D.B.toContinuousLinearMap‖*D.C
  have hM:0<M:=by have :=D.C_ge_one;positivity
  obtain ⟨n,hn⟩:=exists_pow_lt_of_lt_one (inv_pos.mpr hM) D.c_lt_one
  filter_upwards [eventually_ge_atTop n] with r hr
  rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
  rw [dist_eq_norm,←map_sub]
  refine (inversePow_norm_le D.B D.hN D.contract r _).trans_lt ?_
  have hUV:‖u-v‖≤2*‖D.B.toContinuousLinearMap‖:=(norm_sub_le _ _).trans (by linarith [(shell_norm_bounds D hu).2,(shell_norm_bounds D hv).2])
  have hC:0≤D.C:=le_trans zero_le_one D.C_ge_one
  have he:D.C*‖u-v‖≤M:=by unfold M;nlinarith [mul_le_mul_of_nonneg_left hUV hC]
  have hpow:D.c^r≤D.c^n:=pow_le_pow_of_le_one D.c_pos.le D.c_lt_one.le hr
  calc
    _=D.c^r*(D.C*‖u-v‖):=by
      change D.c^r*D.C*‖u-v‖=D.c^r*(D.C*‖u-v‖)
      exact mul_assoc _ _ _
    _≤D.c^r*M:=mul_le_mul_of_nonneg_left he (pow_nonneg D.c_pos.le _)
    _≤D.c^n*M:=mul_le_mul_of_nonneg_right hpow hM.le
    _<1:=by rw [←one_div] at hn;exact (lt_div_iff₀ hM).1 hn

lemma pow_budget_eventually {a C ε:ℝ≥0∞}(ha:a<1)(hC:C≠⊤)(he:0<ε):
    ∀ᶠn:ℕ in atTop,a^n*C<ε:=by
  have H:=ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ha) (Or.inr hC)
  rw [zero_mul] at H
  exact H.eventually (gt_mem_nhds he)

/-- Actual expansive matrix tile satisfying the escape and deletion
bounds of the public Lemma 2.1, with exact conull symmetric tilings. -/
theorem actual_small_cut_double_tile (D:DilationData d)(K:Set (X (d+1))){R η:ℝ}
    (hR:0<R)(hK:∀x∈K,‖x‖≤R)(hη:0<η):
    ∃T:TileData D,
      (∀j:ℕ,Disjoint ((D.B^j) '' highTile T) K)∧
      volume (K∩deletedFrequency T)<ENNReal.ofReal η:=by
  let a:=ENNReal.ofReal ((detAbs D.B)⁻¹)
  have haR:0<(detAbs D.B)⁻¹:=inv_pos.mpr (detAbs_pos _)
  have ha:a<1:=by
    unfold a
    rw [←ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    exact (inv_lt_one₀ (detAbs_pos _)).2 (expansive_delta_gt_one D)
  let G:ℝ≥0∞:=(1-a)⁻¹
  have hG:G≠⊤:=ENNReal.inv_ne_top.2 (tsub_pos_of_lt ha).ne'
  let e:=ENNReal.ofReal (η/2)
  have hpE:0<e:=ENNReal.ofReal_pos.mpr (by linarith)
  have heTop:e≠⊤:=ENNReal.ofReal_ne_top
  have hPowEq:∀j:ℕ,ENNReal.ofReal ((detAbs D.B)⁻¹^j)=a^j:=by
    intro j
    induction j with
    |zero=>simp
    |succ j ih=>rw [pow_succ,ENNReal.ofReal_mul (pow_nonneg haR.le _),ih,pow_succ]
  obtain ⟨s,hs⟩:=eventually_atTop.1 (pow_budget_eventually ha hG hpE)
  have hTail:(∑' q:ℕ,ENNReal.ofReal ((detAbs D.B)⁻¹^(q+s+1)))<e:=by
    rw [geometric_negative_sum,hPowEq]
    exact hs (s+1) (by omega)
  obtain ⟨k,hk⟩:=large_shell_avoids D hR
  obtain ⟨p0,hp0⟩:=large_shell_contains_ball D (R:=(d+2:ℝ)) (by positivity)
  let p:=k+s+p0+1
  have hp:0<p:=by unfold p;omega
  obtain ⟨z,hz⟩:=hp0 p (by unfold p;omega)
  obtain ⟨l,hl⟩:=far_cube_placement D p z hz
  obtain ⟨n,hn⟩:=exists_nat_ge (R+1)
  let A:ℝ≥0∞:=(∑' q:ℕ,ENNReal.ofReal ((detAbs D.B)⁻¹^(q+1)))+(latticeBox (d+1) n).card
  have hAtop:A≠⊤:=by
    unfold A
    rw [geometric_negative_sum D 0,hPowEq]
    exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (ENNReal.pow_ne_top (ne_top_of_lt ha)) hG,ENNReal.natCast_ne_top _⟩
  let V:=volume (goodShell D)
  let C:=A*G*V
  have hC:C≠⊤:=ENNReal.mul_ne_top (ENNReal.mul_ne_top hAtop hG) (shell_volume_finite D)
  obtain ⟨r0,hr0⟩:=eventually_atTop.1 (pow_budget_eventually ha hC hpE)
  obtain ⟨r1,hr1⟩:=eventually_atTop.1 (low_shell_diameter_eventually D)
  let r:=r0+r1+1
  have hr:0<r:=by unfold r;omega
  let T:TileData D:=⟨p,r,hp,hr,l,hr1 r (by unfold r;omega),hl⟩
  have hAvoid:∀q:ℕ,T.p-s≤q→Disjoint ((D.B^q) '' shell D) (closedBall (0:X (d+1)) R):=
    fun q hq=>hk q (by change p-s≤q at hq;unfold p at hq;omega)
  have hS:s≤T.p:=by change s≤p;unfold p;omega
  have hSmall:A*volume (lowTile T)<e:=by
    have hL:=lowTile_mass T
    rw [hPowEq,hPowEq] at hL
    change volume (lowTile T)≤a^r*(1-a^(p+r))⁻¹*V at hL
    have hPr:a^(p+r)≤a:=by
      calc
        _≤a^1:=pow_le_pow_of_le_one bot_le ha.le (by omega)
        _=_:=pow_one a
    have hGi:(1-a^(p+r))⁻¹≤G:=by
      unfold G
      exact ENNReal.inv_le_inv.2 (tsub_le_tsub_left hPr _)
    calc
      _≤A*(a^r*(1-a^(p+r))⁻¹*V):=by gcongr
      _≤A*(a^r*G*V):=by gcongr
      _=a^r*C:=by unfold C;ac_rfl
      _<e:=hr0 r (by unfold r;omega)
  refine ⟨T,fun j=>(high_dilate_escape T hS hAvoid j).mono_right (fun x hx=>by simpa [Metric.mem_closedBall,dist_zero_right] using hK x hx),?_⟩
  refine (deletedFrequency_budget T hK hn hS hAvoid).trans_lt ?_
  change (∑' q:ℕ,ENNReal.ofReal ((detAbs D.B)⁻¹^(q+s+1)))+A*volume (lowTile T)<ENNReal.ofReal η
  have ee:e+e=ENNReal.ofReal η:=by
    unfold e
    rw [←ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1;ring
  rw [←ee]
  exact ENNReal.add_lt_add hTail hSmall

end
end R157
namespace R157
open Set Filter Real Finset MeasureTheory Metric
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1700000
variable {d:ℕ}{D:DilationData d}

lemma tile_freq_good (T:TileData D):waveletTile T⊆goodFreq D.B:=by
  intro x hx
  rcases hx with hx|hx
  · obtain ⟨y,hy,rfl⟩:=lowTile_shell T hx
    simpa only [zpow_neg,zpow_natCast,←inv_pow] using goodFreq_zpow D.B hy.1 (-(T.r:ℤ))
  · obtain ⟨y,hy,rfl⟩:=highTile_shell T hx
    simpa only [zpow_natCast] using goodFreq_zpow D.B hy.1 (T.p:ℤ)
lemma orbit_dilate (D:DilationData d){x:X (d+1)}(hx:x≠0)(j:ℤ):
    orbitIndex D ((D.B^j) x)=j+orbitIndex D x:=by
  have hX:(D.B^j) x≠0:=fun h=>hx ((D.B^j).injective (h.trans (map_zero _).symm))
  apply orbitIndex_eq D hX
  rw [←aut_mul_apply,←zpow_add,show -(j+orbitIndex D x)+j= -orbitIndex D x by ring]
  exact orbitIndex_mem D hx
lemma shellRep_dilate (D:DilationData d){x:X (d+1)}(hx:x≠0)(j:ℤ):
    shellRep D ((D.B^j) x)=shellRep D x:=by
  rw [shellRep,orbit_dilate D hx,←aut_mul_apply,←zpow_add,show -(j+orbitIndex D x)+j= -orbitIndex D x by ring]
  rfl

/-- Every surviving frequency is in exactly one actual integer
dilate of the constructed wavelet tile. -/
theorem actual_waveletTile_unique_dilate (T:TileData D){x:X (d+1)}(hx:x∈goodFreq D.B):
    ∃!j:ℤ,(D.B^(-j)) x∈waveletTile T:=by
  have h0:=goodFreq_nonzero D.B hx
  have hRep:shellRep D x∈goodShell D:=
    ⟨goodFreq_zpow D.B hx _,orbitIndex_mem D h0⟩
  rw [←tile_shellRep_partition T] at hRep
  obtain ⟨w,hw,hwr⟩:=hRep
  have hw0:=goodFreq_nonzero D.B (tile_freq_good T hw)
  let j:=orbitIndex D x-orbitIndex D w
  have hX:(D.B^(-j)) x=w:=by
    have he: (D.B^(-(orbitIndex D w))) w=(D.B^(-(orbitIndex D x))) x:=hwr
    have H:=congrArg (fun y=>(D.B^(orbitIndex D w)) y) he
    rw [←aut_mul_apply,←zpow_add,add_neg_cancel,zpow_zero,←aut_mul_apply,←zpow_add] at H
    change w=(D.B^(orbitIndex D w + -orbitIndex D x)) x at H
    rw [show -j=orbitIndex D w + -orbitIndex D x by dsimp [j];ring]
    exact H.symm
  have hwj:(D.B^(-j)) x∈waveletTile T:=by rw [hX];exact hw
  refine ⟨j,hwj,?_⟩
  intro k hk
  have he:(D.B^(-k)) x=(D.B^(-j)) x:=
    waveletTile_shellRep_injective T hk hwj
      (by rw [shellRep_dilate D h0,shellRep_dilate D h0])
  have H:=congrArg (orbitIndex D) he
  rw [orbit_dilate D h0,orbit_dilate D h0] at H
  omega
lemma waveletTile_bounds (T:TileData D):
    ∃a b:ℝ,0<a∧∀x∈waveletTile T,a≤‖x‖∧‖x‖≤b:=by
  let A:=D.B⁻¹^T.r
  let B:=D.B^T.p
  have hC:0<D.C:=lt_of_lt_of_le zero_lt_one D.C_ge_one
  have hA:0<‖A⁻¹.toContinuousLinearMap‖:=by
    apply norm_pos_iff.mpr
    intro H
    have h:=congrArg (fun T:X (d+1)→L[ℝ]X (d+1)=>T (EuclideanSpace.single 0 1)) H
    have h0:(EuclideanSpace.single 0 (1:ℝ):X (d+1))≠0:=by
      intro hh;have Hh:=congrArg (fun x:X (d+1)=>x 0) hh;simp at Hh
    exact h0 ((A⁻¹).injective (by simpa using h))
  have hB:0<‖B⁻¹.toContinuousLinearMap‖:=by
    apply norm_pos_iff.mpr
    intro H
    have h:=congrArg (fun T:X (d+1)→L[ℝ]X (d+1)=>T (EuclideanSpace.single 0 1)) H
    have h0:(EuclideanSpace.single 0 (1:ℝ):X (d+1))≠0:=by
      intro hh;have Hh:=congrArg (fun x:X (d+1)=>x 0) hh;simp at Hh
    exact h0 ((B⁻¹).injective (by simpa using h))
  let a:=min (1/(D.C*‖A⁻¹.toContinuousLinearMap‖)) (1/(D.C*‖B⁻¹.toContinuousLinearMap‖))
  let b:=max (‖A.toContinuousLinearMap‖*‖D.B.toContinuousLinearMap‖) (‖B.toContinuousLinearMap‖*‖D.B.toContinuousLinearMap‖)
  have hMapBound:∀(M:Aut (d+1)),0<‖M⁻¹.toContinuousLinearMap‖→∀x∈shell D,
      1/(D.C*‖M⁻¹.toContinuousLinearMap‖)≤‖M x‖∧
      ‖M x‖≤‖M.toContinuousLinearMap‖*‖D.B.toContinuousLinearMap‖:=by
    intro M hM x hx
    refine ⟨?_,(M.toContinuousLinearMap.le_opNorm x).trans (mul_le_mul_of_nonneg_left (shell_norm_bounds D hx).2 (norm_nonneg _))⟩
    have H:=M⁻¹.toContinuousLinearMap.le_opNorm (M x)
    change ‖M⁻¹ (M x)‖≤_ at H
    rw [←aut_mul_apply,inv_mul_cancel] at H
    change ‖x‖≤_ at H
    have h:=((shell_norm_bounds D hx).1).trans H
    apply (div_le_iff₀ (mul_pos hC hM)).2
    have Hn:1≤D.C*(‖M⁻¹.toContinuousLinearMap‖*‖M x‖):=by
      have E:=mul_le_mul_of_nonneg_left h hC.le
      have he:D.C*(1/D.C)=1:=by field_simp
      rw [he] at E
      exact E
    convert Hn using 1 <;> ring
  refine ⟨a,b,lt_min (one_div_pos.mpr (mul_pos hC hA)) (one_div_pos.mpr (mul_pos hC hB)),?_⟩
  intro x hx
  rcases hx with hL|hU
  · obtain ⟨u,hu,rfl⟩:=lowTile_shell T hL
    obtain ⟨h1,h2⟩:=hMapBound A hA u hu.2
    exact ⟨(min_le_left _ _).trans h1,h2.trans (le_max_left _ _)⟩
  · obtain ⟨u,hu,rfl⟩:=highTile_shell T hU
    obtain ⟨h1,h2⟩:=hMapBound B hB u hu.2
    exact ⟨(min_le_right _ _).trans h1,h2.trans (le_max_right _ _)⟩

/-- Lemma 2.1 with actual expansive automorphism, compact target,
measurability, symmetry, both genuine tilings and exact deletion cost.
Tiling quantifiers explicitly use the invariant full-measure set. -/
theorem actual_lemma_2_1 (B:Aut (d+1))(hB:Expansive B)(K:Set (X (d+1)))(hK:IsCompact K){η:ℝ}(hη:0<η):
    ∃ D:DilationData d, D.B=B ∧ ∃T:TileData D,
      MeasurableSet (lowTile T) ∧ MeasurableSet (highTile T) ∧ Disjoint (lowTile T) (highTile T) ∧
      (∀x∈lowTile T,-x∈lowTile T)∧(∀x∈highTile T,-x∈highTile T)∧
      (∃a b:ℝ,0<a∧∀x∈waveletTile T,a≤‖x‖∧‖x‖≤b)∧
      (residue '' waveletTile T=goodCube D.B) ∧ Set.InjOn residue (waveletTile T)∧
      (∀x∈goodFreq D.B,∃!j:ℤ,(D.B^(-j)) x∈waveletTile T)∧
      volume (goodFreq D.B)ᶜ=0∧
      (∀j:ℕ,Disjoint ((D.B^j) '' highTile T) K)∧
      volume (K∩deletedFrequency T)<ENNReal.ofReal η:=by
  obtain ⟨N,hN,hPow⟩:=expansive_contracting_power B hB
  let D:DilationData d:=⟨B,N,hN,hPow⟩
  obtain ⟨R,hBound⟩:=hK.isBounded.subset_closedBall (0:X (d+1))
  have hRpos:0<max R 1:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hKbound:∀x∈K,‖x‖≤max R 1:=by
    intro x hx
    have H:‖x‖≤R:=by simpa [Metric.mem_closedBall,dist_zero_right] using hBound hx
    exact H.trans (le_max_left _ _)
  obtain ⟨T,hEsc,hCost⟩:=actual_small_cut_double_tile D K hRpos hKbound hη
  exact ⟨D,rfl,T,lowTile_measurable T,highTile_measurable T,low_high_disjoint T,fun x=>lowTile_neg T,
    fun x=>highTile_neg T,waveletTile_bounds T,tile_residue_partition T,waveletTile_residue_injective T,
    fun x=>actual_waveletTile_unique_dilate T,goodFreq_conull D.B,hEsc,hCost⟩
end
end R157