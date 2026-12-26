import R339.CSWZSlabletUnionShadings
import R339.CSWZProtectedDirectionUnion
import R339.CSWZPairFiberRegularization
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

lemma slabletPointLabel_same {k m j n h:ℕ}{z w:ActualIncidence k m}
    (hp:z.1=w.1)(hF:coarseAffineForPair j n z=coarseAffineForPair j n w):
    slabletPointLabel j n h z=slabletPointLabel j n h w:=by
  unfold slabletPointLabel slabletLocalPoint
  rw [hp,hF]

/-- Exact actual correspondence between incidences in one slablet and
the local normalized fine direction families of all its original
points. The slablet map is independent of the particular direction
once the actual coarse affine cell is fixed. -/
theorem actual_slablet_incidence_union {k m j n h:ℕ}(I:Finset (ActualIncidence k m))
    (a:AffineGridCode k m×Param (k+m)):
    let X:=slabletPointLabel (k:=k) (m:=m) j n h
    let W:=fiberSet I X a
    let P:=W.image Prod.fst
    let S:=fun p=>localSlabDirections j n I p a.1
    let e:=fun z:ActualIncidence k m=>(z.1,slabletGridShift j n z.2 a.1.1)
    W.image e=actualIncidences P S:=by
  let X:=slabletPointLabel (k:=k) (m:=m) j n h
  let W:=fiberSet I X a
  let P:=W.image Prod.fst
  let S:=fun p=>localSlabDirections j n I p a.1
  let e:=fun z:ActualIncidence k m=>(z.1,slabletGridShift j n z.2 a.1.1)
  ext v
  constructor
  · intro hv
    obtain ⟨z,hz,rfl⟩:=mem_image_actual.mp hv
    have hzI: z∈I:=(mem_fiberSet_actual.mp hz).1
    have hzF:coarseAffineForPair j n z=a.1:=congrArg Prod.fst (mem_fiberSet_actual.mp hz).2
    exact actualIncidences_mem.mpr ⟨mem_image_actual.mpr ⟨z,hz,rfl⟩,
      mem_image_actual.mpr ⟨z,mem_fiberSet_actual.mpr ⟨hzI,Prod.ext rfl hzF⟩,rfl⟩⟩
  · intro hv
    obtain ⟨hvP,hvS⟩:=actualIncidences_mem.mp hv
    obtain ⟨w,hw,hwp⟩:=mem_image_actual.mp hvP
    obtain ⟨z,hz,hez⟩:=mem_image_actual.mp hvS
    have hzI:z∈I:=(mem_fiberSet_actual.mp hz).1
    have hzp:z.1=v.1:=congrArg (fun v:Param (k+m)×AffineGridCode k m=>v.1) (mem_fiberSet_actual.mp hz).2
    have hzF:coarseAffineForPair j n z=a.1:=congrArg Prod.snd (mem_fiberSet_actual.mp hz).2
    have hwF:coarseAffineForPair j n w=a.1:=congrArg Prod.fst (mem_fiberSet_actual.mp hw).2
    have hzX:X z=a:=(slabletPointLabel_same (hzp.trans hwp.symm) (hzF.trans hwF.symm)).trans (mem_fiberSet_actual.mp hw).2
    exact mem_image_actual.mpr ⟨z,mem_fiberSet_actual.mpr ⟨hzI,hzX⟩,Prod.ext hzp hez⟩

lemma actual_slablet_direction_weight {k m j n h:ℕ}(I:Finset (ActualIncidence k m))
    (a:AffineGridCode k m×Param (k+m))(g:Lattice (k*m)):
    let X:=slabletPointLabel (k:=k) (m:=m) j n h
    let D:=slabletMidDirection (k:=k) (m:=m) j n h
    let W:=fiberSet I X a
    let P:=W.image Prod.fst
    let S:=fun p=>localSlabDirections j n I p a.1
    (fiberSet I (fun z=>(X z,D z)) (a,g)).card=
      ∑p∈P,((S p).filter fun u=>directionParent (j-n) h u=g).card:=by
  let X:=slabletPointLabel (k:=k) (m:=m) j n h
  let D:=slabletMidDirection (k:=k) (m:=m) j n h
  let W:=fiberSet I X a
  let P:=W.image Prod.fst
  let S:=fun p=>localSlabDirections j n I p a.1
  let S':=fun p=>(S p).filter fun u=>directionParent (j-n) h u=g
  let e:=fun z:ActualIncidence k m=>(z.1,slabletGridShift j n z.2 a.1.1)
  let V:=fiberSet I (fun z=>(X z,D z)) (a,g)
  have he:Function.Injective e:=by
    intro z w H
    change (z.1,slabletGridShift j n z.2 a.1.1)=(w.1,slabletGridShift j n w.2 a.1.1) at H
    have H0:=congrArg Prod.fst H
    have H1:=congrArg Prod.snd H
    exact Prod.ext H0 (slabletGridShift_inj j n a.1.1 H1)
  have hE:V.image e=actualIncidences P S':=by
    ext v
    constructor
    · intro hv
      obtain ⟨z,hz,rfl⟩:=mem_image_actual.mp hv
      have hzX:X z=a:=congrArg Prod.fst (mem_fiberSet_actual.mp hz).2
      have hzD:D z=g:=congrArg Prod.snd (mem_fiberSet_actual.mp hz).2
      have hzW:z∈W:=mem_fiberSet_actual.mpr ⟨(mem_fiberSet_actual.mp hz).1,hzX⟩
      have hv0:e z∈actualIncidences P S:=by rw [←actual_slablet_incidence_union I a];exact mem_image_actual.mpr ⟨z,hzW,rfl⟩
      have hDF:coarseAffineForPair j n z=a.1:=congrArg Prod.fst hzX
      have hPar:directionParent (j-n) h (e z).2=g:=by
        change directionParent (j-n) h (slabletGridShift j n z.2 a.1.1)=g
        rw [←hDF];exact hzD
      exact actualIncidences_mem.mpr ⟨(actualIncidences_mem.mp hv0).1,Finset.mem_filter.mpr ⟨(actualIncidences_mem.mp hv0).2,hPar⟩⟩
    · intro hv
      obtain ⟨hvP,hvD⟩:=actualIncidences_mem.mp hv
      have hv0:v∈actualIncidences P S:=actualIncidences_mem.mpr ⟨hvP,(Finset.mem_filter.mp hvD).1⟩
      rw [←actual_slablet_incidence_union I a] at hv0
      obtain ⟨z,hz,rfl⟩:=mem_image_actual.mp hv0
      have hzX:X z=a:=(mem_fiberSet_actual.mp hz).2
      have hDF:coarseAffineForPair j n z=a.1:=congrArg Prod.fst hzX
      have hzD:D z=g:=by
        change directionParent (j-n) h (slabletGridShift j n z.2 (coarseAffineForPair j n z).1)=g
        rw [hDF]
        exact (Finset.mem_filter.mp hvD).2
      exact mem_image_actual.mpr ⟨z,mem_fiberSet_actual.mpr ⟨(mem_fiberSet_actual.mp hz).1,Prod.ext hzX hzD⟩,rfl⟩
  change V.card=∑p∈P,(S' p).card
  rw [←Finset.card_image_of_injective V he,hE,actualIncidences_card]

/-- Exact Lemma 3.17(ii)-type inheritance for the actual union
direction family on every retained slablet. It uses protection on
the actual slablet map and comparison of retained joint multiplicities,
not hypothetical uniform child counts. -/
theorem actual_protected_slablet_union {k m j n h:ℕ}(hh:h≤j-n)
    {I T:Finset (ActualIncidence k m)}(hT:T⊆I){s C L κ:ℝ}(hC:0≤C)(hL:0<L)(hκ:0<κ)
    (hOriginal:∀p F,(p,F)∈I.image (pointSlabLabel j n)→directionGridSpread (j-n) (localSlabDirections j n I p F) s C)
    (hProtected:Protected I T (slabletPointLabel j n h) κ)
    (hComp:∀v∈T.image (fun z=>(slabletPointLabel j n h z,slabletMidDirection j n h z)),
      ∀w∈T.image (fun z=>(slabletPointLabel j n h z,slabletMidDirection j n h z)),
      ((fiberSet T (fun z=>(slabletPointLabel j n h z,slabletMidDirection j n h z)) v).card:ℝ)≤
        L*(fiberSet T (fun z=>(slabletPointLabel j n h z,slabletMidDirection j n h z)) w).card):
    ∀a∈T.image (slabletPointLabel j n h),directionGridSpread h (slabletUnionDirections j n h T a.1 a.2) s (C*L/κ):=by
  intro a ha
  let X:=slabletPointLabel (k:=k) (m:=m) j n h
  let D:=slabletMidDirection (k:=k) (m:=m) j n h
  let W:=fiberSet I X a
  let P:=W.image Prod.fst
  let S:=fun p=>localSlabDirections j n I p a.1
  let V:=slabletUnionDirections j n h T a.1 a.2
  let w:=fun g=>(fiberSet T (fun z=>(X z,D z)) (a,g)).card
  have hVN:V.Nonempty:=by
    change (actualFiberImage T X D (a.1,a.2)).Nonempty
    rw [Prod.eta]
    exact actualFiberImage_nonempty ha
  have hVeq:V=actualFiberImage T X D a:=by unfold V slabletUnionDirections;rw [Prod.eta]
  have hS:∀p∈P,directionGridSpread (j-n) (S p) s C:=by
    intro p hp
    obtain ⟨z,hz,hzp⟩:=mem_image_actual.mp hp
    have hzF:coarseAffineForPair j n z=a.1:=congrArg Prod.fst (mem_fiberSet_actual.mp hz).2
    exact hOriginal _ _ (mem_image_actual.mpr ⟨z,(mem_fiberSet_actual.mp hz).1,Prod.ext hzp hzF⟩)
  have hW:∀g∈V,0<w g∧w g≤∑p∈P,((S p).filter fun u=>directionParent (j-n) h u=g).card:=by
    intro g hg
    rw [hVeq] at hg
    obtain ⟨z,hz,hzX,hzD⟩:=actualFiberImage_mem.mp hg
    have hWG:0<w g:=Finset.card_pos.mpr ⟨z,mem_fiberSet_actual.mpr ⟨hz,Prod.ext hzX hzD⟩⟩
    refine ⟨hWG,?_⟩
    exact (fiberSet_card_le hT (fun z=>(X z,D z)) (a,g)).trans (actual_slablet_direction_weight I a g).le
  have hWC:∀u∈V,∀v∈V,(w u:ℝ)≤L*(w v:ℝ):=by
    intro u hu v hv
    rw [hVeq] at hu hv
    obtain ⟨z,hz,hzX,hzD⟩:=actualFiberImage_mem.mp hu
    obtain ⟨w,hw,hwX,hwD⟩:=actualFiberImage_mem.mp hv
    exact hComp (a,u) (mem_image_actual.mpr ⟨z,hz,Prod.ext hzX hzD⟩) (a,v) (mem_image_actual.mpr ⟨w,hw,Prod.ext hwX hwD⟩)
  have hOrigCount:W.card=∑p∈P,(S p).card:=by
    let e:=fun z:ActualIncidence k m=>(z.1,slabletGridShift j n z.2 a.1.1)
    have hInj:Function.Injective e:=by
      intro z w H
      change (z.1,slabletGridShift j n z.2 a.1.1)=(w.1,slabletGridShift j n w.2 a.1.1) at H
      have H0:=congrArg Prod.fst H
      have H1:=congrArg Prod.snd H
      exact Prod.ext H0 (slabletGridShift_inj j n a.1.1 H1)
    have HE:W.image e=actualIncidences P S:=actual_slablet_incidence_union I a
    rw [←Finset.card_image_of_injective W hInj,HE,actualIncidences_card]
  have hRetCount:(fiberSet T X a).card=∑g∈V,w g:=by rw [hVeq];exact pair_fiber_partition T X D a
  have hRet:κ*(∑p∈P,(S p).card:ℝ)≤∑g∈V,(w g:ℝ):=by
    rw [←Nat.cast_sum,←hOrigCount,←Nat.cast_sum,←hRetCount]
    exact hProtected a (mem_image_actual.mpr (mem_image_actual.mp ha))
  exact actual_protected_direction_union hh P S V hVN w hC hL hκ hS hW hWC hRet
end
end R339.CSWZ
