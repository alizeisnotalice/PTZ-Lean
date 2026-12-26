import R339.CSWZPhysicalZoomKT
import R339.CSWZSlabletRegularization
import R339.CSWZSlabletSmallDrop
import R339.CSWZSlabletDoubleCount
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

lemma incidencePointDirections_mem {k m:ℕ}{I:Finset (ActualIncidence k m)}{p:Param (k+m)}{g:Lattice (k*m)}:
    g∈incidencePointDirections I p↔(p,g)∈I:=by
  constructor
  · intro hg
    obtain ⟨z,hz,he⟩:=mem_image_actual.mp hg
    have hzp:z.1=p:=(mem_fiberSet_actual.mp hz).2
    have H:z=(p,g):=Prod.ext hzp he
    exact H ▸ (mem_fiberSet_actual.mp hz).1
  · intro hg
    exact mem_image_actual.mpr ⟨(p,g),mem_fiberSet_actual.mpr ⟨hg,rfl⟩,rfl⟩

/-- Actual physical-point-cell sum (3.37) and actual global overlap
payment. Each genuine point bucket receives the true KT zoomed estimate
and the exact fine direction multiplicity. No false disjointness of
affine images from different point buckets is assumed. -/
theorem actual_physical_bucket_sum {k m j a:ℕ}(ha:a≤j)
    (I:Finset (ActualIncidence k m))(hI:I.Nonempty)
    (hPg:GridPoints (dyScale j) (I.image Prod.fst))
    {s e loss C Hov:ℝ}(hC:0≤C)(hCbar:C≤dyScale (j-a)^(-e))(hHov:0≤Hov)
    (hPKT:LiteralGridKatzTao (dyScale j) (k:ℝ) C j (I.image Prod.fst))
    (hKT:PositiveKTAt 1 k m (j-a) s e loss)
    (T:Param (k+m)→Finset (Lattice (k*m)))(Mz Hz:ℕ)(hMz:0<Mz)
    (hCard:∀p∈I.image Prod.fst,(T p).card=Mz)
    (hDir:∀p∈I.image Prod.fst,∀g∈T p,StrictGridDirection (j-a) g)
    (hSp:∀p∈I.image Prod.fst,directionGridSpread (j-a) (T p) s (dyScale (j-a)^(-e)))
    (hChild:∀p∈I.image Prod.fst,∀g∈T p,Hz≤((incidencePointDirections I p).filter fun v=>directionParent j (j-a) v=g).card)
    (hOverlap:∀c∈I.image (fineAffineOnPair j),
      ((actualFiberImage I (fineAffineOnPair j) (fun z=>gridIndex (dyScale a) z.1) c).card:ℝ)≤Hov):
    dyScale (j-a)^loss*((I.image Prod.fst).card:ℝ)*(Mz:ℝ)*(Hz:ℝ)≤
      ((2*m+5:ℕ)^k:ℝ)*Hov*(I.image (fineAffineOnPair j)).card:=by
  let P:=I.image Prod.fst
  let X:=fun z:ActualIncidence k m=>gridIndex (dyScale a) z.1
  let Y:=fineAffineOnPair (k:=k) (m:=m) j
  let Q:=I.image X
  let W:=fun q:Lattice (k+m)=>P.filter fun p=>gridIndex (dyScale a) p=q
  let S:=incidencePointDirections I
  let K:ℝ:=((2*m+5:ℕ)^k:ℝ)
  have hW:∀q,W q⊆P:=fun _=>Finset.filter_subset _ _
  have hWn:∀q∈Q,(W q).Nonempty:=by
    intro q hq
    obtain ⟨z,hz,hzq⟩:=mem_image_actual.mp hq
    exact ⟨z.1,Finset.mem_filter.mpr ⟨mem_image_actual.mpr ⟨z,hz,rfl⟩,hzq⟩⟩
  have hA:∀q∈Q,affineGridFamily j (W q) S=actualFiberImage I X Y q:=by
    intro q hq
    ext c
    constructor
    · intro hc
      obtain ⟨p,hp,g,hg,rfl⟩:=affineGridFamily_mem.mp hc
      exact actualFiberImage_mem.mpr ⟨(p,g),incidencePointDirections_mem.mp hg,(Finset.mem_filter.mp hp).2,rfl⟩
    · intro hc
      obtain ⟨z,hz,hX,rfl⟩:=actualFiberImage_mem.mp hc
      exact affineGridFamily_mem.mpr ⟨z.1,Finset.mem_filter.mpr ⟨mem_image_actual.mpr ⟨z,hz,rfl⟩,hX⟩,z.2,incidencePointDirections_mem.mpr (by cases z;exact hz),rfl⟩
  have hEach:∀q∈Q,dyScale (j-a)^loss*((W q).card:ℝ)*(Mz:ℝ)*(Hz:ℝ)≤K*(actualFiberImage I X Y q).card:=by
    intro q hq
    have H:=actual_physical_zoom_KT_gain ha hPg (hW q) (hWn q hq) (gridCenter (dyScale a) q)
      (fun p hp=>congrArg (gridCenter (dyScale a)) (Finset.mem_filter.mp hp).2)
      hC hCbar hPKT hKT S T Mz Hz hMz (fun p hp=>hCard p (hW q hp)) (fun p hp=>hDir p (hW q hp))
      (fun p hp=>hSp p (hW q hp)) (fun p hp g hg=>hChild p (hW q hp) g hg)
    rwa [hA q hq] at H
  have hPart:P.card=∑q∈Q,(W q).card:=Finset.card_eq_sum_card_fiberwise (f:=gridIndex (dyScale a)) (fun p hp=>by
    obtain ⟨z,hz,rfl⟩:=mem_image_actual.mp hp
    exact mem_image_actual.mpr ⟨z,hz,rfl⟩)
  have hL:dyScale (j-a)^loss*(P.card:ℝ)*(Mz:ℝ)*(Hz:ℝ)≤K*(∑q∈Q,((actualFiberImage I X Y q).card:ℝ)):=by
    rw [hPart,Nat.cast_sum]
    simp_rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_le_sum hEach
  exact hL.trans ((mul_le_mul_of_nonneg_left (actual_sum_fiber_upper I X Y hOverlap) (by unfold K;positivity)).trans_eq (by ring))
end
end R339.CSWZ
