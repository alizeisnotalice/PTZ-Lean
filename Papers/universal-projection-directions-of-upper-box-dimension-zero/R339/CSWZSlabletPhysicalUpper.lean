import R339.CSWZSlabletUnionShadings
import R339.CSWZSlabletPhysicalRecovery
import R339.CSWZSlabletSmallDrop
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4500000

/-- Transfer the actual local intermediate affine gain into a bound
for the number of true physical cells of a full fine affine fiber
(CSWZ II (3.36)). All local direction, affine and slablet counts are
images of the same retained incidence family; the genuine geometry
supplies both multiplicity constants. -/
theorem actual_mid_gain_physical_upper {k m j n h:ℕ}(hn:n≤j)(hh:h≤j-n)
    (I:Finset (ActualIncidence k m))(hP:∀z∈I,z.1∈unitCube (k+m))
    (hD:∀z∈I,StrictGridDirection j z.2)
    {M K L g:ℝ}(hM:0<M)(hK:0≤K)(hL:0≤L)(hg:0<g)
    (hDirection:∀F∈I.image (coarseAffineForPair j n),∀x∈actualSlabletPoints j n h I F,
      ((slabletUnionDirections j n h I F x).card:ℝ)≤K*M)
    (hGain:∀F∈I.image (coarseAffineForPair j n),
      g*((actualSlabletPoints j n h I F).card:ℝ)*M≤
        (actualFiberImage I (coarseAffineForPair j n) (slabletMidAffine j n h) F).card)
    (hComp:∀F∈I.image (coarseAffineForPair j n),
      let T:=fiberSet I (coarseAffineForPair j n) F
      let X:=fun z:ActualIncidence k m=>snap (dyScale h) (slabletLocalPoint j n z)
      ∀b∈T.image (slabletMidAffine j n h),∀c∈T.image (slabletMidAffine j n h),
        ((actualFiberImage T (slabletMidAffine j n h) X b).card:ℝ)≤
          L*(actualFiberImage T (slabletMidAffine j n h) X c).card):
    ∀c∈I.image (fineAffineOnPair j),
      ((actualFiberImage I (fineAffineOnPair j) (fun z=>gridIndex (dyScale h) z.1) c).card:ℝ)≤
        ((2*m+5:ℕ)^(k+m):ℝ)*L*((4*m+5:ℕ)^k:ℝ)*K/g:=by
  intro c hc
  obtain ⟨z,hz,hzc⟩:=Finset.mem_image.mp hc
  let F:=coarseAffineForPair j n z
  let b:=slabletMidAffine j n h z
  let T:=fiberSet I (coarseAffineForPair j n) F
  let X:=fun z:ActualIncidence k m=>snap (dyScale h) (slabletLocalPoint j n z)
  let D:=slabletMidDirection (k:=k) (m:=m) j n h
  let Y:=slabletMidAffine (k:=k) (m:=m) j n h
  have hF:F∈I.image (coarseAffineForPair j n):=Finset.mem_image_of_mem _ hz
  have hzT:z∈T:=mem_fiberSet_actual.mpr ⟨hz,rfl⟩
  have hTN:T.Nonempty:=⟨z,hzT⟩
  have hb:b∈T.image Y:=Finset.mem_image_of_mem _ hzT
  have hXT:T.image X=actualSlabletPoints j n h I F:=rfl
  have hYT:T.image Y=actualFiberImage I (coarseAffineForPair j n) Y F:=by
    ext b
    constructor
    · intro hb
      obtain ⟨z,hz,he⟩:=mem_image_actual.mp hb
      exact actualFiberImage_mem.mpr ⟨z,(mem_fiberSet_actual.mp hz).1,(mem_fiberSet_actual.mp hz).2,he⟩
    · intro hb
      obtain ⟨z,hz,hF,he⟩:=actualFiberImage_mem.mp hb
      exact mem_image_actual.mpr ⟨z,mem_fiberSet_actual.mpr ⟨hz,hF⟩,he⟩
  have hTD:∀x∈T.image X,actualFiberImage T X D x=slabletUnionDirections j n h I F x:=by
    intro x hx
    ext u
    constructor
    · intro hu
      obtain ⟨w,hw,hx',he⟩:=actualFiberImage_mem.mp hu
      exact actualFiberImage_mem.mpr ⟨w,(mem_fiberSet_actual.mp hw).1,Prod.ext (mem_fiberSet_actual.mp hw).2 hx',he⟩
    · intro hu
      obtain ⟨w,hw,he,hu⟩:=actualFiberImage_mem.mp hu
      exact actualFiberImage_mem.mpr ⟨w,mem_fiberSet_actual.mpr ⟨hw,congrArg Prod.fst he⟩,congrArg Prod.snd he,hu⟩
  have hGeom:∀x∈T.image X,∀u∈actualFiberImage T X D x,
      ((actualFiberImage T (fun w=>(X w,D w)) Y (x,u)).card:ℝ)≤((4*m+5:ℕ)^k:ℝ):=by
    intro x hx u hu
    have HS:actualFiberImage T (fun w=>(X w,D w)) Y (x,u)⊆
        actualFiberImage I (fun w=>(slabletPointLabel j n h w,slabletMidDirection j n h w)) Y ((F,x),u):=by
      intro a ha
      obtain ⟨w,hw,he,hval⟩:=actualFiberImage_mem.mp ha
      exact actualFiberImage_mem.mpr ⟨w,(mem_fiberSet_actual.mp hw).1,
        Prod.ext (Prod.ext (mem_fiberSet_actual.mp hw).2 (congrArg Prod.fst he)) (congrArg (fun v:Param (k+m)×Lattice (k*m)=>v.2) he),hval⟩
    exact_mod_cast (Finset.card_le_card HS).trans (actual_slablet_mid_multiplicity hn hh I hP (F,x) u)
  have hPop:=actual_popular_slablet_bound T hTN X D Y hM hK (by positivity:0≤((4*m+5:ℕ)^k:ℝ)) hL hg
    (fun x hx=>by rw [hTD x hx];exact hDirection F hF x (hXT ▸ hx))
    hGeom (by rw [hXT,hYT];exact hGain F hF) (hComp F hF) b hb
  let V:=fiberSet I (fineAffineOnPair j) c
  have hV:∀w∈V,coarseAffineForPair j n w=F:=by
    intro w hw
    exact congrArg (affineCodeParent j n) ((mem_fiberSet_actual.mp hw).2.trans hzc.symm)
  have hVY:∀w∈V,Y w=b:=by
    intro w hw
    exact congrArg (affineCodeParent j (n+h)) ((mem_fiberSet_actual.mp hw).2.trans hzc.symm)
  have hFX:V.image X⊆actualFiberImage T Y X b:=by
    intro x hx
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx
    exact actualFiberImage_mem.mpr ⟨w,mem_fiberSet_actual.mpr ⟨(mem_fiberSet_actual.mp hw).1,hV w hw⟩,hVY w hw,rfl⟩
  have hFdir:gridCenter (dyScale n) F.1∈unitCube (k*m):=
    strictGridDirection_unit (strictGridDirection_parent z.2 (hD z hz))
  have hCell:=actual_slablet_physical_cell_count (h:=h) V F hV hFdir
  have HE:(V.image X).card=(V.image (fun w=>gridIndex (dyScale h) (slabletLocalPoint j n w))).card:=by
    let G:=fun z:ActualIncidence k m=>gridIndex (dyScale h) (slabletLocalPoint j n z)
    have H:V.image X=(V.image G).image (gridCenter (dyScale h)):=by
      ext x
      constructor
      · intro hx
        obtain ⟨z,hz,rfl⟩:=mem_image_actual.mp hx
        exact mem_image_actual.mpr ⟨G z,mem_image_actual.mpr ⟨z,hz,rfl⟩,rfl⟩
      · intro hx
        obtain ⟨v,hv,rfl⟩:=mem_image_actual.mp hx
        obtain ⟨z,hz,rfl⟩:=mem_image_actual.mp hv
        exact mem_image_actual.mpr ⟨z,hz,rfl⟩
    rw [H,Finset.card_image_of_injective _ (gridCenter_injective (dyScale_pos h))]
  have hPhys:((actualFiberImage I (fineAffineOnPair j) (fun z=>gridIndex (dyScale h) z.1) c).card:ℝ)≤
      ((2*m+5:ℕ)^(k+m):ℝ)*((V.image X).card:ℝ):=by
    rw [HE]
    have H:(actualFiberImage I (fineAffineOnPair j) (fun z=>gridIndex (dyScale h) z.1) c)=V.image (fun z=>gridIndex (dyScale h) z.1):=by
      ext u
      constructor
      · intro hu
        obtain ⟨z,hz,hzc,hu⟩:=actualFiberImage_mem.mp hu
        exact mem_image_actual.mpr ⟨z,mem_fiberSet_actual.mpr ⟨hz,hzc⟩,hu⟩
      · intro hu
        obtain ⟨z,hz,hu⟩:=mem_image_actual.mp hu
        exact actualFiberImage_mem.mpr ⟨z,(mem_fiberSet_actual.mp hz).1,(mem_fiberSet_actual.mp hz).2,hu⟩
    rw [H]
    exact_mod_cast hCell
  calc
    _≤((2*m+5:ℕ)^(k+m):ℝ)*((actualFiberImage T Y X b).card:ℝ):=
      hPhys.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hFX) (by positivity))
    _≤_:=mul_le_mul_of_nonneg_left hPop (by positivity) |>.trans_eq (by ring)
end
end R339.CSWZ
