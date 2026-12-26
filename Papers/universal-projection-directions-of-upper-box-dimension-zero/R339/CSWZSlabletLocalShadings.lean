import R339.CSWZSlabletCoarseDirections
import R339.CSWZBoundedUnitCharts
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4500000

def actualSlabletPoints {k m:ℕ}(j n h:ℕ)(I:Finset (ActualIncidence k m))(F:AffineGridCode k m):Finset (Param (k+m)):=
  (fiberSet I (coarseAffineForPair j n) F).image (fun z=>snap (dyScale h) (slabletLocalPoint j n z))

def actualSlabletDirectionsAt {k m:ℕ}(j n h:ℕ)(I:Finset (ActualIncidence k m))(p:Param (k+m))(F:AffineGridCode k m):Finset (Lattice (k*m)):=
  (localSlabDirections j n I p F).image (directionParent (j-n) h)

lemma actualSlabletPoints_grid {k m j n h:ℕ}(I:Finset (ActualIncidence k m))(F:AffineGridCode k m):
    GridPoints (dyScale h) (actualSlabletPoints j n h I F):=by
  intro x hx
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hx
  exact ⟨gridIndex _ (slabletLocalPoint j n z),rfl⟩

lemma actualSlabletPoints_sparse {k m j n J a:ℕ}(I:Finset (ActualIncidence k m))(F:AffineGridCode k m):
    actualSlabletPoints j n (sparseScale (j-n) J a) I F=
      sparseGridPoints I (j-n) J a (coarseAffineForPair j n) (slabletLocalPoint j n) F:=rfl

lemma actualSlabletPoints_box {k m j n h:ℕ}(hn:n ≤ j)
    (I:Finset (ActualIncidence k m))(hP:∀z∈I,z.1∈unitCube (k+m))(F:AffineGridCode k m):
    ∀x∈actualSlabletPoints j n h I F,∀i,|x i| ≤ ((m+2:ℕ):ℝ):=by
  intro x hx i
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hx
  have hzI:z∈I:=(mem_fiberSet_actual.mp hz).1
  let p:=slabletLocalPoint j n z
  have H:∀i,|p i| ≤ (m:ℝ)+1:=by
    intro i
    refine Fin.addCases (fun a=>slabletLocalPoint_left_box hn z (hP z hzI) a) (fun a=>?_) i
    unfold p slabletLocalPoint
    rw [slabletMap_right]
    have H:=hP z hzI (Fin.natAdd k a)
    rw [abs_of_nonneg H.1]
    linarith only [H.2,Nat.cast_nonneg (α:=ℝ) m]
  have hD:|snap (dyScale h) p i-p i| ≤ dyScale h:=
    (dist_le_pi_dist (snap (dyScale h) p) p i).trans (by rw [dist_comm];exact snap_dist (dyScale_pos h) p)
  have hD1:=dyScale_le_one h
  change |snap (dyScale h) p i| ≤ _
  rw [←sub_add_cancel (snap (dyScale h) p i) (p i)]
  exact (abs_add_le _ _).trans (by push_cast;linarith only [H i,hD,hD1])

/-- Actual normalized slablet point and direction labels determine
a genuine original incidence whose coarse affine label lies within
a fixed dimensional neighborhood. Choosing a representative point
for each occupied slablet causes no extra point multiplicity. -/
theorem actual_local_slablet_shadings {k m j n h:ℕ}(hn:n ≤ j)(hh:h ≤ j-n)
    (I:Finset (ActualIncidence k m))(hP:∀z∈I,z.1∈unitCube (k+m))
    (F:AffineGridCode k m)(M:ℕ)(hM:0 < M){γ C K:ℝ}(hC:0 ≤ C)(hK:0 ≤ K)
    (hCard:∀p,(p,F)∈I.image (pointSlabLabel j n)→
        M ≤ (actualSlabletDirectionsAt j n h I p F).card∧
        ((actualSlabletDirectionsAt j n h I p F).card:ℝ) ≤ K*M)
    (hSp:∀p,(p,F)∈I.image (pointSlabLabel j n)→
        directionGridSpread h (actualSlabletDirectionsAt j n h I p F) γ C):
    let P:=actualSlabletPoints j n h I F
    let A:=(fiberSet I (coarseAffineForPair j n) F).image (fun z=>affineCodeParent j (n+h) (affinePairCode j z.1 z.2))
    ∃S:Param (k+m)→Finset (Lattice (k*m)),
      (∀p∈P,(S p).card=M)∧(∀p∈P,∀g∈S p,StrictGridDirection h g)∧
      (∀p∈P,directionGridSpread h (S p) γ (K*C))∧
      (affineGridFamily h P S).card ≤ (4*m+5)^k*A.card:=by
  let P:=actualSlabletPoints j n h I F
  let A:=(fiberSet I (coarseAffineForPair j n) F).image (fun z=>affineCodeParent j (n+h) (affinePairCode j z.1 z.2))
  have hRep:∀p:Param (k+m),∃z:ActualIncidence k m,p∈P→
    z∈I∧coarseAffineForPair j n z=F∧snap (dyScale h) (slabletLocalPoint j n z)=p:=by
    intro p
    by_cases hp:p∈P
    · obtain ⟨z,hz,he⟩:=Finset.mem_image.mp hp
      exact ⟨z,fun _=>⟨(mem_fiberSet_actual.mp hz).1,(mem_fiberSet_actual.mp hz).2,he⟩⟩
    · exact ⟨0,fun H=>(hp H).elim⟩
  choose z0 hRep using hRep
  let V:=fun p=>actualSlabletDirectionsAt j n h I (z0 p).1 F
  have hPF:∀p∈P,((z0 p).1,F)∈I.image (pointSlabLabel j n):=fun p hp=>
    Finset.mem_image.mpr ⟨z0 p,(hRep p hp).1,Prod.ext rfl (hRep p hp).2.1⟩
  have hChoose:∀p:Param (k+m),∃S:Finset (Lattice (k*m)),p∈P→S⊆V p∧S.card=M:=by
    intro p
    by_cases hp:p∈P
    · obtain ⟨S,hS,hSc⟩:=Finset.exists_subset_card_eq (hCard _ (hPF p hp)).1
      exact ⟨S,fun _=>⟨hS,hSc⟩⟩
    · exact ⟨∅,fun H=>(hp H).elim⟩
  choose S hS using hChoose
  have hSub:∀p∈P,S p⊆V p:=fun p hp=>(hS p hp).1
  have hSc:∀p∈P,(S p).card=M:=fun p hp=>(hS p hp).2
  have hSstrict:∀p∈P,∀g∈S p,StrictGridDirection h g:=by
    intro p hp g hg
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp (hSub p hp hg)
    exact strictGridDirection_parent v (localSlabDirections_strict hn I _ _ v hv)
  have hSsp:∀p∈P,directionGridSpread h (S p) γ (K*C):=by
    intro p hp
    apply directionGridSpread_restrict hC (hSub p hp) K hK _ (hSp _ (hPF p hp))
    rw [hSc p hp]
    exact (hCard _ (hPF p hp)).2
  refine ⟨S,hSc,hSstrict,hSsp,?_⟩
  let f:=fun c:AffineGridCode k m=>(slabletGridShift (n+h) n c.1 F.1,slabletGridShift (n+h) n c.2 F.2)
  let N:=fun c:AffineGridCode k m=>affineCoarseNeighbors (2*m+2:ℕ) (f c)
  have hCover:affineGridFamily h P S⊆A.biUnion N:=by
    intro c hc
    obtain ⟨p,hp,g,hg,rfl⟩:=affineGridFamily_mem.mp hc
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp (hSub p hp hg)
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hv
    have hzp:z.1=(z0 p).1:=congrArg (fun v:Param (k+m)×AffineGridCode k m=>v.1) (mem_fiberSet_actual.mp hz).2
    have hzF:coarseAffineForPair j n z=F:=congrArg Prod.snd (mem_fiberSet_actual.mp hz).2
    have hzI:z∈I:=(mem_fiberSet_actual.mp hz).1
    have hLoc:slabletLocalPoint j n z=slabletLocalPoint j n (z0 p):=by
      unfold slabletLocalPoint
      rw [hzF,(hRep p hp).2.1,hzp]
    let c:=affineCodeParent j (n+h) (affinePairCode j z.1 z.2)
    have hc:c∈A:=Finset.mem_image.mpr ⟨z,mem_fiberSet_actual.mpr ⟨hzI,hzF⟩,rfl⟩
    have H:=slablet_parent_near hn hh z (hP z hzI)
    have HE:=slabletFineAffine_parent_exact hn hh z
    dsimp only at H HE
    rw [hzF,hLoc,(hRep p hp).2.2] at H
    rw [hzF] at HE
    change affineCodeParent (j-n) h (slabletFineAffine j n z)=f c at HE
    rw [HE] at H
    exact Finset.mem_biUnion.mpr ⟨c,hc,affineCoarseNeighbors_symm H⟩
  have hN:∀c∈A,(N c).card=(4*m+5)^k:=by
    intro c hc
    unfold N
    rw [affineCoarseNeighbors_card (by positivity)]
    have HE:(2*((2*m+2:ℕ):ℤ)+1).toNat=4*m+5:=by omega
    rw [HE]
  calc
    _ ≤ ∑c∈A,(N c).card:=(Finset.card_le_card hCover).trans Finset.card_biUnion_le
    _=∑_c∈A,(4*m+5)^k:=Finset.sum_congr rfl hN
    _=_:=by simp;ring
end
end R339.CSWZ
