import R339.CSWZSlabletAffineNeighborhood
import R339.CSWZFurstRecursiveScalar
import R339.CSWZSlabletIncidences
import R339.CSWZSlabletDoubleCount
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 3500000

def slabletPointLabel {k m:ℕ}(j n h:ℕ)(z:ActualIncidence k m):AffineGridCode k m×Param (k+m):=
  (coarseAffineForPair j n z,snap (dyScale h) (slabletLocalPoint j n z))

def slabletMidDirection {k m:ℕ}(j n h:ℕ)(z:ActualIncidence k m):Lattice (k*m):=
  directionParent (j-n) h (slabletGridShift j n z.2 (coarseAffineForPair j n z).1)

def slabletMidAffine {k m:ℕ}(j n h:ℕ)(z:ActualIncidence k m):AffineGridCode k m:=
  affineCodeParent j (n+h) (affinePairCode j z.1 z.2)

lemma slabletMidAffine_parent {k m j n h:ℕ}(z:ActualIncidence k m):
    affineCodeParent (n+h) n (slabletMidAffine j n h z)=coarseAffineForPair j n z:=by
  unfold slabletMidAffine coarseAffineForPair affineCodeParent
  exact Prod.ext (directionParent_nested (Nat.le_add_right n h) _) (directionParent_nested (Nat.le_add_right n h) _)

lemma slabletMidDirection_strict {k m j n h:ℕ}(hn:n≤j)(z:ActualIncidence k m):
    StrictGridDirection h (slabletMidDirection j n h z):=
  strictGridDirection_parent _ (slabletShift_parent_strict hn z.2)

def slabletAffineShift {k m:ℕ}(n h:ℕ)(F c:AffineGridCode k m):AffineGridCode k m:=
  (slabletGridShift (n+h) n c.1 F.1,slabletGridShift (n+h) n c.2 F.2)

lemma slabletAffineShift_inj {k m:ℕ}(n h:ℕ)(F:AffineGridCode k m):
    Function.Injective (slabletAffineShift n h F):=by
  intro c c' hc
  exact Prod.ext (slabletGridShift_inj _ _ _ (congrArg Prod.fst hc)) (slabletGridShift_inj _ _ _ (congrArg Prod.snd hc))

/-- Fixed multiplicity of true intermediate affine labels over
a genuine (coarse slab, normalized slablet, normalized direction)
triple. This is the geometric input to counting (3.36). -/
theorem actual_slablet_mid_multiplicity {k m j n h:ℕ}(hn:n≤j)(hh:h≤j-n)
    (I:Finset (ActualIncidence k m))(hP:∀z∈I,z.1∈unitCube (k+m))
    (a:AffineGridCode k m×Param (k+m))(g:Lattice (k*m)):
    (actualFiberImage I (fun z=>(slabletPointLabel j n h z,slabletMidDirection j n h z))
      (slabletMidAffine j n h) (a,g)).card≤(4*m+5)^k:=by
  let A:=actualFiberImage I (fun z=>(slabletPointLabel j n h z,slabletMidDirection j n h z))
      (slabletMidAffine j n h) (a,g)
  let f:=slabletAffineShift n h a.1
  let c:=affinePairCode h a.2 g
  have hSub:A.image f⊆affineCoarseNeighbors (2*m+2:ℕ) c:=by
    intro v hv
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨z,hz,hX,he⟩:=actualFiberImage_mem.mp hb
    have hA:slabletPointLabel j n h z=a:=congrArg Prod.fst hX
    have hD:slabletMidDirection j n h z=g:=congrArg Prod.snd hX
    have hF:coarseAffineForPair j n z=a.1:=congrArg Prod.fst hA
    have hp:snap (dyScale h) (slabletLocalPoint j n z)=a.2:=congrArg Prod.snd hA
    have H:=slablet_parent_near hn hh z (hP z hz)
    have HE:=slabletFineAffine_parent_exact hn hh z
    change affineCodeParent (j-n) h (slabletFineAffine j n z)=slabletAffineShift n h (coarseAffineForPair j n z) (slabletMidAffine j n h z) at HE
    change affineCodeParent (j-n) h (slabletFineAffine j n z)∈
      affineCoarseNeighbors (2*m+2:ℕ) (affinePairCode h (snap (dyScale h) (slabletLocalPoint j n z)) (slabletMidDirection j n h z)) at H
    rw [HE,hF,hp,hD,he] at H
    exact H
  rw [←Finset.card_image_of_injective A (slabletAffineShift_inj n h a.1)]
  refine (Finset.card_le_card hSub).trans_eq ?_
  rw [affineCoarseNeighbors_card (by positivity)]
  congr 1
  omega

end
end R339.CSWZ
