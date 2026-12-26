import R339.CSWZSlabletMidGeometry
import R339.CSWZSlabletLocalShadings
import R339.CSWZBoundedLocalGains
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4000000

def slabletUnionDirections {k m:ℕ}(j n h:ℕ)(I:Finset (ActualIncidence k m))(F:AffineGridCode k m)(x:Param (k+m)):Finset (Lattice (k*m)):=
  actualFiberImage I (slabletPointLabel j n h) (slabletMidDirection j n h) (F,x)

lemma slabletPointLabel_mem {k m j n h:ℕ}{I:Finset (ActualIncidence k m)}{F:AffineGridCode k m}{x:Param (k+m)}:
    (F,x)∈I.image (slabletPointLabel j n h)↔x∈actualSlabletPoints j n h I F:=by
  constructor
  · intro hx
    obtain ⟨z,hz,he⟩:=Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨z,mem_fiberSet_actual.mpr ⟨hz,congrArg Prod.fst he⟩,congrArg Prod.snd he⟩
  · intro hx
    obtain ⟨z,hz,he⟩:=Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨z,(mem_fiberSet_actual.mp hz).1,Prod.ext (mem_fiberSet_actual.mp hz).2 he⟩

/-- Genuine union of normalized intermediate directions over each
occupied anisotropic slablet, NOT an arbitrarily chosen original
point's direction set. This preserves exactly the union needed for
CSWZ II (3.39). -/
theorem actual_union_slablet_shadings {k m j n h:ℕ}(hn:n≤j)(hh:h≤j-n)
    (I:Finset (ActualIncidence k m))(hP:∀z∈I,z.1∈unitCube (k+m))
    (F:AffineGridCode k m)(M:ℕ)(hM:0<M){s C K:ℝ}(hC:0≤C)(hK:0≤K)
    (hCard:∀x∈actualSlabletPoints j n h I F,M≤(slabletUnionDirections j n h I F x).card∧
      ((slabletUnionDirections j n h I F x).card:ℝ)≤K*M)
    (hSp:∀x∈actualSlabletPoints j n h I F,directionGridSpread h (slabletUnionDirections j n h I F x) s C):
    let P:=actualSlabletPoints j n h I F
    let A:=actualFiberImage I (coarseAffineForPair j n) (slabletMidAffine j n h) F
    ∃S:Param (k+m)→Finset (Lattice (k*m)),
      (∀x∈P,(S x).card=M)∧(∀x∈P,∀g∈S x,StrictGridDirection h g)∧
      (∀x∈P,directionGridSpread h (S x) s (K*C))∧
      (affineGridFamily h P S).card≤(4*m+5)^k*A.card:=by
  let P:=actualSlabletPoints j n h I F
  let V:=slabletUnionDirections j n h I F
  let A:=actualFiberImage I (coarseAffineForPair j n) (slabletMidAffine j n h) F
  have hChoose:∀x:Param (k+m),∃W:Finset (Lattice (k*m)),x∈P→W⊆V x∧W.card=M:=by
    intro x
    by_cases hx:x∈P
    · obtain ⟨W,hW,hWc⟩:=Finset.exists_subset_card_eq (hCard x hx).1
      exact ⟨W,fun _=>⟨hW,hWc⟩⟩
    · exact ⟨∅,fun H=>(hx H).elim⟩
  choose S hS using hChoose
  have hSub:∀x∈P,S x⊆V x:=fun x hx=>(hS x hx).1
  have hSc:∀x∈P,(S x).card=M:=fun x hx=>(hS x hx).2
  have hSd:∀x∈P,∀g∈S x,StrictGridDirection h g:=by
    intro x hx g hg
    obtain ⟨z,hz,hX,he⟩:=actualFiberImage_mem.mp (hSub x hx hg)
    rw [←he]
    exact slabletMidDirection_strict (k:=k) (m:=m) hn z
  have hSs:∀x∈P,directionGridSpread h (S x) s (K*C):=by
    intro x hx
    apply directionGridSpread_restrict hC (hSub x hx) K hK _ (hSp x hx)
    rw [hSc x hx]
    exact (hCard x hx).2
  refine ⟨S,hSc,hSd,hSs,?_⟩
  let N:=fun c:AffineGridCode k m=>affineCoarseNeighbors (2*m+2:ℕ) (slabletAffineShift n h F c)
  have hCov:affineGridFamily h P S⊆A.biUnion N:=by
    intro c hc
    obtain ⟨x,hx,g,hg,rfl⟩:=affineGridFamily_mem.mp hc
    obtain ⟨z,hz,hX,he⟩:=actualFiberImage_mem.mp (hSub x hx hg)
    have hF:coarseAffineForPair j n z=F:=congrArg Prod.fst hX
    have hx':snap (dyScale h) (slabletLocalPoint j n z)=x:=congrArg Prod.snd hX
    have H:=slablet_parent_near hn hh z (hP z hz)
    have HE:=slabletFineAffine_parent_exact hn hh z
    change affineCodeParent (j-n) h (slabletFineAffine j n z)=slabletAffineShift n h (coarseAffineForPair j n z) (slabletMidAffine j n h z) at HE
    change affineCodeParent (j-n) h (slabletFineAffine j n z)∈
      affineCoarseNeighbors (2*m+2:ℕ) (affinePairCode h (snap (dyScale h) (slabletLocalPoint j n z)) (slabletMidDirection j n h z)) at H
    rw [HE,hF,hx',he] at H
    exact Finset.mem_biUnion.mpr ⟨slabletMidAffine j n h z,actualFiberImage_mem.mpr ⟨z,hz,hF,rfl⟩,affineCoarseNeighbors_symm H⟩
  have hN:∀c∈A,(N c).card=(4*m+5)^k:=by
    intro c hc
    unfold N
    rw [affineCoarseNeighbors_card (by positivity)]
    congr 1
    omega
  calc
    _≤∑c∈A,(N c).card:=(Finset.card_le_card hCov).trans Finset.card_biUnion_le
    _=∑_c∈A,(4*m+5)^k:=Finset.sum_congr rfl hN
    _=_:=by simp;ring

/-- The actual sparse local affine gain (3.39), with all slablet
families in the fixed bounded anisotropic chart and point-dependent
union direction shadings. -/
theorem actual_slablet_sparse_mid_gain {k m:ℕ}(hk:0 < k)(hm:0 < m)
    {s η t:ℝ}(hs:0<s)(hs1:s≤1)(hη:0<η)(ht:0<t)(htk:t<(k:ℝ))
    (hKT:PositiveKTFurst 1 k m s η):
    ∃ε ρ:ℝ,0<ε∧0<ρ∧ρ<η∧∃J:ℕ,∀j n h:ℕ,n≤j→h≤j-n→J≤h→
    ∀I:Finset (ActualIncidence k m),(∀z∈I,z.1∈unitCube (k+m))→
    ∀F∈I.image (coarseAffineForPair j n),∀M:ℕ,0<M→∀C K:ℝ,0≤C→0≤K→K*C≤dyScale h^(-ε)→
    (∀x∈actualSlabletPoints j n h I F,M≤(slabletUnionDirections j n h I F x).card∧
      ((slabletUnionDirections j n h I F x).card:ℝ)≤K*M)→
    (∀x∈actualSlabletPoints j n h I F,directionGridSpread h (slabletUnionDirections j n h I F x) s C)→
    ((actualSlabletPoints j n h I F).card:ℝ)≤dyScale h^(-t)→
    LiteralGridKatzTao (dyScale h) (k:ℝ) (dyScale h^(-ε)) h (actualSlabletPoints j n h I F)→
    dyScale h^(η-ρ)*((actualSlabletPoints j n h I F).card:ℝ)*(M:ℝ)≤
      ((4*m+5:ℕ)^k:ℝ)*(actualFiberImage I (coarseAffineForPair j n) (slabletMidAffine j n h) F).card:=by
  obtain ⟨ε,ρ,hε,hρ,hρη,J,H⟩:=actual_bounded_sparse_gain hk hm hs hs1 hη ht htk hKT (m+2)
  refine ⟨ε,ρ,hε,hρ,hρη,J,?_⟩
  intro j n h hn hh hj I hP F hF M hM C K hC hK hKC hCard hSp hSize hPKT
  let P:=actualSlabletPoints j n h I F
  obtain ⟨S,hS,hSd,hSs,hCount⟩:=actual_union_slablet_shadings hn hh I hP F M hM hC hK hCard hSp
  have hPN:P.Nonempty:=by
    obtain ⟨z,hz,hzF⟩:=Finset.mem_image.mp hF
    exact (show (fiberSet I (coarseAffineForPair j n) F).Nonempty from ⟨z,mem_fiberSet_actual.mpr ⟨hz,hzF⟩⟩).image _
  have hPG:=actualSlabletPoints_grid (j:=j) (n:=n) (h:=h) I F
  have hBox:=actualSlabletPoints_box hn I hP F (h:=h)
  have HG:=H h hj P hPN hPG hBox hSize hPKT M hM S hS hSd (fun x hx=>directionGridSpread_mono_constant hKC (hSs x hx))
  exact HG.trans (by exact_mod_cast hCount)
end
end R339.CSWZ
