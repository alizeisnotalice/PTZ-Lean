import R339.CSWZGoodDirectionFibers
import R339.CSWZJointTreeRegularization
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 800000

abbrev ActualIncidence (k m:ℕ):=Param (k+m)×Lattice (k*m)

def actualIncidences {k m:ℕ}(P:Finset (Param (k+m)))(S:Param (k+m)→Finset (Lattice (k*m))):Finset (ActualIncidence k m):=
  P.biUnion fun p=>(S p).image (fun g=>(p,g))

lemma actualIncidences_mem {k m:ℕ}{P:Finset (Param (k+m))}{S:Param (k+m)→Finset (Lattice (k*m))}
    {z:ActualIncidence k m}:z∈actualIncidences P S↔z.1∈P∧z.2∈S z.1:=by
  obtain ⟨p,g⟩:=z
  constructor
  · intro hz
    obtain ⟨q,hq,hz⟩:=Finset.mem_biUnion.mp hz
    obtain ⟨v,hv,he⟩:=Finset.mem_image.mp hz
    have hp:q=p:=congrArg Prod.fst he
    have hg:v=g:=congrArg Prod.snd he
    exact ⟨hp ▸ hq,hp ▸ (hg ▸ hv)⟩
  · rintro ⟨hp,hg⟩
    exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_image.mpr ⟨g,hg,rfl⟩⟩

lemma actualIncidences_card {k m:ℕ}(P:Finset (Param (k+m)))(S:Param (k+m)→Finset (Lattice (k*m))):
    (actualIncidences P S).card=∑p∈P,(S p).card:=by
  unfold actualIncidences
  rw [Finset.card_biUnion]
  · apply Finset.sum_congr rfl
    intro p hp
    exact Finset.card_image_of_injective _ (fun _ _ h=>congrArg Prod.snd h)
  · intro p hp q hq hpq
    change Disjoint ((S p).image (fun g=>(p,g))) ((S q).image (fun g=>(q,g)))
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨v,hv,he⟩:=Finset.mem_image.mp hz'
    exact hpq (congrArg Prod.fst he).symm

lemma incidence_point_fiber_card {k m:ℕ}(P:Finset (Param (k+m)))(S:Param (k+m)→Finset (Lattice (k*m)))
    (p:Param (k+m))(hp:p∈P):
    (fiberSet (actualIncidences P S) Prod.fst p).card=(S p).card:=by
  have H:fiberSet (actualIncidences P S) Prod.fst p=(S p).image (fun g=>(p,g)):=by
    ext z
    simp only [fiberSet,Finset.mem_filter,actualIncidences_mem,Finset.mem_image]
    constructor
    · rintro ⟨⟨hz,hzg⟩,he⟩
      exact ⟨z.2,by simpa only [he] using hzg,Prod.ext he.symm rfl⟩
    · rintro ⟨g,hg,rfl⟩
      exact ⟨⟨hp,hg⟩,rfl⟩
  rw [H,Finset.card_image_of_injective _ (fun _ _ h=>congrArg Prod.snd h)]

lemma actual_cluster_card_sum {I A:Type*}(W:Finset I)(f:I→A)(L:Finset A)
    (h:∀z∈W,f z∈L):W.card=∑a∈L,(clusterFiber W f a).card:=by
  have H:=Finset.card_eq_sum_card_fiberwise (f:=f) h
  rw [H]
  apply Finset.sum_congr rfl
  intro a ha
  congr 1

/-- For one fixed point and one coarse slope cell, there are at most
a fixed dimensional number of coarse affine cells. Select the most
popular exact affine label, preserving a fixed fraction of the
actual fine directions. -/
theorem slablet_popular_affine_fiber {k m j n:ℕ}(hn:n ≤ j)(p:Param (k+m))
    (hp:p∈unitCube (k+m))(S:Finset (Lattice (k*m)))
    (hDir:∀g∈S,StrictGridDirection j g)(u:Lattice (k*m))
    (hV:(clusterFiber S (directionParent j n) u).Nonempty):
    ∃F:AffineGridCode k m,F.1=u ∧
      ((clusterFiber S (directionParent j n) u).card:ℝ)≤
        ((4*m+5:ℕ)^k:ℝ)*((clusterFiber (clusterFiber S (directionParent j n) u)
          (fun g=>coarseAffineForPair j n (p,g)) F).card:ℝ):=by
  let V:=clusterFiber S (directionParent j n) u
  let f:=fun g=>coarseAffineForPair j n (p,g)
  let A:=V.image f
  have hA:A.Nonempty:=hV.image _
  have hSub:A⊆affineCoarseNeighbors (2*m+2:ℕ) (affinePairCode n (snap (dyScale n) p) u):=by
    intro F hF
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hF
    have h1:directionParent j n g=u:=(mem_clusterFiber.mp hg).2
    have hN:=affine_parent_near hn p hp g (fun a=>by have H:=strictGridDirection_unit (hDir g (mem_clusterFiber.mp hg).1) a;exact abs_le.mpr ⟨by linarith [H.1],H.2⟩)
    change f g∈affineCoarseNeighbors (2*m+2:ℕ) (affinePairCode n (snap (dyScale n) p) u)
    simpa only [h1] using hN
  have hCard:A.card ≤ (4*m+5)^k:=by
    have H:=Finset.card_le_card hSub
    rw [affineCoarseNeighbors_card (by positivity)] at H
    have HE:(2*((2*m+2:ℕ):ℤ)+1).toNat=4*m+5:=by omega
    rwa [HE] at H
  obtain ⟨F,hF,hMax⟩:=Finset.exists_max_image A (fun F=>(clusterFiber V f F).card) hA
  have hF1:F.1=u:=by
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hF
    exact (mem_clusterFiber.mp hg).2
  have hC:V.card ≤ A.card*(clusterFiber V f F).card:=by
    rw [actual_cluster_card_sum V f A (fun g hg=>Finset.mem_image_of_mem _ hg)]
    calc
      _ ≤ ∑_c∈A,(clusterFiber V f F).card:=Finset.sum_le_sum hMax
      _=_:=by simp
  exact ⟨F,hF1,by exact_mod_cast hC.trans (Nat.mul_le_mul_right _ hCard)⟩

/-- Actual grid direction subfamily selection: for every occupied
coarse slope label, keep one popular affine cell and retain a
uniform fraction of each true local direction fiber. -/
theorem actual_slablet_affine_select {k m j n:ℕ}(hn:n ≤ j)(p:Param (k+m))
    (hp:p∈unitCube (k+m))(S:Finset (Lattice (k*m)))
    (hDir:∀g∈S,StrictGridDirection j g):
    ∃T⊆S,∃F:Lattice (k*m)→AffineGridCode k m,
      (S.card:ℝ) ≤ ((4*m+5:ℕ)^k:ℝ)*T.card∧
      (∀g∈T,coarseAffineForPair j n (p,g)=F (directionParent j n g))∧
      (∀u∈S.image (directionParent j n),
        ((clusterFiber S (directionParent j n) u).card:ℝ)≤
          ((4*m+5:ℕ)^k:ℝ)*(clusterFiber T (directionParent j n) u).card):=by
  let label:Lattice (k*m)→Lattice (k*m):=directionParent j n
  let A:=S.image label
  let f:=fun g=>coarseAffineForPair j n (p,g)
  have hE:∀u:Lattice (k*m),∃F:AffineGridCode k m,u∈A→
    F.1=u∧((clusterFiber S label u).card:ℝ) ≤ ((4*m+5:ℕ)^k:ℝ)*
      (clusterFiber (clusterFiber S label u) f F).card:=by
    intro u
    by_cases h:u∈A
    · obtain ⟨g,hg,he⟩:=Finset.mem_image.mp h
      have hV:(clusterFiber S label u).Nonempty:=⟨g,mem_clusterFiber.mpr ⟨hg,he⟩⟩
      obtain ⟨F,hF,hCard⟩:=slablet_popular_affine_fiber hn p hp S hDir u hV
      exact ⟨F,fun _=>⟨hF,hCard⟩⟩
    · exact ⟨(u,0),fun H=>(h H).elim⟩
  choose F hF using hE
  let T:=S.filter fun g=>f g=F (label g)
  have hTS:T⊆S:=Finset.filter_subset _ _
  have hFiber:∀u,clusterFiber T label u=clusterFiber (clusterFiber S label u) f (F u):=by
    intro u
    ext g
    simp only [T,clusterFiber,Finset.mem_filter]
    constructor
    · rintro ⟨⟨hg,he⟩,hu⟩
      exact ⟨⟨hg,hu⟩,by rwa [hu] at he⟩
    · rintro ⟨⟨hg,hu⟩,he⟩
      exact ⟨⟨hg,by rwa [hu]⟩,hu⟩
  have hCard:∀u∈A,((clusterFiber S label u).card:ℝ) ≤ ((4*m+5:ℕ)^k:ℝ)*(clusterFiber T label u).card:=by
    intro u hu
    rw [hFiber]
    exact (hF u hu).2
  have hTotS:S.card=∑u∈A,(clusterFiber S label u).card:=actual_cluster_card_sum S label A (fun g hg=>Finset.mem_image_of_mem _ hg)
  have hTotT:T.card=∑u∈A,(clusterFiber T label u).card:=actual_cluster_card_sum T label A (fun g hg=>Finset.mem_image_of_mem _ (hTS hg))
  refine ⟨T,hTS,F,?_,fun g hg=>(Finset.mem_filter.mp hg).2,hCard⟩
  rw [hTotS,hTotT,Nat.cast_sum,Nat.cast_sum,Finset.mul_sum]
  exact Finset.sum_le_sum hCard

end
end R339.CSWZ
