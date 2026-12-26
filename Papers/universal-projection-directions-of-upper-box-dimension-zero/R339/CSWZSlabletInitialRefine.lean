import R339.CSWZSlabletIncidences
import R339.CSWZSlabletAffineNeighborhood
import R339.CSWZFurstFineRefine
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

lemma mem_fiberSet_actual {I A:Type*}{T:Finset I}{Z:I→A}{a:A}{z:I}:z∈fiberSet T Z a↔z∈T∧Z z=a:=Finset.mem_filter

lemma mem_image_actual {I A:Type*}{d:DecidableEq A}{T:Finset I}{f:I→A}{a:A}:a∈@Finset.image I A d f T↔∃z∈T,f z=a:=@Finset.mem_image I A d f T a

def pointSlabLabel {k m:ℕ}(j n:ℕ)(z:ActualIncidence k m):Param (k+m)×AffineGridCode k m:=
  (z.1,coarseAffineForPair j n z)

def localSlabDirections {k m:ℕ}(j n:ℕ)(I:Finset (ActualIncidence k m))
    (p:Param (k+m))(F:AffineGridCode k m):Finset (Lattice (k*m)):=
  (fiberSet I (pointSlabLabel j n) (p,F)).image (fun z=>slabletGridShift j n z.2 F.1)

lemma localSlabDirections_card {k m:ℕ}(j n:ℕ)(I:Finset (ActualIncidence k m))
    (p:Param (k+m))(F:AffineGridCode k m):
    (localSlabDirections j n I p F).card=(fiberSet I (pointSlabLabel j n) (p,F)).card:=by
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  have h1:x.1=p:=congrArg Prod.fst (mem_fiberSet_actual.mp hx).2
  have h2:y.1=p:=congrArg Prod.fst (mem_fiberSet_actual.mp hy).2
  exact Prod.ext (h1.trans h2.symm) (slabletGridShift_inj j n F.1 he)

lemma localSlabDirections_mono {k m j n:ℕ}{I I':Finset (ActualIncidence k m)}(hI:I'⊆I)
    (p:Param (k+m))(F:AffineGridCode k m):
    localSlabDirections j n I' p F⊆localSlabDirections j n I p F:=
  Finset.image_subset_image (fun z hz=>mem_fiberSet_actual.mpr ⟨hI (mem_fiberSet_actual.mp hz).1,(mem_fiberSet_actual.mp hz).2⟩)

lemma localSlabDirections_strict {k m j n:ℕ}(hn:n ≤ j)(I:Finset (ActualIncidence k m))
    (p:Param (k+m))(F:AffineGridCode k m):
    ∀g∈localSlabDirections j n I p F,StrictGridDirection (j-n) g:=by
  intro g hg
  obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hg
  have HF:coarseAffineForPair j n z=F:=congrArg Prod.snd (mem_fiberSet_actual.mp hz).2
  rw [←HF]
  exact slabletShift_parent_strict hn z.2

/-- Actual initial nonsticky incidence refinement. Good coarse slope
fibers retain half the incidences; selecting one exact affine
parent retains a dimension-only factor. Each retained point and
each occupied point/slab fiber has its own actual spread estimate. -/
theorem actual_initial_slablet_refine {k m j n:ℕ}(hn:n ≤ j)
    (P:Finset (Param (k+m)))(hBox:∀p∈P,p∈unitCube (k+m))
    (S:Param (k+m)→Finset (Lattice (k*m)))(γ C:ℝ)(hC:0 < C)
    (hDir:∀p∈P,∀g∈S p,StrictGridDirection j g)
    (hSp:∀p∈P,directionGridSpread j (S p) γ C):
    let K:ℝ:=((4*m+5:ℕ)^k:ℝ)
    let Cfine:ℝ:=K*(2*(8:ℝ)^(k*m)*(j+2)*C)
    ∃T:Param (k+m)→Finset (Lattice (k*m)),
      (∀p∈P,T p⊆S p)∧
      (∀p∈P,(S p).card ≤ 2*K*(T p).card)∧
      (∀p∈P,∀g∈T p,∀g'∈T p,directionParent j n g=directionParent j n g'→
        coarseAffineForPair j n (p,g)=coarseAffineForPair j n (p,g'))∧
      (∀p∈P,directionGridSpread j (T p) γ (2*K*C))∧
      ∀p F,(p,F)∈(actualIncidences P T).image (pointSlabLabel j n)→
        directionGridSpread (j-n) (localSlabDirections j n (actualIncidences P T) p F) γ Cfine:=by
  let K:ℝ:=((4*m+5:ℕ)^k:ℝ)
  let C0:ℝ:=2*(8:ℝ)^(k*m)*(j+2)*C
  let Cfine:=K*C0
  have hK:0 < K:=by unfold K;positivity
  have hC0:0 < C0:=by unfold C0;positivity
  have hAll:∀p:Param (k+m),∃G:Finset (Lattice (k*m)),p∈P→
      G⊆S p∧((S p).card:ℝ)/2 ≤ G.card∧∀u∈G.image (directionParent j n),
        directionGridSpread (j-n) ((clusterFiber G (directionParent j n) u).image (fun g=>slabletGridShift j n g u)) γ C0:=by
    intro p
    by_cases hp:p∈P
    · obtain ⟨G,hGS,hMass,hGood⟩:=actual_good_direction_fibers hn (S p) γ C hC (hSp p hp)
      exact ⟨G,fun _=>⟨hGS,hMass,hGood⟩⟩
    · exact ⟨∅,fun h=>(hp h).elim⟩
  choose G hG using hAll
  have hAll2:∀p:Param (k+m),∃T:Finset (Lattice (k*m)),∃f:Lattice (k*m)→AffineGridCode k m,p∈P→
      T⊆G p∧((G p).card:ℝ) ≤ K*T.card∧(∀g∈T,coarseAffineForPair j n (p,g)=f (directionParent j n g))∧
      (∀u∈(G p).image (directionParent j n),((clusterFiber (G p) (directionParent j n) u).card:ℝ) ≤ K*(clusterFiber T (directionParent j n) u).card):=by
    intro p
    by_cases hp:p∈P
    · obtain ⟨T,hTG,f,hMass,hMap,hFib⟩:=actual_slablet_affine_select hn p (hBox p hp) (G p) (fun g hg=>hDir p hp g ((hG p hp).1 hg))
      exact ⟨T,f,fun _=>⟨hTG,hMass,hMap,hFib⟩⟩
    · exact ⟨∅,fun _=>0,fun h=>(hp h).elim⟩
  choose T f hT using hAll2
  have hSub:∀p∈P,T p⊆S p:=fun p hp=>(hT p hp).1.trans (hG p hp).1
  have hMass:∀p∈P,((S p).card:ℝ) ≤ 2*K*(T p).card:=by
    intro p hp
    have H1:=(hG p hp).2.1
    have H2:=(hT p hp).2.1
    linarith only [H1,H2]
  refine ⟨T,hSub,hMass,?_,?_,?_⟩
  · intro p hp g hg g' hg' he
    rw [(hT p hp).2.2.1 g hg,(hT p hp).2.2.1 g' hg',he]
  · intro p hp
    exact directionGridSpread_restrict hC.le (hSub p hp) (2*K) (by positivity) (hMass p hp) (hSp p hp)
  · intro p F hPF
    obtain ⟨z,hz,hEq⟩:=Finset.mem_image.mp hPF
    have hp:z.1=p:=congrArg Prod.fst hEq
    have hF:coarseAffineForPair j n z=F:=congrArg Prod.snd hEq
    have hpp:p∈P:=hp ▸ (actualIncidences_mem.mp hz).1
    let u:=F.1
    have hu:directionParent j n z.2=u:=congrArg Prod.fst hF
    have hg:z.2∈T p:=hp ▸ (actualIncidences_mem.mp hz).2
    have hGu:u∈(G p).image (directionParent j n):=Finset.mem_image.mpr ⟨z.2,(hT p hpp).1 hg,hu⟩
    let V:=clusterFiber (T p) (directionParent j n) u
    let W:=clusterFiber (G p) (directionParent j n) u
    have HF:f p u=F:=by
      have H:coarseAffineForPair j n (p,z.2)=F:=by rw [←hp];exact hF
      rw [(hT p hpp).2.2.1 z.2 hg,hu] at H
      exact H
    have HE:localSlabDirections j n (actualIncidences P T) p F=V.image (fun g=>slabletGridShift j n g u):=by
      ext g
      constructor
      · intro hg
        obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hg
        have hwp:w.1=p:=congrArg Prod.fst (mem_fiberSet_actual.mp hw).2
        have hwF:coarseAffineForPair j n w=F:=congrArg Prod.snd (mem_fiberSet_actual.mp hw).2
        have hwU:directionParent j n w.2=u:=congrArg Prod.fst hwF
        have hwT:w.2∈T p:=hwp ▸ (actualIncidences_mem.mp (mem_fiberSet_actual.mp hw).1).2
        exact Finset.mem_image.mpr ⟨w.2,mem_clusterFiber.mpr ⟨hwT,hwU⟩,rfl⟩
      · intro hg
        obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hg
        obtain ⟨hvT,hvU⟩:=mem_clusterFiber.mp hv
        refine Finset.mem_image.mpr ⟨(p,v),mem_fiberSet_actual.mpr ⟨actualIncidences_mem.mpr ⟨hpp,hvT⟩,?_⟩,rfl⟩
        apply Prod.ext
        · rfl
        · change coarseAffineForPair j n (p,v)=F
          rw [(hT p hpp).2.2.1 v hvT,hvU,HF]
    have hVW:V⊆W:=fun x hx=>mem_clusterFiber.mpr ⟨(hT p hpp).1 (mem_clusterFiber.mp hx).1,(mem_clusterFiber.mp hx).2⟩
    have hFib:((W.card:ℝ)) ≤ K*V.card:=(hT p hpp).2.2.2 u hGu
    rw [HE]
    apply directionGridSpread_restrict hC0.le (Finset.image_subset_image hVW) K hK.le _ ((hG p hpp).2.2 u hGu)
    rw [Finset.card_image_of_injective _ (slabletGridShift_inj j n u),Finset.card_image_of_injective _ (slabletGridShift_inj j n u)]
    exact hFib
end
end R339.CSWZ
