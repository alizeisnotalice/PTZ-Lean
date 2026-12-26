import R339.CSWZSlabletGeometry
import R339.CSWZWeightedClusterActual
import R339.CSWZGridDirectionStrict
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

lemma slabletGridShift_inj {d:ℕ}(j n:ℕ)(u:Lattice d):
    Function.Injective (fun g:Lattice d=>slabletGridShift j n g u):=by
  intro x y h
  funext i
  have H:=congrFun h i
  change x i-(2:ℤ)^(j-n)*u i=y i-(2:ℤ)^(j-n)*u i at H
  omega

lemma affineGridMap_zoom_eq {d:ℕ}(n:ℕ)(u:Lattice d)(x:Param d):
    affineGridMap (dyScale n)⁻¹ (-(dyScale n)⁻¹ • gridCenter (dyScale n) u) x=
      (dyScale n)⁻¹ • (x-gridCenter (dyScale n) u):=by
  funext i
  unfold affineGridMap
  simp only [Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,neg_mul]
  ring

lemma slabletGridCell_image {d j n:ℕ}(hn:n ≤ j)(u g:Lattice d):
    affineGridMap (dyScale n)⁻¹ (-(dyScale n)⁻¹ • gridCenter (dyScale n) u) ''
      gridCell (dyScale j) g =
    gridCell (dyScale (j-n)) (slabletGridShift j n g u):=by
  let f:=affineGridMap (dyScale n)⁻¹ (-(dyScale n)⁻¹ • gridCenter (dyScale n) u)
  have hEq:∀x,gridIndex (dyScale (j-n)) (f x)=slabletGridShift j n (gridIndex (dyScale j) x) u:=by
    intro x
    unfold f
    rw [affineGridMap_zoom_eq,gridIndex_slabletShift hn]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    apply (gridCell_iff (dyScale_pos (j-n)) _ _).mpr
    rw [hEq,(gridCell_iff (dyScale_pos j) _ _).mp hx]
  · intro hy
    let x:=dyScale n • y+gridCenter (dyScale n) u
    have hxy:f x=y:=by
      unfold f
      rw [affineGridMap_zoom_eq]
      unfold x
      rw [add_sub_cancel_right,smul_smul,inv_mul_cancel₀ (dyScale_pos n).ne',one_smul]
    refine ⟨x,(gridCell_iff (dyScale_pos j) _ _).mpr ?_,hxy⟩
    have H:slabletGridShift j n (gridIndex (dyScale j) x) u=slabletGridShift j n g u:=by
      rw [←hEq,hxy,(gridCell_iff (dyScale_pos (j-n)) _ _).mp hy]
    exact slabletGridShift_inj j n u H

lemma slabletGridUnion_image {d j n:ℕ}(hn:n ≤ j)(u:Lattice d)(T:Finset (Lattice d)):
    affineGridMap (dyScale n)⁻¹ (-(dyScale n)⁻¹ • gridCenter (dyScale n) u) ''
      indexedCellUnion (gridCell (dyScale j)) T =
    indexedCellUnion (gridCell (dyScale (j-n))) (T.image (fun g=>slabletGridShift j n g u)):=by
  rw [←indexedCellUnion_image]
  ext x
  constructor
  · intro hx
    obtain ⟨g,hg,hxg⟩:=Set.mem_iUnion₂.mp hx
    change x∈affineGridMap (dyScale n)⁻¹ (-(dyScale n)⁻¹ • gridCenter (dyScale n) u) '' gridCell (dyScale j) g at hxg
    rw [slabletGridCell_image hn] at hxg
    exact Set.mem_iUnion₂.mpr ⟨_,Finset.mem_image_of_mem _ hg,hxg⟩
  · intro hx
    obtain ⟨v,hv,hxv⟩:=Set.mem_iUnion₂.mp hx
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hv
    rw [←slabletGridCell_image hn] at hxv
    exact Set.mem_iUnion₂.mpr ⟨g,hg,hxv⟩

/-- The normalized integer direction family in a good coarse
direction cell has the genuine local rank-one spread inequality. -/
theorem restricted_gridSpread_zoom {k m j n:ℕ}(hn:n ≤ j)(S:Finset (Lattice (k*m)))
    (u:Lattice (k*m))(γ C:ℝ)
    (H:RestrictedSpreadAt j n (gridCell (dyScale j)) S (directionParent j n) (fun _=>1) u γ C):
    directionGridSpread (j-n)
      ((clusterFiber S (directionParent j n) u).image (fun g=>slabletGridShift j n g u)) γ C:=by
  let V:=clusterFiber S (directionParent j n) u
  let f:=fun g:Lattice (k*m)=>slabletGridShift j n g u
  let Y:=V.image f
  intro T hT l hSing
  let W:=V.filter fun g=>f g∈T
  have hW:W⊆V:=Finset.filter_subset _ _
  have hWT:W.image f=T:=by
    ext v
    constructor
    · intro hv
      obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hv
      exact (Finset.mem_filter.mp hg).2
    · intro hv
      obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp (hT hv)
      exact Finset.mem_image.mpr ⟨g,Finset.mem_filter.mpr ⟨hg,hv⟩,rfl⟩
  have hCard:W.card=T.card:=by rw [←hWT,Finset.card_image_of_injective _ (slabletGridShift_inj j n u)]
  have hVC:Y.card=V.card:=Finset.card_image_of_injective _ (slabletGridShift_inj j n u)
  have hLocal:∀x∈indexedCellUnion (gridCell (dyScale j)) W,
      l ≤ ((literalSingularScales (indexedCellUnion (gridCell (dyScale j)) W) x j γ).filter fun i=>n ≤ i).card:=by
    intro x hx
    let c:=-(dyScale n)⁻¹ • gridCenter (dyScale n) u
    have hEq:affineGridMap (dyScale n)⁻¹ c '' indexedCellUnion (gridCell (dyScale j)) W=
      indexedCellUnion (gridCell (dyScale (j-n))) T:=by
      rw [slabletGridUnion_image hn,hWT]
    have hx':affineGridMap (dyScale n)⁻¹ c x∈indexedCellUnion (gridCell (dyScale (j-n))) T:=by
      rw [←hEq];exact ⟨x,hx,rfl⟩
    have H1:=hSing _ hx'
    rw [←hEq] at H1
    exact H1.trans (literal_zoom_count_ge_filtered _ c x γ hn)
  have HH:=H W hW l hLocal
  unfold clusterMass at HH
  change (∑_g∈W,(1:ℝ)) ≤ C*(2:ℝ)^(-γ*(l:ℝ))*(∑_g∈V,(1:ℝ)) at HH
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,hCard] at HH
  change (T.card:ℝ) ≤ C*(2:ℝ)^(-γ*(l:ℝ))*Y.card
  rwa [hVC]

/-- Good coarse fibers carry at least half the original incidences.
Unlike a per-cell normalization assumption, it follows from the
actual weighted separated-color bad-mass theorem. -/
theorem actual_good_direction_fibers {k m j n:ℕ}(hn:n ≤ j)(S:Finset (Lattice (k*m)))
    (γ C:ℝ)(hC:0 < C)(h:directionGridSpread j S γ C):
    let C':=2*(8:ℝ)^(k*m)*(j+2)*C
    ∃G⊆S,(S.card:ℝ)/2 ≤ G.card∧
      (∀u∈G.image (directionParent j n),
        directionGridSpread (j-n)
          ((clusterFiber G (directionParent j n) u).image (fun g=>slabletGridShift j n g u)) γ C'):=by
  let A:ℝ:=(8:ℝ)^(k*m)*((j:ℝ)+2)
  let C':ℝ:=2*A*C
  let label:Lattice (k*m)→Lattice (k*m):=directionParent j n
  let good:=fun u=>RestrictedSpreadAt j n (gridCell (dyScale j)) S label (fun _=>1) u γ C'
  let G:=S.filter fun g=>good (label g)
  let Bad:=(S.image label).filter fun u=>¬good u
  let W:=S.filter fun g=>¬good (label g)
  have hA:0 < A:=by unfold A;positivity
  have hC':0 < C':=by unfold C';positivity
  have hWeighted:WeightedIndexedLiteralSpread j (gridCell (dyScale j)) S (fun _=>1) γ (C*S.card):=by
    intro T hT l hSing
    have H:=h T hT l hSing
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one,one_mul,mul_assoc,mul_comm,mul_left_comm] using H
  have hBad:=weighted_bad_coarse_mass hn (gridCenter (dyScale j)) (gridCell (dyScale j)) S (fun _=>1)
    (fun _ _=>by norm_num) (fun g hg=>⟨gridCenter (dyScale j) g,by intro i;unfold gridCenter;constructor <;> linarith only [dyScale_pos j]⟩)
    (fun g hg x hx=>grid_dist_center (dyScale_pos j) hx)
    γ (C*S.card) C' (by positivity) hC' hWeighted
  have hBad' : ∑u∈Bad,clusterMass S label (fun _=>1) u ≤ (S.card:ℝ)/2:=by
    change _ ≤ A*(C*S.card/C') at hBad
    have HH:A*(C*S.card/C')=(S.card:ℝ)/2:=by unfold C';field_simp [hA.ne',hC.ne'];ring
    rwa [HH] at hBad
  have hMaps:∀g∈W,label g∈Bad:=fun g hg=>Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem _ (Finset.mem_filter.mp hg).1,(Finset.mem_filter.mp hg).2⟩
  have hWCard:(W.card:ℝ)=∑u∈Bad,clusterMass S label (fun _=>1) u:=by
    rw [Finset.card_eq_sum_card_fiberwise hMaps,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro u hu
    unfold clusterMass
    rw [Finset.sum_const,nsmul_eq_mul,mul_one]
    have HE:W.filter (fun g=>label g=u)=clusterFiber S label u:=by
      ext g
      simp only [W,clusterFiber,Finset.mem_filter]
      constructor
      · rintro ⟨⟨hg,_⟩,he⟩;exact ⟨hg,he⟩
      · rintro ⟨hg,he⟩
        exact ⟨⟨hg,he.symm ▸ (Finset.mem_filter.mp hu).2⟩,he⟩
    exact congrArg (fun t:Finset (Lattice (k*m))=>(t.card:ℝ)) HE
  have hSum:G.card+W.card=S.card:=by simpa only [G,W] using (Finset.filter_card_add_filter_neg_card_eq_card (s:=S) (fun g=>good (label g)))
  have hMass:(S.card:ℝ)/2 ≤ G.card:=by
    have H:(G.card:ℝ)+(W.card:ℝ)=S.card:=by exact_mod_cast hSum
    rw [←hWCard] at hBad'
    linarith only [H,hBad']
  refine ⟨G,Finset.filter_subset _ _,hMass,?_⟩
  intro u hu
  obtain ⟨g,hg,he⟩:=Finset.mem_image.mp hu
  have hGood:good u:=he ▸ (Finset.mem_filter.mp hg).2
  have hFib:clusterFiber G label u=clusterFiber S label u:=by
    ext v
    simp only [G,clusterFiber,Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1,_⟩,h2⟩;exact ⟨h1,h2⟩
    · rintro ⟨h1,h2⟩;exact ⟨⟨h1,h2.symm ▸ hGood⟩,h2⟩
  rw [hFib]
  simpa only [label,C',A,mul_assoc] using restricted_gridSpread_zoom hn S u γ C' hGood
end
end R339.CSWZ
