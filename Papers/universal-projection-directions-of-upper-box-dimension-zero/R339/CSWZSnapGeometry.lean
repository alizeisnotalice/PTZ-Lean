import R339.CSWZLiteralProjection
import R339.FrostmanEuclideanMeasure
namespace R339.CSWZ
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

def snap {d:ℕ}(δ:ℝ)(x:Param d):Param d:= gridCenter δ (gridIndex δ x)
def GridPoints {d:ℕ}(δ:ℝ)(P:Finset (Param d)):Prop:=∀p∈P,∃u:Lattice d,p=gridCenter δ u
lemma snap_dist {d:ℕ}{δ:ℝ}(hδ:0<δ)(x:Param d):dist x (snap δ x)≤δ:=
  grid_dist_center hδ ((gridCell_iff hδ _ _).mpr rfl)
lemma snap_injOn {d:ℕ}{δ:ℝ}(hδ:0<δ){P:Finset (Param d)}(hSep:Separated P δ):Set.InjOn (snap δ) (P:Set (Param d)):=
  fun x hx y hy h=>separated_gridIndex_inj hδ hSep hx hy (gridCenter_injective hδ h)
lemma snap_unit {d:ℕ}{δ:ℝ}(hδ:0<δ){x:Param d}(hx:x∈unitCube d):snap δ x∈unitCube d:=by
  intro i
  have hxi:=hx i
  have hGrid:x∈gridCell δ (gridIndex δ x):=(gridCell_iff hδ _ _).mpr rfl
  have hZ:0≤gridIndex δ x i:=Int.le_floor.mpr (by simpa [Int.cast_zero] using div_nonneg hxi.1 hδ.le)
  exact ⟨mul_nonneg (by exact_mod_cast hZ) hδ.le,(hGrid i).1.trans hxi.2⟩
lemma snap_grid {d:ℕ}(δ:ℝ)(P:Finset (Param d)):GridPoints δ (P.image (snap δ)):=by
  intro p hp
  obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
  exact ⟨gridIndex δ x,rfl⟩
lemma gridPoint_card {d:ℕ}{δ:ℝ}(hδ:0<δ){P:Finset (Param d)}(hP:GridPoints δ P):
    projectionCoverCount δ P=P.card:=by
  apply Finset.card_image_of_injOn
  intro x hx y hy he
  obtain ⟨u,rfl⟩:=hP x hx
  obtain ⟨v,rfl⟩:=hP y hy
  rw [R339.Frostman.gridIndex_center hδ,R339.Frostman.gridIndex_center hδ] at he
  rw [he]
lemma gridPoint_subset {d:ℕ}{δ:ℝ}{P Q:Finset (Param d)}(hP:GridPoints δ P)(hQ:Q⊆P):GridPoints δ Q:=
  fun x hx=>hP x (hQ hx)
lemma snap_filter_bound {d:ℕ}{δ r t C:ℝ}(hδ:0<δ)(hr:δ≤r){P:Finset (Param d)}(hSep:Separated P δ)
    (hF:DiscreteFrostman P δ t C)(u:Lattice d):
    (((P.image (snap δ)).filter fun x=>x∈gridCell r u).card:ℝ)≤C*(4*r)^t*(P.card:ℝ):=by
  have hr0:0<r:=hδ.trans_le hr
  let Q:=P.filter (fun x=>x∈ball (gridCenter r u) (4*r))
  have hSub:((P.image (snap δ)).filter fun x=>x∈gridCell r u)⊆Q.image (snap δ):=by
    intro z hz
    obtain ⟨hzP,hzC⟩:=Finset.mem_filter.mp hz
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hzP
    have H1:=snap_dist hδ x
    have H2:=grid_dist_center hr0 hzC
    have H3:=dist_triangle x (snap δ x) (gridCenter r u)
    exact Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,by change dist x _<4*r;linarith⟩,rfl⟩
  have H:(((P.image (snap δ)).filter fun x=>x∈gridCell r u).card:ℝ)≤Q.card:=by
    exact_mod_cast (Finset.card_le_card hSub).trans Finset.card_image_le
  exact H.trans (hF (gridCenter r u) (4*r) (by linarith))

lemma snap_literal_frostman {d B N:ℕ}{P:Finset (Param d)}{t C:ℝ}
    (hSep:Separated P (baseScale B N))(hDF:DiscreteFrostman P (baseScale B N) t C):
    LiteralGridFrostman (baseScale B N) t (C*(4:ℝ)^t) (B*N) (P.image (snap (baseScale B N))):=by
  intro i hi u
  let δ:=baseScale B N
  let r:=dyScale i
  have hδ:0<δ:=baseScale_pos B N
  have hr:0<r:=dyScale_pos i
  rw [gridPoint_card hδ (snap_grid δ P),Finset.card_image_of_injOn (snap_injOn hδ hSep),
    gridPoint_card hδ (gridPoint_subset (snap_grid δ P) (Finset.filter_subset _ _))]
  refine (snap_filter_bound hδ (dyScale_le i (B*N) hi) hSep hDF u).trans_eq ?_
  rw [Real.mul_rpow (by norm_num) hr.le]
  ring

def directionCenter {D:ℕ}(B N:ℕ)(g:Fin D→ℕ):Param D:=fun i=>(g i:ℝ)*baseScale B N
lemma directionCenter_mem {D B N:ℕ}(g:Fin D→ℕ):directionCenter B N g∈baseCell (2^B) N g:=by
  intro i
  change (g i:ℝ)*(baseInv (2^B))^N≤(g i:ℝ)*baseScale B N∧(g i:ℝ)*baseScale B N<((g i:ℝ)+1)*(baseInv (2^B))^N
  rw [←dyScale_eq_base B N]
  change (g i:ℝ)*baseScale B N≤(g i:ℝ)*baseScale B N∧(g i:ℝ)*baseScale B N<((g i:ℝ)+1)*baseScale B N
  exact ⟨le_rfl,by linarith [baseScale_pos B N]⟩
lemma directionCenter_unit {D B N:ℕ}{F:Finset (Fin D→ℕ)}(hF:cellUnion (2^B) N F⊆unitCube D)
    {g:Fin D→ℕ}(hg:g∈F):directionCenter B N g∈unitCube D:=
  hF (mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨hg,directionCenter_mem g⟩⟩)
lemma directionCenter_dist {D B N:ℕ}{g:Fin D→ℕ}{θ:Param D}(hθ:θ∈baseCell (2^B) N g):
    dist θ (directionCenter B N g)≤baseScale B N:=by
  apply (dist_pi_le_iff (baseScale_pos B N).le).mpr
  intro i
  rw [directionCenter,Real.dist_eq]
  have H:=hθ i
  change (g i:ℝ)*(baseInv (2^B))^N≤θ i∧θ i<((g i:ℝ)+1)*(baseInv (2^B))^N at H
  rw [←dyScale_eq_base B N] at H
  change (g i:ℝ)*baseScale B N≤θ i∧θ i<((g i:ℝ)+1)*baseScale B N at H
  exact abs_le.mpr ⟨by linarith [H.1,baseScale_pos B N],by linarith [H.2]⟩

/-- Replacement of points by their actual dyadic grid origins and
parameters by their actual cell origins costs only a dimensional
covering constant. -/
theorem snap_projection_bound {B N k m:ℕ}{g:Fin (k*m)→ℕ}{θ:Param (k*m)}
    (hθ:θ∈baseCell (2^B) N g)(hθU:θ∈unitCube (k*m))
    (Q:Finset (Param (k+m)))(hQU:∀x∈Q,x∈unitCube (k+m)):
    projectionCoverCount (baseScale B N) ((Q.image (snap (baseScale B N))).image (coordinateProjection (directionCenter B N g)))≤
      projectionCoverCount (baseScale B N) (Q.image (coordinateProjection θ))*(4*m+5)^k:=by
  let δ:=baseScale B N
  let w:=directionCenter B N g
  let F:Finset (Lattice k):=(Q.image (coordinateProjection θ)).image (gridIndex δ)
  have hδ:=baseScale_pos B N
  have hSub:(((Q.image (snap δ)).image (coordinateProjection w)).image (gridIndex δ))⊆gridExpand ((2*m+2:ℕ):ℤ) F:=by
    intro p hp
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hp
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
    have hSnapU:=snap_unit hδ (hQU x hx)
    have H1:=coordinateProjection_dist_input hθU (snap δ x) x
    have H2:=coordinateProjection_dist_parameter hSnapU w θ
    have hClose:dist (coordinateProjection w (snap δ x)) (coordinateProjection θ x)≤((2*m+1:ℕ):ℝ)*δ:=by
      have h1:=snap_dist hδ x
      rw [dist_comm] at h1
      have h2:=directionCenter_dist hθ
      rw [dist_comm] at h2
      calc
        _≤dist (coordinateProjection w (snap δ x)) (coordinateProjection θ (snap δ x))+dist (coordinateProjection θ (snap δ x)) (coordinateProjection θ x):=dist_triangle _ _ _
        _≤(m:ℝ)*δ+((m:ℝ)+1)*δ:=add_le_add (H2.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))) (H1.trans (mul_le_mul_of_nonneg_left h1 (by positivity)))
        _=_:=by push_cast;ring
    have hNear:=gridIndex_near hδ _ _ (2*m+1) hClose
    have hw:gridIndex δ (coordinateProjection θ x)∈F:=Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨x,hx,rfl⟩,rfl⟩
    refine Finset.mem_biUnion.mpr ⟨_,hw,gridNeighbors_mem ?_⟩
    intro i
    exact (hNear i).trans_eq (by push_cast;ring)
  change _≤F.card*(4*m+5)^k
  refine (Finset.card_le_card hSub).trans ((gridExpand_card (by positivity) F).trans_eq ?_)
  congr 2
  omega
end
end R339.CSWZ
