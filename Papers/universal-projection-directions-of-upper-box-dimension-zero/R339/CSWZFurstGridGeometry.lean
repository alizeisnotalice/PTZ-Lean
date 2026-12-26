import R339.CSWZFurstAlmostCover
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

abbrev AffineGridCode (k m:ℕ):=Lattice (k*m)×Lattice k

def affinePairCode {k m:ℕ}(j:ℕ)(p:Param (k+m))(g:Lattice (k*m)):AffineGridCode k m:=
  (g,gridIndex (dyScale j) (coordinateProjection (gridCenter (dyScale j) g) p))

def affineGridFamily {k m:ℕ}(j:ℕ)(P:Finset (Param (k+m)))(S:Param (k+m)→Finset (Lattice (k*m))):Finset (AffineGridCode k m):=
  P.biUnion fun p=>(S p).image (affinePairCode j p)

lemma affineGridFamily_mem {k m j:ℕ}{P:Finset (Param (k+m))}{S:Param (k+m)→Finset (Lattice (k*m))}{c:AffineGridCode k m}:
    c∈affineGridFamily j P S↔∃p∈P,∃g∈S p,affinePairCode j p g=c:=by simp [affineGridFamily]

lemma affineGridFamily_mono {k m j:ℕ}{P Q:Finset (Param (k+m))}{S T:Param (k+m)→Finset (Lattice (k*m))}
    (hP:Q⊆P)(hS:∀p∈Q,T p⊆S p):affineGridFamily j Q T⊆affineGridFamily j P S:=by
  intro c hc
  obtain ⟨p,hp,g,hg,rfl⟩:=affineGridFamily_mem.mp hc
  exact affineGridFamily_mem.mpr ⟨p,hP hp,g,hS p hp hg,rfl⟩

lemma affineGridFamily_shading_lower {k m j:ℕ}{P:Finset (Param (k+m))}{S:Param (k+m)→Finset (Lattice (k*m))}{p:Param (k+m)}(hp:p∈P):
    (S p).card≤(affineGridFamily j P S).card:=by
  rw [←Finset.card_image_of_injective (S p) (show Function.Injective (affinePairCode j p) from fun _ _ h=>congrArg Prod.fst h)]
  unfold affineGridFamily
  apply Finset.card_le_card
  intro z hz
  exact Finset.mem_biUnion.mpr ⟨p,hp,hz⟩

lemma projection_parameter_dist_unit {k m:ℕ}(θ φ:Param (k*m))(p:Param (k+m))(hp:p∈unitCube (k+m)):
    dist (coordinateProjection θ p) (coordinateProjection φ p) ≤ (m:ℝ)*dist θ φ:=by
  rw [projection_parts,projection_parts,dist_add_left]
  have H:normalL1 (rightCoord p : Param m)≤(m:ℝ):=by
    unfold normalL1 rightCoord
    calc
      _ ≤ ∑_i:Fin m,(1:ℝ):=Finset.sum_le_sum fun i _=>abs_le.mpr ⟨by linarith [(hp (Fin.natAdd k i)).1],(hp (Fin.natAdd k i)).2⟩
      _=_:=by simp
  exact (slopeApply_dist θ φ (rightCoord p)).trans (mul_le_mul_of_nonneg_right H dist_nonneg)

def affineCodeParent {k m:ℕ}(j n:ℕ)(z:AffineGridCode k m):AffineGridCode k m:=
  (directionParent j n z.1,directionParent j n z.2)

def affineCoarseNeighbors {k m:ℕ}(R:ℤ)(z:AffineGridCode k m):Finset (AffineGridCode k m):=
  (gridNeighbors R z.2).image (fun v=>(z.1,v))

lemma affineCoarseNeighbors_card {k m:ℕ}{R:ℤ}(hR:0≤R)(z:AffineGridCode k m):
    (affineCoarseNeighbors R z).card=(2*R+1).toNat^k:=by
  unfold affineCoarseNeighbors
  rw [Finset.card_image_of_injective _ (fun _ _ h=>congrArg Prod.snd h),gridNeighbors_card hR]

lemma gridNeighbors_mem_reverse {d:ℕ}{R:ℤ}{u v:Lattice d}(h:v∈gridNeighbors R u):
    u∈gridNeighbors R v:=by
  obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp h
  refine gridNeighbors_mem fun i=>?_
  have H:=latticeBox_mem.mp hw i
  change |u i-(u i+w i)|≤R
  rw [show u i-(u i+w i)= -w i by ring,abs_neg]
  exact abs_le.mpr H

lemma affineCoarseNeighbors_symm {k m:ℕ}{R:ℤ}{z z':AffineGridCode k m}(h:z'∈affineCoarseNeighbors R z):
    z∈affineCoarseNeighbors R z':=by
  obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp h
  exact Finset.mem_image.mpr ⟨z.2,gridNeighbors_mem_reverse hv,by simp⟩

/-- Actual coarse affine code of an incident fine pair stays in a
fixed slope-preserving neighborhood of its coarse point/direction
code. No scale-dependent multiplicity. -/
theorem affine_parent_near {k m j n:ℕ}(hn:n≤j)(p:Param (k+m))(hp:p∈unitCube (k+m))
    (g:Lattice (k*m))(hg:∀a,|gridCenter (dyScale j) g a|≤1):
    affineCodeParent j n (affinePairCode j p g)∈
      affineCoarseNeighbors (2*m+2:ℕ) (affinePairCode n (snap (dyScale n) p) (directionParent j n g)):=by
  let θ:=gridCenter (dyScale j) g
  let φ:=gridCenter (dyScale n) (directionParent j n g)
  let q:=snap (dyScale n) p
  have hΔ:=dyScale_pos n
  have hθ:dist θ φ≤dyScale n:=snap_dist hΔ θ
  have hpq:dist p q≤dyScale n:=snap_dist hΔ p
  have H1:=projection_parameter_dist_unit θ φ p hp
  have hφ:∀a,|φ a|≤1:=by
    intro a
    have Hlo:=Int.floor_le (θ a/dyScale n)
    have Hhi:=Int.lt_floor_add_one (θ a/dyScale n)
    have hM:(2:ℝ)^n*dyScale n=1:=by unfold dyScale;rw [inv_pow];exact mul_inv_cancel₀ (show (2:ℝ)^n≠0 by positivity)
    change |(⌊θ a/dyScale n⌋:ℤ)*dyScale n|≤1
    apply abs_le.mpr
    constructor
    · have H:((-(2:ℤ)^n:ℤ):ℝ)≤θ a/dyScale n:=by
        apply (le_div_iff₀ hΔ).mpr
        push_cast
        rw [neg_mul,hM]
        exact (abs_le.mp (hg a)).1
      have H':-(2:ℤ)^n≤⌊θ a/dyScale n⌋:=Int.le_floor.mpr H
      have H'' : -(2:ℝ)^n ≤ (⌊θ a/dyScale n⌋:ℝ):=by exact_mod_cast H'
      have HH:=mul_le_mul_of_nonneg_right H'' hΔ.le
      rwa [neg_mul,hM] at HH
    · have H:=mul_le_mul_of_nonneg_right Hlo hΔ.le
      rw [div_mul_cancel₀ _ hΔ.ne'] at H
      exact H.trans (abs_le.mp (hg a)).2
  have H2:=signed_projection_dist φ hφ p q
  have hD:dist (coordinateProjection θ p) (coordinateProjection φ q) ≤ ((2*m+1:ℕ):ℝ)*dyScale n:=by
    have H:=dist_triangle (coordinateProjection θ p) (coordinateProjection φ p) (coordinateProjection φ q)
    have H1':=H1.trans (mul_le_mul_of_nonneg_left hθ (by positivity))
    have H2':=H2.trans (mul_le_mul_of_nonneg_left hpq (by positivity))
    push_cast
    linarith only [H,H1',H2']
  have hCode:=gridIndex_near hΔ _ _ (2*m+1) hD
  have hNest:directionParent j n (gridIndex (dyScale j) (coordinateProjection θ p))=gridIndex (dyScale n) (coordinateProjection θ p):=by
    exact gridCenter_injective hΔ (snap_nested hn _)
  unfold affineCoarseNeighbors
  refine Finset.mem_image.mpr ⟨gridIndex (dyScale n) (coordinateProjection θ p),gridNeighbors_mem ?_,?_⟩
  · intro a
    exact_mod_cast hCode a
  · exact Prod.ext rfl hNest.symm

lemma zoom_point_unit {d j n:ℕ}(p:Param d):
    (dyScale n)⁻¹ • (p-snap (dyScale n) p)∈unitCube d:=by
  have hδ:=dyScale_pos n
  have hp: p∈gridCell (dyScale n) (gridIndex (dyScale n) p):=(gridCell_iff hδ _ _).mpr rfl
  intro i
  change 0 ≤ (dyScale n)⁻¹*(p i-(gridIndex (dyScale n) p i:ℝ)*dyScale n) ∧
    (dyScale n)⁻¹*(p i-(gridIndex (dyScale n) p i:ℝ)*dyScale n)≤1
  refine ⟨mul_nonneg (inv_nonneg.mpr hδ.le) (sub_nonneg.mpr (hp i).1),?_⟩
  have H:p i-(gridIndex (dyScale n) p i:ℝ)*dyScale n≤dyScale n:=by linarith [(hp i).2]
  exact (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hδ.le)).trans_eq (inv_mul_cancel₀ hδ.ne')

def affineFineZoom {k m:ℕ}(j n:ℕ)(q:Param (k+m))(c:AffineGridCode k m):Param k:=
  (dyScale n)⁻¹ • (gridCenter (dyScale j) c.2-coordinateProjection (gridCenter (dyScale j) c.1) q)

/-- Spatial rescaling only, direction coarsened at δ/Δ as in source
I §5.5. Every zoom incidence has an explicit bounded-neighbor
recovery from each of its incident fine direction labels. -/
theorem affine_zoom_near {k m j n:ℕ}(hn:n≤j)(p:Param (k+m))(q:Param (k+m))(hq:snap (dyScale n) p=q)
    (g:Lattice (k*m)):
    let s:=dyScale (j-n)
    let c:=affinePairCode j p g
    let z:=affinePairCode (j-n) ((dyScale n)⁻¹ • (p-q)) (directionParent j (j-n) g)
    z∈affineCoarseNeighbors (m+2:ℕ) (directionParent j (j-n) g,gridIndex s (affineFineZoom j n q c)):=by
  let Δ:=dyScale n
  let s:=dyScale (j-n)
  let δ:=dyScale j
  let p':=Δ⁻¹ • (p-q)
  let θ:=gridCenter δ g
  let φ:=gridCenter s (directionParent j (j-n) g)
  let c:=affinePairCode j p g
  let z:=affinePairCode (j-n) p' (directionParent j (j-n) g)
  have hΔ:=dyScale_pos n
  have hs:=dyScale_pos (j-n)
  have hδ:=dyScale_pos j
  have hE:Δ⁻¹*δ=s:=by unfold Δ δ s;rw [show dyScale j=dyScale n*dyScale (j-n) by rw [←dyScale_mul,Nat.add_sub_of_le hn],←mul_assoc,inv_mul_cancel₀ hΔ.ne',one_mul]
  have hpU:p'∈unitCube (k+m):=by unfold p';rw [←hq];exact zoom_point_unit (j:=j) (n:=n) p
  have hDist:dist θ φ ≤ s:=snap_dist hs θ
  have H0:coordinateProjection θ p'=Δ⁻¹ • (coordinateProjection θ p-coordinateProjection θ q):=by
    change (coordinateProjectionLinear θ) (Δ⁻¹ • (p-q)) =_
    rw [map_smul,map_sub]
    rfl
  have H1:dist (coordinateProjection θ p') (affineFineZoom j n q c)≤s:=by
    rw [H0]
    change dist (Δ⁻¹ • (coordinateProjection θ p-coordinateProjection θ q)) (Δ⁻¹ • (snap δ (coordinateProjection θ p)-coordinateProjection θ q))≤s
    rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hΔ.le),←dist_eq_norm,dist_sub_right]
    exact (mul_le_mul_of_nonneg_left (snap_dist hδ (coordinateProjection θ p)) (inv_nonneg.mpr hΔ.le)).trans_eq hE
  have H2:dist (coordinateProjection φ p') (coordinateProjection θ p') ≤ (m:ℝ)*s:= (projection_parameter_dist_unit φ θ p' hpU).trans (mul_le_mul_of_nonneg_left (by rw [dist_comm];exact hDist) (by positivity))
  have H3:dist (coordinateProjection φ p') (affineFineZoom j n q c)≤((m+1:ℕ):ℝ)*s:=by
    have H:=dist_triangle (coordinateProjection φ p') (coordinateProjection θ p') (affineFineZoom j n q c)
    push_cast
    linarith only [H,H1,H2]
  change z∈affineCoarseNeighbors (m+2:ℕ) (directionParent j (j-n) g,gridIndex s (affineFineZoom j n q c))
  unfold z affinePairCode affineCoarseNeighbors
  refine Finset.mem_image.mpr ⟨_,gridNeighbors_mem (fun i=>?_ ),rfl⟩
  exact_mod_cast gridIndex_near hs _ _ (m+1) H3 i

end
end R339.CSWZ
