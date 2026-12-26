import R339.CSWZFurstRegularGeometry
import R339.CSWZDescendantCounts
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000

/-- Exact commutation of dyadic snapping and a zoom inside an
occupied coarse cube; no approximate orientation conversion. -/
lemma snap_zoomMap {d j n:ℕ}(hn:n ≤ j)(p q:Param d)(hq:snap (dyScale n) p=q):
    snap (dyScale (j-n)) (zoomMap n q p)=zoomMap n q (snap (dyScale j) p):=by
  let Δ:=dyScale n
  let δ:=dyScale j
  let s:=dyScale (j-n)
  let p0:=snap δ p
  have hΔ:=dyScale_pos n
  have hδ:=dyScale_pos j
  have hs:=dyScale_pos (j-n)
  have hEq:δ=Δ*s:=by unfold δ Δ s;rw [←dyScale_mul,Nat.add_sub_of_le hn]
  have hq0:snap Δ p0=q:=by unfold Δ p0 δ;rw [snap_nested hn,hq]
  have hGrid:GridPoints δ ({p0}:Finset (Param d)):=by
    intro z hz
    have H:z=p0:=Finset.mem_singleton.mp hz
    exact ⟨gridIndex δ p,by rw [H];rfl⟩
  have hzGrid:=zoomPoints_grid hn ({p0}:Finset (Param d)) hGrid q (fun x hx=>by rw [Finset.mem_singleton.mp hx];exact hq0)
  obtain ⟨u,hu⟩:=hzGrid (zoomMap n q p0) (Finset.mem_image.mpr ⟨p0,Finset.mem_singleton_self _,rfl⟩)
  have hCell:zoomMap n q p∈gridCell s u:=by
    intro i
    have HP:=((gridCell_iff hδ p (gridIndex δ p)).mpr rfl) i
    have Hp0:p0 i=(gridIndex δ p i:ℝ)*δ:=by rfl
    have hU:Δ⁻¹*(p0 i-q i)=(u i:ℝ)*s:=congrFun hu i
    have hL:0 ≤ Δ⁻¹*(p i-p0 i):=by rw [Hp0];exact mul_nonneg (inv_nonneg.mpr hΔ.le) (sub_nonneg.mpr HP.1)
    have hR:Δ⁻¹*(p i-p0 i) < s:=by
      have H:p i-p0 i < δ:=by rw [Hp0];nlinarith only [HP.2]
      have H1:=mul_lt_mul_of_pos_left H (inv_pos.mpr hΔ)
      rw [hEq,←mul_assoc,inv_mul_cancel₀ hΔ.ne',one_mul] at H1
      exact H1
    change (u i:ℝ)*s ≤ Δ⁻¹*(p i-q i)∧Δ⁻¹*(p i-q i) < ((u i:ℝ)+1)*s
    constructor <;> linarith only [hU,hL,hR,show Δ⁻¹*(p i-q i)=Δ⁻¹*(p0 i-q i)+Δ⁻¹*(p i-p0 i) by ring]
  change gridCenter s (gridIndex s (zoomMap n q p))=zoomMap n q p0
  rw [(gridCell_iff hs _ _).mp hCell,hu]

lemma cubeDesc_parent {d B i j:ℕ}(hij:i ≤ j)(P:Finset (Param d))(q:Param d):
    cubeParent B j (descendants B i (j+1) P q)=descendants B i j P q:=by
  ext v
  constructor
  · intro hv
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨hxP,hxQ⟩:=Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨?_,?_⟩
    · have H:=Finset.mem_image_of_mem (snap (baseScale B j)) hxP
      rwa [show (cubeParent B (j+1) P).image (snap (baseScale B j))=cubeParent B j P from cubeParent_nested (Nat.le_succ j) P] at H
    · rwa [snap_base_nested hij]
  · intro hv
    obtain ⟨hvP,hvQ⟩:=Finset.mem_filter.mp hv
    have H:v∈cubeParent B j (cubeParent B (j+1) P):=by rwa [cubeParent_nested (Nat.le_succ j)]
    obtain ⟨x,hx,hxV⟩:=Finset.mem_image.mp H
    refine Finset.mem_image.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,?_⟩,hxV⟩
    rw [←snap_base_nested hij x,hxV]
    exact hvQ

/-- Normalized descendant levels, all genuine grid points. -/
def uniformZoomLevel {d:ℕ}(B i h:ℕ)(P:Finset (Param d))(q:Param d):Finset (Param d):=
  zoomPoints (B*i) q (descendants B i (i+h) P q)

lemma uniformZoom_parent {d B i h:ℕ}(P:Finset (Param d))(q:Param d):
    cubeParent B h (uniformZoomLevel B i (h+1) P q)=uniformZoomLevel B i h P q:=by
  unfold cubeParent uniformZoomLevel zoomPoints
  rw [Finset.image_image]
  have H:∀p∈descendants B i (i+(h+1)) P q,
      snap (baseScale B h) (zoomMap (B*i) q p)=zoomMap (B*i) q (snap (baseScale B (i+h)) p):=by
    intro p hp
    have hpQ: snap (dyScale (B*i)) p=q:=(Finset.mem_filter.mp hp).2
    have hle:B*i ≤ B*(i+h):=Nat.mul_le_mul_left B (by omega)
    have he:B*(i+h)-B*i=B*h:=by rw [Nat.mul_add,Nat.add_sub_cancel_left]
    have H':=snap_zoomMap hle p q hpQ
    rwa [he] at H'
  have Hcomp:(descendants B i (i+(h+1)) P q).image (snap (baseScale B h) ∘ zoomMap (B*i) q)=
      (descendants B i (i+(h+1)) P q).image (zoomMap (B*i) q ∘ snap (baseScale B (i+h))):=
    Finset.image_congr (fun p hp=>H p hp)
  rw [Hcomp,←Finset.image_image,show i+(h+1)=i+h+1 by omega]
  change (cubeParent B (i+h) (descendants B i (i+h+1) P q)).image _=_
  rw [cubeDesc_parent (by omega:i ≤ i+h)]

lemma uniformZoom_card {d B i h:ℕ}(P:Finset (Param d))(q:Param d):
    (uniformZoomLevel B i h P q).card=(descendants B i (i+h) P q).card:=zoomPoints_card _ _ _

lemma uniformZoom_child_eq {d B i h:ℕ}(P:Finset (Param d))(q v:Param d)
    (hv:v∈descendants B i (i+h) P q):
    cubeChildren B h (uniformZoomLevel B i (h+1) P q) (zoomMap (B*i) q v)=
      zoomPoints (B*i) q (cubeChildren B (i+h) (cubeParent B (i+h+1) P) v):=by
  have hle:B*i ≤ B*(i+h):=Nat.mul_le_mul_left B (by omega)
  have he:B*(i+h)-B*i=B*h:=by rw [Nat.mul_add,Nat.add_sub_cancel_left]
  have hq:snap (baseScale B i) v=q:=(Finset.mem_filter.mp hv).2
  ext z
  constructor
  · intro hz
    obtain ⟨hz0,hz1⟩:=Finset.mem_filter.mp hz
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz0
    have hpQ:snap (baseScale B i) p=q:=(Finset.mem_filter.mp hp).2
    have H:=snap_zoomMap hle p q hpQ
    rw [he] at H
    change snap (dyScale (B*h)) (zoomMap (B*i) q p)=zoomMap (B*i) q v at hz1
    rw [H] at hz1
    have hpV:=zoomMap_injective _ _ hz1
    exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨by simpa [Nat.add_assoc] using (Finset.mem_filter.mp hp).1,hpV⟩,rfl⟩
  · intro hz
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨hpP,hpV⟩:=Finset.mem_filter.mp hp
    have hpQ:snap (baseScale B i) p=q:=by rw [←snap_base_nested (by omega:i ≤ i+h) p,hpV];exact hq
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨by simpa [Nat.add_assoc] using hpP,hpQ⟩,rfl⟩,?_⟩
    have H:=snap_zoomMap hle p q hpQ
    rw [he] at H
    change snap (dyScale (B*h)) (zoomMap (B*i) q p)=zoomMap (B*i) q v
    rw [H]
    exact congrArg (zoomMap (B*i) q) hpV

/-- Actual normalized occupied descendants inherit uniformity and
the original branching ratio at every relative block scale. -/
theorem uniformZoom_actual {d B n i:ℕ}{P:Finset (Param d)}
    (hPg:GridPoints (baseScale B n) P)(hU:CubeUniform B n P)
    (hi:i ≤ n){q:Param d}(hq:q∈cubeParent B i P):
    ∀h ≤ n-i,CubeUniform B h (uniformZoomLevel B i h P q)∧
      ((uniformZoomLevel B i h P q).card:ℝ)=(cubeParent B (i+h) P).card/(cubeParent B i P).card:=by
  have hLevels:=cubeUniform_levels hPg hU
  intro h hh
  have hih:i+h ≤ n:=by omega
  refine ⟨?_,by rw [uniformZoom_card];exact descendant_ratio hPg hU (by omega) hih hq⟩
  induction h with
  |zero=>
    unfold CubeUniform uniformZoomLevel
    simp only [Nat.add_zero,descendants_self P hq]
    exact (Finset.singleton_nonempty _).image _
  |succ h ih=>
    have h':h ≤ n-i:=by omega
    obtain ⟨b,hb,hBranch⟩:=hLevels.2 (i+h) (by omega)
    refine ⟨b,hb,?_,?_⟩
    · rw [uniformZoom_parent]
      exact ih h' (by omega)
    · intro z hz
      rw [uniformZoom_parent] at hz
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hz
      rw [uniformZoom_child_eq P q v hv,zoomPoints_card]
      exact hBranch v (Finset.mem_filter.mp hv).1

lemma uniformZoom_coarse {d B i h l:ℕ}(hl:l ≤ h)(P:Finset (Param d))(q:Param d):
    cubeParent B l (uniformZoomLevel B i h P q)=uniformZoomLevel B i l P q:=by
  obtain ⟨a,rfl⟩:=Nat.exists_eq_add_of_le hl
  induction a with
  |zero=>
    -- Direct grid identity on the zoomed level, from exact snapping.
    unfold cubeParent uniformZoomLevel zoomPoints
    rw [Nat.add_zero,Finset.image_image]
    apply Finset.image_congr
    intro p hp
    have hpQ:snap (baseScale B i) p=q:=(Finset.mem_filter.mp hp).2
    have hle:B*i ≤ B*(i+l):=Nat.mul_le_mul_left B (by omega)
    have he:B*(i+l)-B*i=B*l:=by rw [Nat.mul_add,Nat.add_sub_cancel_left]
    have H:=snap_zoomMap hle p q hpQ
    rw [he] at H
    have hId:=snap_id_grid (baseScale_pos B (i+l)) p (cubeParent_grid B (i+l) P p (Finset.mem_filter.mp hp).1)
    change snap (baseScale B l) (zoomMap (B*i) q p)=zoomMap (B*i) q (snap (baseScale B (i+l)) p) at H
    rw [hId] at H
    simpa only [Function.comp_apply] using H
  |succ a ih=>
    rw [Nat.add_succ,←cubeParent_nested (Nat.le_add_right l a),uniformZoom_parent]
    exact ih (by omega)

end
end R339.CSWZ
