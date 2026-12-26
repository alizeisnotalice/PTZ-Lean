import R339.CSWZStickyVertical
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def referenceSlab {k m:ℕ}(Q:Finset (Param (k+m)))(θ0:Param (k*m))(Δ:ℝ)(u:Actual.Lattice k):Finset (Param (k+m)):=
  Q.filter fun p=> gridIndex Δ (coordinateProjection θ0 p)=u
lemma referenceSlab_mem {k m:ℕ}{Q:Finset (Param (k+m))}{θ0:Param (k*m)}{Δ:ℝ}{u:Actual.Lattice k}{p:Param (k+m)}:
    p∈referenceSlab Q θ0 Δ u↔p∈Q∧gridIndex Δ (coordinateProjection θ0 p)=u:=Finset.mem_filter

def normalizedX {k:ℕ}(δ Δ:ℝ)(u v:Actual.Lattice k):Param k:=Δ⁻¹ • (gridCenter δ v-gridCenter Δ u)
def stickyXSet {k m:ℕ}(Q0:Finset (Param (k+m)))(θ0:Param (k*m))(δ Δ:ℝ)(u:Actual.Lattice k):Finset (Param k):=
  (referenceSlab Q0 θ0 Δ u).image (fun p=> normalizedX δ Δ u (gridIndex δ (coordinateProjection θ0 p)))
def stickyYSet {k m:ℕ}(H:Finset (Actual.Lattice k×Actual.Lattice m))(s:ℝ)(u:Actual.Lattice k):Finset (Param m):=
  ((H.filter fun v=> v.1=u).image Prod.snd).image (gridCenter s)
def stickyGraphPoint {k m:ℕ}(θ0:Param (k*m))(δ Δ s:ℝ)(u:Actual.Lattice k)(p:Param (k+m)):Param k×Param m:=
  (normalizedX δ Δ u (gridIndex δ (coordinateProjection θ0 p)),snap s (rightCoord p:Param m))
def stickyGraph {k m:ℕ}(Q0 Q:Finset (Param (k+m)))(θ0:Param (k*m))(δ Δ s:ℝ)(H:Finset (Actual.Lattice k×Actual.Lattice m))(u:Actual.Lattice k):Finset (Param k×Param m):=
  (selectedHeavySlab Q0 Q θ0 Δ s H u).image (stickyGraphPoint θ0 δ Δ s u)

lemma normalizedX_injective {k:ℕ}{δ Δ:ℝ}(hδ:0 < δ)(hΔ:0 < Δ)(u:Actual.Lattice k):
    Function.Injective (normalizedX δ Δ u):=by
  intro x y h
  unfold normalizedX at h
  have H:=congrArg (fun z:Param k=> Δ • z) h
  simp only [smul_smul,mul_inv_cancel₀ hΔ.ne',one_smul,sub_left_inj] at H
  exact gridCenter_injective hδ H

lemma stickyX_card {k m:ℕ}(Q0:Finset (Param (k+m)))(θ0:Param (k*m)){δ Δ:ℝ}(hδ:0 < δ)(hΔ:0 < Δ)(u:Actual.Lattice k):
    (stickyXSet Q0 θ0 δ Δ u).card=projectionCoverCount δ ((referenceSlab Q0 θ0 Δ u).image (coordinateProjection θ0)):=by
  rw [projection_cover_code]
  unfold stickyXSet
  change ((referenceSlab Q0 θ0 Δ u).image (normalizedX δ Δ u ∘ (fun p=>gridIndex δ (coordinateProjection θ0 p)))).card=_
  rw [←Finset.image_image]
  exact Finset.card_image_of_injective _ (normalizedX_injective hδ hΔ u)

lemma stickyY_grid {k m:ℕ}(H:Finset (Actual.Lattice k×Actual.Lattice m))(s:ℝ)(u:Actual.Lattice k):
    GridPoints s (stickyYSet H s u):=by
  intro y hy
  obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hy
  exact ⟨v,rfl⟩

lemma normalizedX_grid {k j n:ℕ}(hn:n ≤ j)(u v:Actual.Lattice k):
    ∃q:Actual.Lattice k,normalizedX (dyScale j) (dyScale n) u v=gridCenter (dyScale (j-n)) q:=by
  let s:=dyScale (j-n)
  let Δ:=dyScale n
  have hΔ:=dyScale_pos n
  have hs:=dyScale_pos (j-n)
  have hδ:dyScale j=Δ*s:=by rw [←dyScale_mul,Nat.add_sub_of_le hn]
  refine ⟨fun i=> v i-(2:ℤ)^(j-n)*u i,?_⟩
  ext i
  unfold normalizedX
  change Δ⁻¹*((v i:ℝ)*dyScale j-(u i:ℝ)*Δ)=((v i-(2:ℤ)^(j-n)*u i:ℤ):ℝ)*s
  rw [hδ]
  push_cast
  have H:(2:ℝ)^(j-n)*s=1:=dyScale_pow_two_cancel _
  calc
    _=(v i:ℝ)*s-u i:=by field_simp [hΔ.ne'];ring
    _=_:=by rw [sub_mul,mul_comm ((2:ℝ)^(j-n)) (u i:ℝ),mul_assoc,H,mul_one]

lemma stickyX_grid {k m j n:ℕ}(hn:n ≤ j)(Q0:Finset (Param (k+m)))(θ0:Param (k*m))(u:Actual.Lattice k):
    GridPoints (dyScale (j-n)) (stickyXSet Q0 θ0 (dyScale j) (dyScale n) u):=by
  intro x hx
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
  exact normalizedX_grid hn _ _

lemma stickyX_box {k m j n:ℕ}(hn:n ≤ j)(Q0:Finset (Param (k+m)))(θ0:Param (k*m))(u:Actual.Lattice k):
    ∀x∈stickyXSet Q0 θ0 (dyScale j) (dyScale n) u,x∈unitCube k:=by
  intro x hx
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
  have hpU:= (referenceSlab_mem.mp hp).2
  have hSnap:gridIndex (dyScale n) (snap (dyScale j) (coordinateProjection θ0 p))=u:=
    (snap_coarse_index hn _).trans hpU
  have hC: snap (dyScale j) (coordinateProjection θ0 p)∈gridCell (dyScale n) u:=(gridCell_iff (dyScale_pos n) _ _).mpr hSnap
  intro i
  let Δ:=dyScale n
  let q:=snap (dyScale j) (coordinateProjection θ0 p)
  have hD:=dyScale_pos n
  have hlo: (u i:ℝ)*Δ ≤ q i:=(hC i).1
  have hhi:q i < ((u i:ℝ)+1)*Δ:=(hC i).2
  change 0 ≤ Δ⁻¹*(q i-(u i:ℝ)*Δ)∧Δ⁻¹*(q i-(u i:ℝ)*Δ) ≤ 1
  rw [←div_eq_inv_mul]
  refine ⟨div_nonneg (sub_nonneg.mpr hlo) hD.le,(div_le_iff₀ hD).mpr ?_⟩
  linarith [hhi]

lemma stickyY_witness {k m:ℕ}(Q0:Finset (Param (k+m)))(θ0:Param (k*m))(Δ s:ℝ)(u:Actual.Lattice k)
    (H:Finset (Actual.Lattice k×Actual.Lattice m))(hH:H⊆Q0.image (rectCode θ0 Δ s)):
    ∀y∈stickyYSet H s u,∃p∈Q0,snap s (rightCoord p:Param m)=y∧gridIndex Δ (coordinateProjection θ0 p)=u:=by
  intro y hy
  obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hy
  obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hv
  obtain ⟨hw,hwU⟩:=Finset.mem_filter.mp hw
  obtain ⟨p,hp,hCode⟩:=Finset.mem_image.mp (hH hw)
  refine ⟨p,hp,?_,?_⟩
  · change gridCenter s (gridIndex s (rightCoord p:Param m))=gridCenter s w.2
    exact congrArg (gridCenter s) (congrArg Prod.snd hCode)
  · exact (congrArg Prod.fst hCode).trans hwU

lemma stickyY_box {k m:ℕ}(Q0:Finset (Param (k+m)))(hQ:∀p∈Q0,p∈unitCube (k+m))(θ0:Param (k*m))(Δ s:ℝ)(hs:0 < s)
    (u:Actual.Lattice k)(H:Finset (Actual.Lattice k×Actual.Lattice m))(hH:H⊆Q0.image (rectCode θ0 Δ s)):
    ∀y∈stickyYSet H s u,y∈unitCube m:=by
  intro y hy
  obtain ⟨p,hp,hE,_⟩:=stickyY_witness Q0 θ0 Δ s u H hH y hy
  rw [←hE]
  exact snap_unit hs (fun i=> hQ p hp (Fin.natAdd k i))

lemma graph_subset_product {k m:ℕ}(Q0 Q:Finset (Param (k+m)))(θ0:Param (k*m))(δ Δ s:ℝ)
    (H:Finset (Actual.Lattice k×Actual.Lattice m))(u:Actual.Lattice k):
    stickyGraph Q0 Q θ0 δ Δ s H u⊆stickyXSet Q0 θ0 δ Δ u×ˢstickyYSet H s u:=by
  intro v hv
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hv
  obtain ⟨hp,hH,hU⟩:=selectedHeavySlab_mem.mp hp
  refine Finset.mem_product.mpr ⟨?_,?_⟩
  · exact Finset.mem_image.mpr ⟨p,referenceSlab_mem.mpr ⟨(Finset.mem_inter.mp hp).1,hU⟩,rfl⟩
  · refine Finset.mem_image.mpr ⟨gridIndex s (rightCoord p:Param m),?_,rfl⟩
    exact Finset.mem_image.mpr ⟨rectCode θ0 Δ s p,Finset.mem_filter.mpr ⟨hH,hU⟩,rfl⟩

lemma graph_mass_lower {k m:ℕ}(Q0 Q:Finset (Param (k+m)))(μ:Param (k+m) → ℝ)(θ0:Param (k*m)){δ Δ s:ℝ}
    (hδ:0 < δ)(hΔ:0 < Δ)(hs:0 < s)(H:Finset (Actual.Lattice k×Actual.Lattice m))(u:Actual.Lattice k)(B:ℝ)
    (hμ:∀p∈Q0,0 ≤ μ p)(hB:∀v:Actual.Lattice k×Actual.Lattice m,finiteMass (rectCell Q0 θ0 δ s v) μ ≤ B):
    finiteMass (selectedHeavySlab Q0 Q θ0 Δ s H u) μ ≤ B*((stickyGraph Q0 Q θ0 δ Δ s H u).card:ℝ):=by
  let W:=selectedHeavySlab Q0 Q θ0 Δ s H u
  let f:=rectCode θ0 δ s
  let F:=W.image f
  have hEq:finiteMass W μ=∑v∈F,finiteMass (W.filter fun p=> f p=v) μ:=
    (Finset.sum_fiberwise_of_maps_to (fun p hp=> Finset.mem_image_of_mem _ hp) μ).symm
  have hBound:∀v∈F,finiteMass (W.filter fun p=> f p=v) μ ≤ B:=by
    intro v hv
    have hSub:W.filter (fun p=> f p=v)⊆rectCell Q0 θ0 δ s v:=by
      intro p hp
      obtain ⟨hp,hcode⟩:=Finset.mem_filter.mp hp
      exact rectCell_mem.mpr ⟨(Finset.mem_inter.mp (selectedHeavySlab_mem.mp hp).1).1,hcode⟩
    exact (finiteMass_mono hSub (fun p hp=> hμ p (rectCell_mem.mp hp).1)).trans (hB v)
  let g:=fun v:Actual.Lattice k×Actual.Lattice m=> (normalizedX δ Δ u v.1,gridCenter s v.2)
  have hInj:Function.Injective g:=by
    intro v v' he
    exact Prod.ext (normalizedX_injective hδ hΔ u (congrArg Prod.fst he)) (gridCenter_injective hs (congrArg Prod.snd he))
  have hG:F.image g=stickyGraph Q0 Q θ0 δ Δ s H u:=by
    unfold F stickyGraph
    rw [Finset.image_image]
    rfl
  have hCard:(stickyGraph Q0 Q θ0 δ Δ s H u).card=F.card:=by rw [←hG,Finset.card_image_of_injective _ hInj]
  rw [hCard]
  calc
    _=∑v∈F,finiteMass (W.filter fun p=> f p=v) μ:=hEq
    _ ≤ ∑_v∈F,B:=Finset.sum_le_sum hBound
    _=_:=by simp;ring

end
end R339.CSWZ
