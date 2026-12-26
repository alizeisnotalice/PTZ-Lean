import R339.CSWZPositiveCriticalTransfer
import R339.CSWZCriticalStrictCube
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

lemma intDirection_literalSpread {B j k m:ℕ}{F:Finset (Fin (k*m)→ℕ)}{s C:ℝ}
    (hF:cellUnion (2^B) j F⊆unitCube (k*m))(h:LiteralSpread B j F s C):
    directionGridSpread (B*j) (F.image intDirection) s C:=by
  intro T hT l hSing
  have ht:∀g∈T,StrictGridDirection (B*j) g:=by
    intro g hg
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp (hT hg)
    exact literalDirection_strict hF hu
  let V:=T.image natDirection
  have hV:V⊆F:=by
    intro u hu
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hu
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp (hT hg)
    simpa only [natDirection_intDirection] using hw
  have hCell:cellUnion (2^B) j V=indexedCellUnion (gridCell (dyScale (B*j))) T:=natDirection_cellUnion T ht
  have H:=h V hV l (fun x hx=>by rw [hCell] at hx ⊢;exact hSing x hx)
  rw [show V.card=T.card from Finset.card_image_of_injOn (natDirection_injOn ht)] at H
  rw [Finset.card_image_of_injective _ intDirection_injective]
  exact H

lemma coordinateProjection_halfReflect {k m:ℕ}(δ:ℝ)(θ:Param (k*m))(p:Param (k+m)):
    coordinateProjection θ (halfReflectOutput δ p)=reflectOffset δ (graphOffset θ p):=by
  funext i
  simp only [coordinateProjection,halfReflect_left,halfReflect_right,reflectOffset,graphOffset]
  ring

/-- The reverse actual reflected incidence count, from literal
natural direction labels into positive integer affine-cell labels. -/
theorem reflected_positive_affine_count {B j k m:ℕ}
    (F:Finset (Fin (k*m)→ℕ))(P:Finset (Param (k+m)))
    (S:Param (k+m)→Finset (Fin (k*m)→ℕ))(hS:∀p∈P,S p⊆F):
    let δ:=baseScale B j
    let R:=halfReflectOutput (k:=k) (m:=m) δ
    let S':=fun p=>(S (R p)).image intDirection
    (affineGridFamily (B*j) (P.image R) S').card≤
      (5:ℕ)^k*(affineCellCount (B:=B) (N:=j) F P S).card:=by
  let δ:=baseScale B j
  let R:=halfReflectOutput (k:=k) (m:=m) δ
  let S':=fun p=>(S (R p)).image intDirection
  let A:=affineCellCount (B:=B) (N:=j) F P S
  let N:=fun c:(Fin (k*m)→ℕ)×Lattice k=>
    (gridNeighbors 2 (gridIndex δ (reflectOffset δ (gridCenter δ c.2)))).image (fun v=>(intDirection c.1,v))
  have hδ:=baseScale_pos B j
  have hSub:affineGridFamily (B*j) (P.image R) S'⊆A.biUnion N:=by
    intro z hz
    obtain ⟨q,hq,v,hv,rfl⟩:=affineGridFamily_mem.mp hz
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    unfold S' at hv
    rw [show R (R p)=p from halfReflect_invol δ p] at hv
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hv
    let θ:=directionCenter B j g
    let c:=(g,gridIndex δ (graphOffset θ p))
    have hc:c∈A:=by
      unfold A affineCellCount c
      exact Finset.mem_biUnion.mpr ⟨g,hS p hp hg,Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr
        ⟨_,Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hg⟩,rfl⟩,rfl⟩,rfl⟩⟩
    refine Finset.mem_biUnion.mpr ⟨c,hc,?_⟩
    unfold N
    refine Finset.mem_image.mpr ⟨_,?_ ,rfl⟩
    change gridIndex δ (coordinateProjection (gridCenter (dyScale (B*j)) (intDirection g)) (R p))∈
      gridNeighbors 2 (gridIndex δ (reflectOffset δ (gridCenter δ (gridIndex δ (graphOffset θ p)))))
    rw [gridCenter_intDirection,coordinateProjection_halfReflect]
    refine gridNeighbors_mem (fun i=>?_ )
    have hD:dist (reflectOffset δ (graphOffset θ p))
        (reflectOffset δ (gridCenter δ (gridIndex δ (graphOffset θ p)))) ≤ (1:ℕ)*δ:=by
      rw [reflectOffset_dist]
      simpa using snap_dist hδ (graphOffset θ p)
    exact_mod_cast gridIndex_near hδ _ _ 1 hD i
  have hN:∀c∈A,(N c).card=5^k:=by
    intro c hc
    unfold N
    rw [Finset.card_image_of_injective _ (fun _ _ h=>congrArg Prod.snd h),gridNeighbors_card (by norm_num:0 ≤ (2:ℤ))]
    rfl
  calc
    _ ≤ ∑c∈A,(N c).card:=(Finset.card_le_card hSub).trans Finset.card_biUnion_le
    _=∑_c∈A,5^k:=Finset.sum_congr rfl hN
    _=_:=by simp;ring

theorem PositiveCriticalFurst_strict {B k m:ℕ}(hB:0 < B){s η:ℝ}(H:PositiveCriticalFurst B k m s η):
    StrictCriticalFurst B k m s η:=by
  intro ρ hρ
  obtain ⟨ε,J0,he,hEst⟩:=H (ρ/2) (by linarith)
  have hTail:∀ᶠ j:ℕ in atTop,(baseScale B j)^(ρ/2) < ((5:ℝ)^k)⁻¹:=
    (baseScale_positive_power_tendsto hB (by linarith:0 < ρ/2)).eventually (gt_mem_nhds (by positivity))
  obtain ⟨J1,hJ1⟩:=eventually_atTop.mp hTail
  refine ⟨ε,max J0 J1,he,?_⟩
  intro j hj F hF hFC P hP hHalf hPg hPF M hM S hS
  let δ:=baseScale B j
  let R:=halfReflectOutput (k:=k) (m:=m) δ
  let Q:=P.image R
  let S':=fun p=>(S (R p)).image intDirection
  have hδ:=baseScale_pos B j
  have hQ:Q.Nonempty:=hP.image _
  have hQG:GridPoints δ Q:=halfReflect_grid hPg
  have hQHalf:∀p∈Q,∀i,0 ≤ p i∧p i < 1:=by
    intro p hp
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    exact halfReflect_half (hPg x hx) (hHalf x hx)
  have hQF:LiteralGridFrostman δ (k:ℝ) (δ^(-ε)) (B*j) Q:=halfReflect_Frostman_exact hPg hPF
  have hSc:∀p∈Q,(S' p).card=M:=by
    intro p hp
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    unfold S'
    rw [show R (R x)=x from halfReflect_invol δ x,Finset.card_image_of_injective _ intDirection_injective,(hS x hx).2.1]
  have hDir:∀p∈Q,∀g∈S' p,StrictGridDirection (B*j) g:=by
    intro p hp g hg
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    unfold S' at hg
    rw [show R (R x)=x from halfReflect_invol δ x] at hg
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hg
    exact literalDirection_strict hFC ((hS x hx).1 hv)
  have hSp:∀p∈Q,directionGridSpread (B*j) (S' p) s (δ^(-ε)):=by
    intro p hp
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    unfold S'
    rw [show R (R x)=x from halfReflect_invol δ x]
    exact intDirection_literalSpread ((by
      intro θ hθ
      obtain ⟨v,hv,hθv⟩:=Set.mem_iUnion₂.mp hθ
      exact hFC (Set.mem_iUnion₂.mpr ⟨v,(hS x hx).1 hv,hθv⟩))) (hS x hx).2.2
  have hLow:=hEst j ((le_max_left _ _).trans hj) Q hQ hQHalf hQG hQF M hM S' hSc hDir hSp
  have hUp:((affineGridFamily (B*j) Q S').card:ℝ) ≤ (5:ℝ)^k*(affineCellCount (B:=B) (N:=j) F P S).card:=by
    exact_mod_cast reflected_positive_affine_count F P S (fun p hp=>(hS p hp).1)
  have hSmall:(5:ℝ)^k*δ^(ρ/2) ≤ 1:=by
    have H0:=hJ1 j ((le_max_right _ _).trans hj)
    change δ^(ρ/2) < ((5:ℝ)^k)⁻¹ at H0
    exact (lt_of_lt_of_le (mul_lt_mul_of_pos_left H0 (by positivity)) (by rw [mul_inv_cancel₀ (by positivity)])).le
  have hFinal:(5:ℝ)^k*(δ^(η+ρ-(k:ℝ))*(M:ℝ)) ≤ δ^(η+ρ/2-(k:ℝ))*(M:ℝ):=by
    rw [show δ^(η+ρ-(k:ℝ))=δ^(ρ/2)*δ^(η+ρ/2-(k:ℝ)) by rw [←Real.rpow_add hδ];congr 1;ring]
    calc
      _=((5:ℝ)^k*δ^(ρ/2))*(δ^(η+ρ/2-(k:ℝ))*(M:ℝ)):=by ring
      _ ≤ _:=mul_le_of_le_one_left (by positivity) hSmall
  exact le_of_mul_le_mul_left (hFinal.trans (hLow.trans hUp)) (by positivity:0 < (5:ℝ)^k)

theorem PositiveCriticalFurst_to_actual {B k m:ℕ}(hB:0 < B){s η:ℝ}(H:PositiveCriticalFurst B k m s η):
    CriticalFurst B k m s η:=strict_to_critical hB (PositiveCriticalFurst_strict hB H)
end
end R339.CSWZ
