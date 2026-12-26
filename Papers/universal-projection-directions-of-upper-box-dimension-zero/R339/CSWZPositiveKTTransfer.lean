import R339.CSWZCriticalToKT
import R339.CSWZHalfReflectGrid
import R339.CSWZNatDirectionTransfer
import R339.CSWZFurstGridGeometry
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000

def reflectOffset {k:ℕ}(δ:ℝ)(y:Param k):Param k:=fun i=>1-δ-y i

lemma reflectOffset_dist {k:ℕ}(δ:ℝ)(x y:Param k):
    dist (reflectOffset δ x) (reflectOffset δ y)=dist x y:=by
  have hLe:∀x y:Param k,dist (reflectOffset δ x) (reflectOffset δ y) ≤ dist x y:=by
    intro x y
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    rw [reflectOffset,reflectOffset,Real.dist_eq,show 1-δ-x i-(1-δ-y i)=y i-x i by ring,abs_sub_comm]
    exact dist_le_pi_dist x y i
  have hI:Function.Involutive (reflectOffset (k:=k) δ):=by
    intro z;funext i;simp [reflectOffset]
  exact le_antisymm (hLe x y) (by have H:=hLe (reflectOffset δ x) (reflectOffset δ y);rwa [hI x,hI y] at H)

lemma halfReflect_graphOffset {k m:ℕ}(δ:ℝ)(θ:Param (k*m))(p:Param (k+m)):
    graphOffset θ (halfReflectOutput δ p)=reflectOffset δ (coordinateProjection θ p):=by
  funext i
  simp only [graphOffset,halfReflect_left,halfReflect_right,reflectOffset,coordinateProjection]
  ring

/-- Actual integer-to-natural graph-cell reflection receiver. Each
original affine cell pays at most 5^k output-neighbor cells, with
the original direction label preserved. -/
theorem positive_affine_count_reflected {B j k m:ℕ}
    (P:Finset (Param (k+m)))(S:Param (k+m)→Finset (Lattice (k*m)))
    (hDir:∀p∈P,∀g∈S p,StrictGridDirection (B*j) g):
    let δ:=baseScale B j
    let R:=halfReflectOutput (k:=k) (m:=m) δ
    let F:=(P.biUnion S).image natDirection
    let S':=fun p=>(S (R p)).image natDirection
    (affineCellCount (B:=B) (N:=j) F (P.image R) S').card≤
      (5:ℕ)^k*(affineGridFamily (B*j) P S).card:=by
  let δ:=baseScale B j
  let R:=halfReflectOutput (k:=k) (m:=m) δ
  let F:=(P.biUnion S).image natDirection
  let S':=fun p=>(S (R p)).image natDirection
  let A:=affineGridFamily (B*j) P S
  let N:=fun c:AffineGridCode k m=>(gridNeighbors 2 (gridIndex δ (reflectOffset δ (gridCenter δ c.2)))).image
    (fun v=>(natDirection c.1,v))
  have hδ:=baseScale_pos B j
  have hSub:affineCellCount (B:=B) (N:=j) F (P.image R) S'⊆A.biUnion N:=by
    intro z hz
    obtain ⟨a,ha,hz⟩:=Finset.mem_biUnion.mp hz
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hv
    obtain ⟨p',hp',rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨hpP,hpS⟩:=Finset.mem_filter.mp hp'
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hpP
    unfold S' at hpS
    rw [show R (R p)=p from halfReflect_invol δ p] at hpS
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hpS
    let c:=affinePairCode (B*j) p g
    have hc:c∈A:=affineGridFamily_mem.mpr ⟨p,hp,g,hg,rfl⟩
    refine Finset.mem_biUnion.mpr ⟨c,hc,?_⟩
    unfold N
    refine Finset.mem_image.mpr ⟨_,?_ ,rfl⟩
    have hθ:directionCenter B j (natDirection g)=gridCenter δ g:=by
      rw [←gridCenter_intDirection,intDirection_natDirection (hDir p hp g hg)]
      rfl
    rw [hθ]
    change gridIndex δ (graphOffset (gridCenter δ g) (halfReflectOutput δ p))∈
      gridNeighbors 2 (gridIndex δ (reflectOffset δ (gridCenter δ (gridIndex δ (coordinateProjection (gridCenter δ g) p)))))
    rw [halfReflect_graphOffset]
    refine gridNeighbors_mem (fun i=>?_ )
    have hD:dist (reflectOffset δ (coordinateProjection (gridCenter δ g) p))
        (reflectOffset δ (gridCenter δ (gridIndex δ (coordinateProjection (gridCenter δ g) p)))) ≤ (1:ℕ)*δ:=by
      rw [reflectOffset_dist]
      simpa using snap_dist hδ (coordinateProjection (gridCenter δ g) p)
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

/-- Katz–Tao gain in the actual positive projection chart, with
strictly half-open direction cells and arbitrary point-dependent
shadings. -/
def PositiveKTFurst (B k m:ℕ)(s η:ℝ):Prop:=
  ∀ρ:ℝ,0 < ρ→∃ε:ℝ,∃J:ℕ,0 < ε∧
    ∀j ≥ J,∀P:Finset (Param (k+m)),P.Nonempty→(∀p∈P,∀i,0 ≤ p i∧p i < 1)→
    GridPoints (baseScale B j) P→
    LiteralGridKatzTao (baseScale B j) (k:ℝ) ((baseScale B j)^(-ε)) (B*j) P→
    ∀M:ℕ,0 < M→∀S:Param (k+m)→Finset (Lattice (k*m)),
      (∀p∈P,(S p).card=M)→(∀p∈P,∀g∈S p,StrictGridDirection (B*j) g)→
      (∀p∈P,directionGridSpread (B*j) (S p) s ((baseScale B j)^(-ε)))→
      (baseScale B j)^(η+ρ)*(P.card:ℝ)*(M:ℝ) ≤ (affineGridFamily (B*j) P S).card

theorem KTFurst_positive {B k m:ℕ}(hB:0 < B){s η:ℝ}(hKT:KTFurst B k m s η):
    PositiveKTFurst B k m s η:=by
  intro ρ hρ
  obtain ⟨ε,J0,he,hEst⟩:=hKT (ρ/2) (by linarith)
  have hTail:∀ᶠ j:ℕ in atTop,(baseScale B j)^(ρ/2) < ((5:ℝ)^k)⁻¹:=
    (baseScale_positive_power_tendsto hB (by linarith:0 < ρ/2)).eventually (gt_mem_nhds (by positivity))
  obtain ⟨J1,hJ1⟩:=eventually_atTop.mp hTail
  refine ⟨ε,max J0 J1,he,?_⟩
  intro j hj P hP hHalf hPg hPKT M hM S hS hDir hSp
  let δ:=baseScale B j
  let R:=halfReflectOutput (k:=k) (m:=m) δ
  let Q:=P.image R
  let F:=(P.biUnion S).image natDirection
  let S':=fun p=>(S (R p)).image natDirection
  have hδ:=baseScale_pos B j
  have hQ:Q.Nonempty:=hP.image _
  have hQG:GridPoints δ Q:=halfReflect_grid hPg
  have hQHalf:∀p∈Q,∀i,0 ≤ p i∧p i < 1:=by
    intro p hp
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    exact halfReflect_half (hPg x hx) (hHalf x hx)
  have hQKT:LiteralGridKatzTao δ (k:ℝ) (δ^(-ε)) (B*j) Q:=halfReflect_KT_exact hPg hPKT
  have hF:F.Nonempty:=by
    obtain ⟨p,hp⟩:=hP
    have hSpos:0 < (S p).card:=by rw [hS p hp];exact hM
    obtain ⟨g,hg⟩:=Finset.card_pos.mp hSpos
    exact ⟨natDirection g,Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨p,hp,hg⟩)⟩
  have hFC:cellUnion (2^B) j F⊆unitCube (k*m):=natDirection_unitCells _ (fun g hg=>by
    obtain ⟨p,hp,hg⟩:=Finset.mem_biUnion.mp hg;exact hDir p hp g hg)
  have hS':∀p∈Q,S' p⊆F∧(S' p).card=M∧LiteralSpread B j (S' p) s (δ^(-ε)):=by
    intro p hp
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hp
    unfold S'
    rw [show R (R x)=x from halfReflect_invol δ x]
    refine ⟨Finset.image_subset_image (fun g hg=>Finset.mem_biUnion.mpr ⟨x,hx,hg⟩),?_,?_⟩
    · rw [Finset.card_image_of_injOn (natDirection_injOn (hDir x hx)),hS x hx]
    · exact natDirection_literalSpread (hDir x hx) (hSp x hx)
  have hLow:=hEst j ((le_max_left _ _).trans hj) F hF hFC Q hQ hQHalf hQG hQKT M hM S' hS'
  have hCount:Q.card=P.card:=Finset.card_image_of_injective _ (halfReflect_invol δ).injective
  rw [hCount] at hLow
  have hUp:((affineCellCount (B:=B) (N:=j) F Q S').card:ℝ) ≤ (5:ℝ)^k*(affineGridFamily (B*j) P S).card:=by
    exact_mod_cast positive_affine_count_reflected P S hDir
  have hSmall:(5:ℝ)^k*δ^(ρ/2) ≤ 1:=by
    have H:=hJ1 j ((le_max_right _ _).trans hj)
    change δ^(ρ/2) < ((5:ℝ)^k)⁻¹ at H
    exact (lt_of_lt_of_le (mul_lt_mul_of_pos_left H (by positivity)) (by rw [mul_inv_cancel₀ (by positivity)])).le
  have hFinal:(5:ℝ)^k*(δ^(η+ρ)*(P.card:ℝ)*(M:ℝ)) ≤ δ^(η+ρ/2)*(P.card:ℝ)*(M:ℝ):=by
    rw [show δ^(η+ρ)=δ^(ρ/2)*δ^(η+ρ/2) by rw [←Real.rpow_add hδ];congr 1;ring]
    calc
      _=((5:ℝ)^k*δ^(ρ/2))*(δ^(η+ρ/2)*(P.card:ℝ)*(M:ℝ)):=by ring
      _ ≤ _:=mul_le_of_le_one_left (by positivity) hSmall
  exact le_of_mul_le_mul_left (hFinal.trans (hLow.trans hUp)) (by positivity:0 < (5:ℝ)^k)

end
end R339.CSWZ
