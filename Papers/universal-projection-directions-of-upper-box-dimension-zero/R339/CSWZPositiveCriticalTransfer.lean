import R339.CSWZPositiveKTTransfer
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000
theorem halfReflect_Frostman_exact {k m J:ℕ}{P:Finset (Param (k+m))}(hP:GridPoints (dyScale J) P)
    {t C:ℝ}(hKT:LiteralGridFrostman (dyScale J) t C J P):
    LiteralGridFrostman (dyScale J) t C J (P.image (halfReflectOutput (dyScale J))):=by
  intro i hi v
  let R:=halfReflectOutput (k:=k) (m:=m) (dyScale J)
  have HE:(P.image R).filter (fun x=>x∈gridCell (dyScale i) v)=
      (P.filter fun p=>p∈gridCell (dyScale i) (halfReflectLabel i v)).image R:=by
    ext x
    constructor
    · intro hx
      obtain ⟨hxP,hx⟩:=Finset.mem_filter.mp hx
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hxP
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,(halfReflect_cell_iff hi (hP p hp)).mp hx⟩,rfl⟩
    · intro hx
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
      obtain ⟨hpP,hpV⟩:=Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hpP,(halfReflect_cell_iff hi (hP p hpP)).mpr hpV⟩
  have H:=hKT i hi (halfReflectLabel i v)
  rw [gridPoint_card (dyScale_pos J) (gridPoint_subset hP (Finset.filter_subset _ _)),gridPoint_card (dyScale_pos J) hP] at H
  rw [gridPoint_card (dyScale_pos J) (gridPoint_subset (halfReflect_grid hP) (Finset.filter_subset _ _)),HE,
    Finset.card_image_of_injective _ (halfReflect_invol (dyScale J)).injective,
    gridPoint_card (dyScale_pos J) (halfReflect_grid hP),Finset.card_image_of_injective _ (halfReflect_invol (dyScale J)).injective]
  exact H

/-- Critical Frostman gain in the actual positive projection chart, with
strictly half-open direction cells and arbitrary point-dependent
shadings. -/
def PositiveCriticalFurst (B k m:ℕ)(s η:ℝ):Prop:=
  ∀ρ:ℝ,0 < ρ→∃ε:ℝ,∃J:ℕ,0 < ε∧
    ∀j ≥ J,∀P:Finset (Param (k+m)),P.Nonempty→(∀p∈P,∀i,0 ≤ p i∧p i < 1)→
    GridPoints (baseScale B j) P→
    LiteralGridFrostman (baseScale B j) (k:ℝ) ((baseScale B j)^(-ε)) (B*j) P→
    ∀M:ℕ,0 < M→∀S:Param (k+m)→Finset (Lattice (k*m)),
      (∀p∈P,(S p).card=M)→(∀p∈P,∀g∈S p,StrictGridDirection (B*j) g)→
      (∀p∈P,directionGridSpread (B*j) (S p) s ((baseScale B j)^(-ε)))→
      (baseScale B j)^(η+ρ-(k:ℝ))*(M:ℝ) ≤ (affineGridFamily (B*j) P S).card

theorem CriticalFurst_positive {B k m:ℕ}(hB:0 < B){s η:ℝ}(hKT:CriticalFurst B k m s η):
    PositiveCriticalFurst B k m s η:=by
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
  have hQKT:LiteralGridFrostman δ (k:ℝ) (δ^(-ε)) (B*j) Q:=halfReflect_Frostman_exact hPg hPKT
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
  have hQBox:∀p∈Q,p∈unitCube (k+m):=fun p hp i=>⟨(hQHalf p hp i).1,(hQHalf p hp i).2.le⟩
  have hLow:=hEst j ((le_max_left _ _).trans hj) F hF hFC Q hQ hQBox hQG hQKT M hM S' hS'
  have hUp:((affineCellCount (B:=B) (N:=j) F Q S').card:ℝ) ≤ (5:ℝ)^k*(affineGridFamily (B*j) P S).card:=by
    exact_mod_cast positive_affine_count_reflected P S hDir
  have hSmall:(5:ℝ)^k*δ^(ρ/2) ≤ 1:=by
    have H:=hJ1 j ((le_max_right _ _).trans hj)
    change δ^(ρ/2) < ((5:ℝ)^k)⁻¹ at H
    exact (lt_of_lt_of_le (mul_lt_mul_of_pos_left H (by positivity)) (by rw [mul_inv_cancel₀ (by positivity)])).le
  have hFinal:(5:ℝ)^k*(δ^(η+ρ-(k:ℝ))*(M:ℝ)) ≤ δ^(η+ρ/2-(k:ℝ))*(M:ℝ):=by
    rw [show δ^(η+ρ-(k:ℝ))=δ^(ρ/2)*δ^(η+ρ/2-(k:ℝ)) by rw [←Real.rpow_add hδ];congr 1;ring]
    calc
      _=((5:ℝ)^k*δ^(ρ/2))*(δ^(η+ρ/2-(k:ℝ))*(M:ℝ)):=by ring
      _ ≤ _:=mul_le_of_le_one_left (by positivity) hSmall
  exact le_of_mul_le_mul_left (hFinal.trans (hLow.trans hUp)) (by positivity:0 < (5:ℝ)^k)


end
end R339.CSWZ
