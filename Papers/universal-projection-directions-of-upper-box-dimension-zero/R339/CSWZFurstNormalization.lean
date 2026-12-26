import R339.CSWZSnapGeometry
import R339.CSWZDoubleCount
namespace R339.CSWZ
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

lemma literalSpread_subset_budget {B N k m:ℕ}{F S:Finset (Fin (k*m)→ℕ)}
    {s C C':ℝ}(hSF:S⊆F)(hC:C*(F.card:ℝ)≤C'*(S.card:ℝ))
    (h:LiteralSpread B N F s C):LiteralSpread B N S s C':=by
  intro T hT ℓ hSing
  refine (h T (hT.trans hSF) ℓ hSing).trans ?_
  calc
    _=C*(F.card:ℝ)*(2:ℝ)^(-s*(ℓ:ℝ)):=by ring
    _≤C'*(S.card:ℝ)*(2:ℝ)^(-s*(ℓ:ℝ)):=mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by norm_num) _)
    _=_:=by ring
lemma literalFrostman_subset_budget {d J:ℕ}{δ t C C':ℝ}{P Q:Finset (Param d)}
    (hδ:0<δ)(hGrid:GridPoints δ P)(hQP:Q⊆P)(hC:C*(P.card:ℝ)≤C'*(Q.card:ℝ))
    (h:LiteralGridFrostman δ t C J P):LiteralGridFrostman δ t C' J Q:=by
  intro i hi u
  have hSub:Q.filter (fun x=>x∈gridCell (dyScale i) u)⊆P.filter (fun x=>x∈gridCell (dyScale i) u):=
    Finset.filter_subset_filter _ hQP
  have hCard:projectionCoverCount δ (Q.filter fun x=>x∈gridCell (dyScale i) u)≤
      projectionCoverCount δ (P.filter fun x=>x∈gridCell (dyScale i) u):=Finset.card_le_card (Finset.image_subset_image hSub)
  have hF:=h i hi u
  rw [gridPoint_card hδ hGrid] at hF
  rw [gridPoint_card hδ (gridPoint_subset hGrid hQP)]
  calc
    _≤_:=by exact_mod_cast hCard
    _≤_:=hF
    _=C*(P.card:ℝ)*(dyScale i)^t:=by ring
    _≤C'*(Q.card:ℝ)*(dyScale i)^t:=mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (dyScale_pos i).le _)
    _=_:=by ring

/-- Finite normalized Furstenberg incidence estimate from CSWZ II,
Theorem 1.6, specialized to exactly M slopes per point. The result is
written as the sum of projected fiber grid counts; equivalently the
cardinality of the set of slope/intercept dyadic cells. It is NOT
assumed in any unconditional theorem. -/
def NormalizedFurstenbergInput (B k m:ℕ):Prop:=
    ∀s t η:ℝ,0<s→s≤1→0<t→t≤k→0<η→∃ε:ℝ,∃J:ℕ,0<ε∧
    ∀N≥J,∀F:Finset (Fin (k*m)→ℕ),F.Nonempty→cellUnion (2^B) N F⊆unitCube (k*m)→
    ∀P:Finset (Param (k+m)),P.Nonempty→(∀p∈P,p∈unitCube (k+m))→GridPoints (baseScale B N) P→
    LiteralGridFrostman (baseScale B N) t ((baseScale B N)^(-ε)) (B*N) P→
    ∀M:ℕ,0<M→∀S:Param (k+m)→Finset (Fin (k*m)→ℕ),
    (∀p∈P,S p⊆F∧(S p).card=M∧LiteralSpread B N (S p) s ((baseScale B N)^(-ε)))→
    (baseScale B N)^(η-t)*(M:ℝ)≤
      ∑g∈F,(projectionCoverCount (baseScale B N) ((P.filter fun p=>g∈S p).image (coordinateProjection (directionCenter B N g))):ℝ)

lemma power_budget {δ ε ε0 C:ℝ}(hδ:0<δ)(hδ1:δ≤1)(he:0<ε)(hE:3*ε≤ε0)
    (hC:0≤C)(hSmall:2*C*δ^ε≤1):C*δ^(-ε)≤δ^(-ε0)*(δ^ε/2):=by
  have ha:0<δ^ε:=Real.rpow_pos_of_pos hδ _
  have H:δ^(-(3*ε))≤δ^(-ε0):=Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have H':δ^(-(3*ε))*(δ^ε/2)=(δ^ε)⁻¹*(δ^ε)⁻¹/2:=by
    rw [show -(3*ε)=(-ε)+(-ε)+(-ε) by ring,Real.rpow_add hδ,Real.rpow_add hδ,Real.rpow_neg hδ.le]
    field_simp [ha.ne']
    ring
  calc
    _≤(δ^ε)⁻¹*(δ^ε)⁻¹/2:=by
      rw [Real.rpow_neg hδ.le]
      have hEq:(δ^ε)⁻¹*(δ^ε)⁻¹/2=1/(2*(δ^ε)^2):=by field_simp [ha.ne'];ring
      rw [hEq,←div_eq_mul_inv,div_le_div_iff₀ ha (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hSmall ha.le]
    _=δ^(-(3*ε))*(δ^ε/2):=H'.symm
    _≤_:=mul_le_mul_of_nonneg_right H (by positivity)
lemma projection_power_gap {δ ε η t K:ℝ}(hδ:0<δ)(hδ1:δ≤1)(he:0<ε)(hη:4*ε≤η)
    (hK:0≤K)(hSmall:2*K*δ^ε<1):
    K*δ^(η-t)<δ^(η/2-t)*(δ^ε/2):=by
  have H:δ^(η/2)≤δ^(ε+ε):=Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  rw [Real.rpow_add hδ] at H
  have ha:0<δ^ε:=Real.rpow_pos_of_pos hδ _
  have hBound:K*δ^(η/2)<δ^ε/2:= (mul_le_mul_of_nonneg_left H hK).trans_lt (by nlinarith [mul_lt_mul_of_pos_right hSmall ha])
  have hEq:δ^(η-t)=δ^(η/2-t)*δ^(η/2):=by rw [←Real.rpow_add hδ];congr 1;ring
  rw [hEq,←mul_assoc,mul_comm K _,mul_assoc]
  exact mul_lt_mul_of_pos_left hBound (Real.rpow_pos_of_pos hδ _)
end
end R339.CSWZ
