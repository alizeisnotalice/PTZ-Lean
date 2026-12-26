import R339.CSWZFurstNormalization
namespace R339.CSWZ
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 5000000

/-- Actual finite projection consequence of the normalized general
Furstenberg estimate (CSWZ II, §3.16), including arbitrary separated
finite source sets, all θ within one of the original cells, and every
large subset Q. The only unproved premise is the stronger general
point-dependent Furstenberg theorem itself. -/
theorem cswz_discrete_of_general_furstenberg {B k m:ℕ}(hB:0<B)
    (hExt:NormalizedFurstenbergInput B k m):CSWZDiscreteInput B k m:=by
  intro β t η hβ ht htk hη
  let s:=min β 1
  have hs:0<s:=lt_min hβ (by norm_num)
  obtain ⟨ε0,J0,he0,hFurst⟩:=hExt s t (η/2) hs (min_le_right _ _) ht htk.le (by linarith)
  let ε:=min (ε0/4) (η/8)
  have he:0<ε:=lt_min (by linarith) (by linarith)
  have hE:3*ε≤ε0:=by linarith [min_le_left (ε0/4) (η/8)]
  have hEta:4*ε≤η:=by linarith [min_le_right (ε0/4) (η/8)]
  let K:ℝ:=((4*m+5:ℕ)^k:ℕ)
  have hK:0<K:=by dsimp [K];positivity
  let C:ℝ:=max ((4:ℝ)^t) (max K 1)
  have Cpos:0<C:=lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) t) (le_max_left _ _)
  have hCt:(4:ℝ)^t≤C:=le_max_left _ _
  have hCK:K≤C:=(le_max_left _ _).trans (le_max_right _ _)
  have hC1:1≤C:=(le_max_right _ _).trans (le_max_right _ _)
  have hT:=baseScale_positive_power_tendsto hB he
  have hBound:∀ᶠ N:ℕ in atTop,(baseScale B N)^ε<(2*C)⁻¹:=hT.eventually (gt_mem_nhds (inv_pos.mpr (mul_pos (by norm_num) Cpos)))
  obtain ⟨J1,hJ1⟩:=eventually_atTop.mp hBound
  refine ⟨ε,1,max (max J0 J1) 1,he,by norm_num,?_⟩
  intro N hN F hF hCube hSpread P hP hPunit hSep hDF
  let δ:=baseScale B N
  let a:=δ^ε
  have hδ:0<δ:=baseScale_pos B N
  have hδ1:δ<1:=baseScale_lt_one (Nat.mul_pos hB (by omega))
  have ha:0<a:=Real.rpow_pos_of_pos hδ _
  have ha1:a≤1:=Real.rpow_le_one hδ.le hδ1.le he.le
  have hSmall:2*C*a<1:=by
    have H:=hJ1 N (by omega: J1≤N)
    change a<(2*C)⁻¹ at H
    rw [←one_div,lt_div_iff₀ (by positivity:0<2*C),mul_comm] at H
    exact H
  have hSmallC:2*(4:ℝ)^t*a≤1:= (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCt (by norm_num)) ha.le).trans hSmall.le
  have hSmall1:2*1*a≤1:= (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC1 (by norm_num)) ha.le).trans hSmall.le
  have hSmallK:2*K*a<1:= (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCK (by norm_num)) ha.le).trans_lt hSmall
  have hBudgetC:(4:ℝ)^t*δ^(-ε)≤δ^(-ε0)*(a/2):=power_budget hδ hδ1.le he hE (Real.rpow_nonneg (by norm_num) _) hSmallC
  have hBudget1:δ^(-ε)≤δ^(-ε0)*(a/2):=by simpa using power_budget hδ hδ1.le he hE (show 0≤(1:ℝ) by norm_num) hSmall1
  -- Contradiction: every slope cube has a direction and a large
  -- subset with projection count below the proposed threshold.
  by_contra! hBad
  have hChoose:∀g:Fin (k*m)→ℕ,∃θ:Param (k*m),∃Q:Finset (Param (k+m)),g∈F→
      θ∈baseCell (2^B) N g∧Q⊆P∧a*(P.card:ℝ)≤Q.card∧
      (projectionCoverCount δ (Q.image (coordinateProjection θ)):ℝ)<δ^(η-t):=by
    intro g
    by_cases hg:g∈F
    · obtain ⟨θ,hθ,Q,hQ,hCard,hProj⟩:=hBad g hg
      refine ⟨θ,Q,fun _=>⟨hθ,hQ,hCard,?_⟩⟩
      simpa using hProj
    · exact ⟨0,∅,fun hgF=>(hg hgF).elim⟩
  choose θ Q hQ using hChoose
  let Pgrid:=P.image (snap δ)
  let Qgrid:=fun g=> (Q g).image (snap δ)
  have hPg:GridPoints δ Pgrid:=snap_grid δ P
  have hPgN:Pgrid.Nonempty:=hP.image _
  have hPgU:∀p∈Pgrid,p∈unitCube (k+m):=by
    intro x hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    exact snap_unit hδ (hPunit p hp)
  have hPgCard:Pgrid.card=P.card:=Finset.card_image_of_injOn (snap_injOn hδ hSep)
  have hQSub:∀g∈F,Qgrid g⊆Pgrid:=fun g hg=>Finset.image_subset_image (hQ g hg).2.1
  have hQLarge:∀g∈F,a*(Pgrid.card:ℝ)≤(Qgrid g).card:=by
    intro g hg
    have hQcard: (Qgrid g).card=(Q g).card:=Finset.card_image_of_injOn (snap_injOn hδ (separated_subset hSep (hQ g hg).2.1))
    rw [hPgCard,hQcard]
    exact (hQ g hg).2.2.1
  obtain ⟨P1,hP1,hP1Card,hP1N,M,hM,hMCard,S,hS⟩:=uniform_shading Pgrid F Qgrid hPgN hF ha ha1 hQSub hQLarge
  have hP1Grid:GridPoints δ P1:=gridPoint_subset hPg hP1
  have hP1U:∀p∈P1,p∈unitCube (k+m):=fun p hp=>hPgU p (hP1 hp)
  have hPgFrost:LiteralGridFrostman δ t (δ^(-ε)*(4:ℝ)^t) (B*N) Pgrid:=snap_literal_frostman hSep hDF
  have hP1Frost:LiteralGridFrostman δ t (δ^(-ε0)) (B*N) P1:=by
    apply literalFrostman_subset_budget hδ hPg hP1 _ hPgFrost
    calc
      _=((4:ℝ)^t*δ^(-ε))*(Pgrid.card:ℝ):=by ring
      _≤δ^(-ε0)*(a/2)*(Pgrid.card:ℝ):=mul_le_mul_of_nonneg_right hBudgetC (Nat.cast_nonneg _)
      _≤_:=by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hP1Card (Real.rpow_nonneg hδ.le _)
  have hOrigSpread:LiteralSpread B N F s (δ^(-ε)):=
    discreteSpread_literal hF (min_le_left _ _) (Real.rpow_nonneg hδ.le _) hSpread
  have hSprop:∀p∈P1,S p⊆F∧(S p).card=M∧LiteralSpread B N (S p) s (δ^(-ε0)):=by
    intro p hp
    obtain ⟨hSF,hSC,hSinc⟩:=hS p hp
    refine ⟨hSF,hSC,literalSpread_subset_budget hSF ?_ hOrigSpread⟩
    rw [hSC]
    calc
      _≤δ^(-ε0)*(a/2)*(F.card:ℝ):=mul_le_mul_of_nonneg_right hBudget1 (Nat.cast_nonneg _)
      _≤_:=by rw [mul_assoc];exact mul_le_mul_of_nonneg_left hMCard (Real.rpow_nonneg hδ.le _)
  have hLower:=hFurst N (by omega) F hF hCube P1 hP1N hP1U hP1Grid hP1Frost M hM S hSprop
  have hOneUpper:∀g∈F,(projectionCoverCount δ ((P1.filter fun p=>g∈S p).image (coordinateProjection (directionCenter B N g))):ℝ)≤K*δ^(η-t):=by
    intro g hg
    have hSub:P1.filter (fun p=>g∈S p)⊆Qgrid g:=fun p hp=>(hS p (Finset.mem_filter.mp hp).1).2.2 g (Finset.mem_filter.mp hp).2
    have hθU:θ g∈unitCube (k*m):=hCube (mem_iUnion.mpr ⟨g,mem_iUnion.mpr ⟨hg,(hQ g hg).1⟩⟩)
    have hCount:=snap_projection_bound (hQ g hg).1 hθU (Q g) (fun p hp=>hPunit p ((hQ g hg).2.1 hp))
    calc
      _≤(projectionCoverCount δ ((Qgrid g).image (coordinateProjection (directionCenter B N g))):ℝ):=by
        exact_mod_cast Finset.card_le_card (Finset.image_subset_image (Finset.image_subset_image hSub))
      _≤(projectionCoverCount δ ((Q g).image (coordinateProjection (θ g))):ℝ)*K:=by dsimp [K,Qgrid,δ];exact_mod_cast hCount
      _≤_:=by rw [mul_comm];exact mul_le_mul_of_nonneg_left (hQ g hg).2.2.2.le hK.le
  have hUpper:(∑g∈F,(projectionCoverCount δ ((P1.filter fun p=>g∈S p).image (coordinateProjection (directionCenter B N g))):ℝ))≤(F.card:ℝ)*(K*δ^(η-t)):=by
    simpa [nsmul_eq_mul] using Finset.sum_le_sum hOneUpper
  have hMin:δ^(η/2-t)*(a/2)*(F.card:ℝ)≤δ^(η/2-t)*(M:ℝ):=by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hMCard (Real.rpow_nonneg hδ.le _)
  have hGap:K*δ^(η-t)<δ^(η/2-t)*(a/2):=projection_power_gap hδ hδ1.le he hEta hK.le hSmallK
  have hFPos:0<(F.card:ℝ):=by exact_mod_cast hF.card_pos
  have hContr: (F.card:ℝ)*(K*δ^(η-t))<δ^(η/2-t)*(a/2)*(F.card:ℝ):=by
    rw [mul_comm (F.card:ℝ)]
    exact mul_lt_mul_of_pos_right hGap hFPos
  exact hContr.not_le (hMin.trans (hLower.trans hUpper))
end
end R339.CSWZ
