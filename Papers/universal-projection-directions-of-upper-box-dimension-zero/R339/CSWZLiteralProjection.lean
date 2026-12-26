import R339.CSWZLiteralGeometry
import R339.ActualSelectedGeometry
namespace R339.CSWZ
open R339.Actual MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

def LiteralGridFrostman {d:ℕ}(δ t C:ℝ)(J:ℕ)(P:Finset (Param d)):Prop:=
  ∀i≤J,∀u:Lattice d,
    (projectionCoverCount δ (P.filter fun x=>x∈gridCell (dyScale i) u):ℝ)≤
      C*(dyScale i)^t*(projectionCoverCount δ P:ℝ)

lemma separated_gridIndex_inj {d:ℕ}{P:Finset (Param d)}{δ:ℝ}(hδ:0<δ)(hSep:Separated P δ):
    Set.InjOn (gridIndex δ) (P:Set (Param d)):=by
  intro x hx y hy he
  by_contra! hne
  have hxC: x∈gridCell δ (gridIndex δ x):=(gridCell_iff hδ _ _).mpr rfl
  have hyC: y∈gridCell δ (gridIndex δ x):=(gridCell_iff hδ _ _).mpr he.symm
  have H:dist x y<δ:=by
    apply (dist_pi_lt_iff hδ).mpr
    intro i
    rw [Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith [(hxC i).1,(hyC i).2],by linarith [(hyC i).1,(hxC i).2]⟩
  exact H.not_le (hSep x hx y hy hne)
lemma separated_projectionCoverCount {d:ℕ}{P:Finset (Param d)}{δ:ℝ}(hδ:0<δ)(hSep:Separated P δ):
    projectionCoverCount δ P=P.card:=Finset.card_image_of_injOn (separated_gridIndex_inj hδ hSep)
lemma separated_subset {d:ℕ}{P Q:Finset (Param d)}{δ:ℝ}(h:Separated P δ)(hQ:Q⊆P):Separated Q δ:=
  fun x hx y hy hn=>h x (hQ hx) y (hQ hy) hn

lemma gridCell_subset_ball {d:ℕ}{r:ℝ}(hr:0<r)(u:Lattice d):
    gridCell r u⊆ball (gridCenter r u) (2*r):=fun x hx=>
      (grid_dist_center hr hx).trans_lt (by linarith)

theorem discreteFrostman_literal {d B N:ℕ}{P:Finset (Param d)}{t C:ℝ}
    (hSep:Separated P (baseScale B N))(hDF:DiscreteFrostman P (baseScale B N) t C):
    LiteralGridFrostman (baseScale B N) t (C*(2:ℝ)^t) (B*N) P:=by
  intro i hi u
  let r:=dyScale i
  let δ:=baseScale B N
  have hδ:0<δ:=baseScale_pos B N
  have hr:0<r:=dyScale_pos i
  have hδr:δ≤r:=dyScale_le i (B*N) hi
  have hQ:P.filter (fun x=>x∈gridCell r u)⊆P.filter (fun x=>x∈ball (gridCenter r u) (2*r)):=by
    intro x hx
    obtain ⟨hxP,hxC⟩:=Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hxP,gridCell_subset_ball hr u hxC⟩
  have hCard:((P.filter fun x=>x∈gridCell r u).card:ℝ)≤((P.filter fun x=>x∈ball (gridCenter r u) (2*r)).card:ℝ):=by exact_mod_cast Finset.card_le_card hQ
  rw [separated_projectionCoverCount (baseScale_pos B N) hSep,
    separated_projectionCoverCount hδ (separated_subset hSep (Finset.filter_subset _ _))]
  refine hCard.trans ((hDF (gridCenter r u) (2*r) (by linarith)).trans_eq ?_)
  rw [Real.mul_rpow (by norm_num) hr.le]
  ring
lemma literalFrostman_mono {d J:ℕ}{δ t C C':ℝ}{P:Finset (Param d)}(h:C≤C')
    (hF:LiteralGridFrostman δ t C J P):LiteralGridFrostman δ t C' J P:=by
  intro i hi u
  exact (hF i hi u).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (dyScale_pos i).le _)) (Nat.cast_nonneg _))

/-- CSWZ Theorem 1.7's literal Euclidean-model-hyperplane and dyadic
counting form restricted to the positive chart cube and scales j=B*N.
No assertion of this proposition is made. Later a genuine theorem
would have to establish it from the Furstenberg estimate. -/
def LiteralProjectionInput (B k m:ℕ):Prop:=
  ∀s t η:ℝ,0<s→s≤1→0<t→t≤k→0<η→
  ∃ε:ℝ,∃J:ℕ,0<ε∧∀N≥J,∀F:Finset (Fin (k*m)→ℕ),
    F.Nonempty→cellUnion (2^B) N F⊆unitCube (k*m)→
    LiteralSpread B N F s ((baseScale B N)^(-ε))→
    ∀P:Finset (Param (k+m)),P.Nonempty→(∀p∈P,p∈unitCube (k+m))→
      LiteralGridFrostman (baseScale B N) t ((baseScale B N)^(-ε)) (B*N) P→
      ∃G⊆F,((1-(baseScale B N)^ε)*(F.card:ℝ))≤G.card∧
        ∀g∈G,∀θ∈baseCell (2^B) N g,∀Q⊆P,
          (baseScale B N)^ε*(projectionCoverCount (baseScale B N) P:ℝ)≤projectionCoverCount (baseScale B N) Q→
          (baseScale B N)^(η-t)≤(projectionCoverCount (baseScale B N) (Q.image (coordinateProjection θ)):ℝ)

lemma baseScale_positive_power_tendsto {B:ℕ}(hB:0<B){ε:ℝ}(he:0<ε):
    Tendsto (fun N:ℕ=>(baseScale B N)^ε) atTop (𝓝 0):=by
  have hq:=dyScale_pos B
  have hq1:=baseScale_lt_one hB
  have hbase:0<(dyScale B)^ε:=Real.rpow_pos_of_pos hq _
  have hbase1:(dyScale B)^ε<1:=by
    calc
      _<(1:ℝ)^ε:=Real.rpow_lt_rpow hq.le hq1 he
      _=1:=Real.one_rpow _
  have hEq:(fun N:ℕ=>(baseScale B N)^ε)=(fun N:ℕ=>((dyScale B)^ε)^N):=by
    funext N
    rw [baseScale_eq_pow,←Real.rpow_natCast,←Real.rpow_mul hq.le,mul_comm,Real.rpow_mul hq.le,Real.rpow_natCast]
  rw [hEq]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one hbase.le hbase1

/-- Exact relation from the literal Theorem 1.7 to the R339 receiver.
Actual Euclidean spread singular scales, ball→grid Frostman, cardinal
counts of separated finite sets and the constant/exponent loss are
all verified. The external theorem remains an explicit proposition. -/
theorem literalProjection_imp_discrete (B k m:ℕ)(hB:0<B)(hInput:LiteralProjectionInput B k m):CSWZDiscreteInput B k m:=by
  intro β t η hβ ht htk hη
  let s:=min β 1
  have hs:0<s:=lt_min hβ (by norm_num)
  obtain ⟨ε0,J0,he0,hInput⟩:=hInput s t η hs (min_le_right _ _) ht htk.le hη
  let ε:=ε0/2
  have he:0<ε:=by dsimp [ε];linarith
  have hc:0<(2:ℝ)^(-t):=Real.rpow_pos_of_pos (by norm_num) _
  have hT:=baseScale_positive_power_tendsto hB he
  have hTail:∀ᶠ N:ℕ in atTop,(baseScale B N)^ε<(2:ℝ)^(-t):=hT.eventually (gt_mem_nhds hc)
  obtain ⟨J1,hJ1⟩:=eventually_atTop.mp hTail
  refine ⟨ε,1,max (max J0 J1) 1,he,by norm_num,?_⟩
  intro N hN F hF hCube hSpread P hP hPunit hSep hDF
  have hN0:0<N:=by omega
  let δ:=baseScale B N
  have hδ:0<δ:=baseScale_pos B N
  have hδ1:δ<1:=baseScale_lt_one (Nat.mul_pos hB hN0)
  have hBudget:δ^ε<(2:ℝ)^(-t):=hJ1 N (by omega)
  have hExp:ε≤ε0:=by dsimp [ε];linarith
  have hComp:δ^(-ε)≤δ^(-ε0):=Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by linarith)
  have hLost:δ^(-ε)*(2:ℝ)^t≤δ^(-ε0):=by
    rw [Real.rpow_neg hδ.le,Real.rpow_neg hδ.le]
    have hPos:0<δ^ε:=Real.rpow_pos_of_pos hδ _
    have hPos':0<δ^ε0:=Real.rpow_pos_of_pos hδ _
    have hEq:δ^ε0=δ^ε*δ^ε:=by rw [←Real.rpow_add hδ];congr 1;dsimp [ε];ring
    rw [hEq,mul_comm ((δ^ε)⁻¹),←div_eq_mul_inv,←one_div,div_le_div_iff₀ hPos (mul_pos hPos hPos)]
    have H:(2:ℝ)^t*δ^ε≤1:=by
      calc
        _≤(2:ℝ)^t*(2:ℝ)^(-t):=mul_le_mul_of_nonneg_left hBudget.le (Real.rpow_nonneg (by norm_num) _)
        _=1:=by rw [←Real.rpow_add (by norm_num:0<(2:ℝ)),add_neg_cancel,Real.rpow_zero]
    nlinarith [mul_le_mul_of_nonneg_right H hPos.le]
  have hLiteralSpread:LiteralSpread B N F s (δ^(-ε0)):=by
    have H:=discreteSpread_literal hF (min_le_left β 1) (Real.rpow_nonneg hδ.le _) hSpread
    intro T hT ℓ hSing
    exact (H T hT ℓ hSing).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hComp (Real.rpow_nonneg (by norm_num) _)) (Nat.cast_nonneg _))
  obtain ⟨G,hGF,hGCard,hGood⟩:=hInput N (by omega) F hF hCube hLiteralSpread P hP hPunit
    (literalFrostman_mono hLost (discreteFrostman_literal hSep hDF))
  have hGPos:0<(G.card:ℝ):=(mul_pos (sub_pos.mpr (by
      calc
        δ^ε0 < (1:ℝ)^ε0:=Real.rpow_lt_rpow hδ.le hδ1 he0
        _=1:=Real.one_rpow _)) (by exact_mod_cast hF.card_pos)).trans_le hGCard
  have hG:G.Nonempty:=Finset.card_pos.mp (by exact_mod_cast hGPos)
  obtain ⟨g,hg⟩:=hG
  refine ⟨g,hGF hg,?_⟩
  intro θ hθ Q hQP hCard
  have hPCount:=separated_projectionCoverCount hδ hSep
  have hQCount:=separated_projectionCoverCount hδ (separated_subset hSep hQP)
  have hMul:δ^ε0*(P.card:ℝ)≤δ^ε*(P.card:ℝ):=mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le hExp) (Nat.cast_nonneg _)
  have H:=hGood g hg θ hθ Q hQP (by rw [hPCount,hQCount];exact hMul.trans hCard)
  simpa using H
end
end R339.CSWZ
