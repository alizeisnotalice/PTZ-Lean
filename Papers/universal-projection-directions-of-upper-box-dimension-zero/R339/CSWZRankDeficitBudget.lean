import R339.CSWZRankTreeExtraction
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000
local instance (priority:=2000) {d:ℕ}:DecidableEq (Lattice d):=Classical.decEq _
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

def blockLog (L:ℕ):ℝ:=Real.log ((2^L:ℕ):ℝ)
def rankDeficit (d L r R:ℕ):ℝ:=blockLog L*(r:ℝ)+Real.log (digitRankConstant d)-Real.log R
lemma blockLog_eq (L:ℕ):blockLog L=(L:ℝ)*Real.log 2:=by unfold blockLog;push_cast;rw [Real.log_pow]
lemma digitRankConst_pos (d:ℕ):0<digitRankConstant d:=by unfold digitRankConstant;positivity
lemma rankExtractLoss_pos (d L:ℕ):0<rankExtractLoss d L:=by unfold rankExtractLoss;positivity
lemma rankDeficit_nonneg {d L r R:ℕ}(hR:0<R)(hB:R≤digitRankConstant d*(2^L)^r):
    0≤rankDeficit d L r R:=by
  have H:=Real.log_le_log (by exact_mod_cast hR : 0<(R:ℝ)) (by exact_mod_cast hB : (R:ℝ)≤((digitRankConstant d*(2^L)^r:ℕ):ℝ))
  rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by exact_mod_cast (digitRankConst_pos d).ne') (by positivity),Real.log_pow] at H
  unfold rankDeficit blockLog
  linarith
lemma rankError_nonneg (d:ℕ):0≤rankError d:=by
  unfold rankError
  have h: (1:ℝ)≤((2*d+3)^d:ℕ):=by exact_mod_cast (Nat.succ_le_of_lt (show 0<(2*d+3)^d by positivity))
  linarith [Real.log_nonneg h,show 0≤(d:ℝ) by positivity]

/-- Genuine global rank-deficit bound on a large subset of
any actual small-doubling dyadic unit-cube set. Extraction loss
is charged once; Plünnecke is applied to the original P₀ rather
than to the extracted subset (where a k-fold extraction loss
would be unacceptable). -/
theorem rank_tree_deficit_budget {d:ℕ}(hd:Module.finrank ℝ E=d)(hd0:0<d)(L:ℕ)(hL:2≤L):
    ∃k q:ℕ,0<k∧∀(P0:Finset (Param d))(h0:P0.Nonempty)(n:ℕ)(hq:q≤n)
    (b:OrthonormalBasis (Fin d) ℝ E)
    (hPg:GridPoints (baseScale L n) P0)(hHalf:∀x∈P0,∀i,0≤x i∧x i<1)(σ:ℝ)
    (hDouble:((P0+P0).card:ℝ)≤Real.exp (σ*(L*n:ℕ)*Real.log 2)*P0.card),
    ∃Q⊆P0,∃r R:ℕ→ℕ,rankTreeData b L n Q r R∧
      P0.card≤(rankExtractLoss d L)^n*Q.card∧
      (∑i∈Finset.range n,rankDeficit d L (r i) (R i))≤
        (k:ℝ)*σ*(L*n:ℕ)*Real.log 2+
        (n:ℝ)*(Real.log (rankExtractLoss d L)+rankError d+Real.log (digitRankConstant d))+
        (q:ℝ)*(d:ℝ)*blockLog L:=by
  obtain ⟨k,q,hk,H⟩:=multiscale_rank_entropy hd hd0 L hL
  refine ⟨k,q,hk,?_⟩
  intro P0 h0 n hq b hPg hHalf σ hDouble
  obtain ⟨Q,hQ,r,R,hTree,hLoss⟩:=rank_tree_extract hd b n P0 h0 hPg hHalf
  refine ⟨Q,hQ,r,R,hTree,hLoss,?_⟩
  have hQn:=cubeUniform_nonempty hTree.1
  have hQg:GridPoints (baseScale L n) Q:=gridPoint_subset hPg hQ
  have hQH:∀x∈Q,∀i,0≤x i∧x i<1:=fun x hx=>hHalf x (hQ hx)
  let S0:=P0.image (framePoint b)
  let S:=Q.image (framePoint b)
  have hS:S.Nonempty:=hQn.image _
  have hS0:S0.Nonempty:=h0.image _
  have hSub:S⊆S0:=Finset.image_subset_image hQ
  have hT:q+(n-q)=n:=Nat.add_sub_of_le hq
  have hRank:∀i<q+(n-q),r i≤d:=by rw [hT];exact fun i hi=>(hTree.2 i hi).1
  have hMass:=rankTree_mass_input b hQg hTree
  have hMin:=rankTree_far_input b hTree
  have HH:=H S hS b (n-q) r hRank (fun i hi=>hMass i (by omega)) (fun i hi=>hMin i (by omega))
  change blockLog L*(∑j∈Finset.range (n-q),(r (q+j):ℝ))≤
    Real.log (k • S).card+((n-q:ℕ):ℝ)*rankError d at HH
  have hSD:((S0+S0).card:ℝ)≤Real.exp (σ*(L*n:ℕ)*Real.log 2)*S0.card:=by
    unfold S0
    rw [framePoint_sumset_card,Finset.card_image_of_injective _ (framePoint_injective b)]
    exact hDouble
  have hUp:=log_repeated_sumset_le S0 hS0 k σ L n hSD
  have hSC:Real.log (k • S).card≤Real.log (k • S0).card:=by
    have hK:(k • S).Nonempty:=by
      change (k • (uniformProb S hS).points).Nonempty
      rw [←repeatedProb_points (uniformProb S hS) k]
      exact (repeatedProb (uniformProb S hS) k).points_nonempty
    exact Real.log_le_log (by exact_mod_cast hK.card_pos) (by exact_mod_cast Finset.card_le_card (nsmul_finset_mono hSub k))
  have hS0c:Real.log S0.card=Real.log P0.card:=by unfold S0;rw [Finset.card_image_of_injective _ (framePoint_injective b)]
  rw [hS0c] at hUp
  have hLossLog:Real.log P0.card≤(n:ℝ)*Real.log (rankExtractLoss d L)+Real.log Q.card:=by
    have H:=Real.log_le_log (by exact_mod_cast h0.card_pos : 0<(P0.card:ℝ)) (by exact_mod_cast hLoss : (P0.card:ℝ)≤((rankExtractLoss d L)^n*Q.card:ℕ))
    rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (pow_ne_zero _ (by exact_mod_cast (rankExtractLoss_pos d L).ne')) (by exact_mod_cast hQn.card_pos.ne'),Real.log_pow] at H
    exact H
  have hBlock:0≤blockLog L:=by rw [blockLog_eq];exact mul_nonneg (by positivity) (Real.log_nonneg (by norm_num))
  have hEarly:∑j∈Finset.range q,(r j:ℝ)≤(q:ℝ)*d:=by
    calc
      _≤∑j∈Finset.range q,(d:ℝ):=Finset.sum_le_sum fun j hj=>by exact_mod_cast (hTree.2 j (lt_of_lt_of_le (Finset.mem_range.mp hj) hq)).1
      _=_:=by simp
  have hRankSum:∑j∈Finset.range n,(r j:ℝ)=(∑j∈Finset.range q,(r j:ℝ))+∑j∈Finset.range (n-q),(r (q+j):ℝ):=by
    conv_lhs=>rw [←hT]
    rw [Finset.sum_range_add]
  have hLow: blockLog L*(∑j∈Finset.range n,(r j:ℝ))≤
      Real.log Q.card+(k:ℝ)*σ*(L*n:ℕ)*Real.log 2+
      (n:ℝ)*(Real.log (rankExtractLoss d L)+rankError d)+(q:ℝ)*(d:ℝ)*blockLog L:=by
    rw [hRankSum,mul_add]
    have h1:=mul_le_mul_of_nonneg_left hEarly hBlock
    have h2:=mul_le_mul_of_nonneg_right (show ((n-q:ℕ):ℝ)≤n by exact_mod_cast Nat.sub_le n q) (rankError_nonneg d)
    linarith
  unfold rankDeficit
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_range,
    ←rankTree_log_card b hQg hQH hTree]
  linarith

end
end R339.CSWZ
