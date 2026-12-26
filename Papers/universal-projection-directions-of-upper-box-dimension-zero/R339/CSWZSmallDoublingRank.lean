import R339.CSWZRankTreeCollapse
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 6000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

def rankBlockCost (d L:ℕ):ℝ:=Real.log (rankExtractLoss d L)+rankError d+Real.log (digitRankConstant d)

lemma blockLog_pos {L:ℕ}(hL:0<L):0<blockLog L:=by
  rw [blockLog_eq]
  exact mul_pos (by exact_mod_cast hL) (Real.log_pos (by norm_num))

lemma rankBlockCost_small (d L0:ℕ)(ε:ℝ)(hε:0<ε):
    ∃L:ℕ,L0≤L∧2≤L∧rankBlockCost d L≤ε*blockLog L:=by
  let C:ℝ:=Real.log ((2*(d+1)^2:ℕ):ℝ)+rankError d+Real.log (digitRankConstant d)
  have hC:0≤C:=by
    unfold C
    have H1:0≤Real.log ((2*(d+1)^2:ℕ):ℝ):=Real.log_nonneg (by exact_mod_cast (Nat.succ_le_of_lt (show 0<2*(d+1)^2 by positivity)))
    have H2:0≤Real.log (digitRankConstant d):=Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (digitRankConst_pos d))
    linarith [rankError_nonneg d]
  have hE:0<ε*Real.log 2:=mul_pos hε (Real.log_pos (by norm_num))
  obtain ⟨m,hm⟩:=exists_nat_gt (max ((max L0 2:ℕ):ℝ) ((C+2)/(ε*Real.log 2)))
  have hmB : ((max L0 2 : ℕ) : ℝ) < (m : ℝ) := (le_max_left _ _).trans_lt hm
  have hmB' : max L0 2 ≤ m := by exact_mod_cast hmB.le
  have hm1 : 1 ≤ m := (show 1 ≤ max L0 2 from by omega).trans hmB'
  let L:=m*m
  have hLm : m ≤ L := by unfold L;have H:=Nat.mul_le_mul_left m hm1;simpa using H
  have hL:2≤L:=by
    have H : ((max L0 2 : ℕ) : ℝ) < (m : ℝ) := (le_max_left _ _).trans_lt hm
    have H' : max L0 2 ≤ m := by exact_mod_cast H.le
    exact (le_max_right _ _).trans (H'.trans hLm)
  have hL0:L0≤L:=by
    have H : ((max L0 2 : ℕ) : ℝ) < (m : ℝ) := (le_max_left _ _).trans_lt hm
    have H' : max L0 2 ≤ m := by exact_mod_cast H.le
    exact (le_max_left _ _).trans (H'.trans hLm)
  have hLoss:rankExtractLoss d L≤(2*(d+1)^2)*L:=by
    unfold rankExtractLoss
    have H:1≤L:=by omega
    nlinarith
  -- Keep the constant in exactly its natural-cast form.
  have hLogLoss':Real.log (rankExtractLoss d L)≤Real.log ((2*(d+1)^2:ℕ):ℝ)+Real.log L:=by
    have HH:=Real.log_le_log (by exact_mod_cast rankExtractLoss_pos d L : 0<(rankExtractLoss d L:ℝ))
      (by exact_mod_cast hLoss : (rankExtractLoss d L:ℝ)≤((2*(d+1)^2)*L:ℕ))
    push_cast at HH ⊢
    rw [Real.log_mul (by positivity) (by exact_mod_cast (show L≠0 by omega))] at HH
    exact HH
  have hmP:0<(m:ℝ):=by exact_mod_cast (show 0 < m from by omega)
  have hLogm:Real.log (L:ℝ)≤2*(m:ℝ):=by
    unfold L
    push_cast
    rw [Real.log_mul hmP.ne' hmP.ne']
    linarith [Real.log_le_sub_one_of_pos hmP]
  have hM: C+2≤ε*Real.log 2*(m:ℝ):=by
    have H : (C+2)/(ε*Real.log 2) < (m : ℝ) := (le_max_right _ _).trans_lt hm
    exact le_of_lt (by linarith [(div_lt_iff₀ hE).mp H])
  have hmR:1≤(m:ℝ):=by exact_mod_cast hm1
  have hMain:C+2*(m:ℝ)≤ε*blockLog L:=by
    rw [blockLog_eq]
    unfold L
    push_cast
    have H:=mul_le_mul_of_nonneg_right hM hmP.le
    have H':C≤C*(m:ℝ):=by nlinarith
    nlinarith
  refine ⟨L,hL0,hL,?_⟩
  unfold rankBlockCost
  unfold C at hMain
  linarith

lemma rankDeficit_count {d L n:ℕ}(r R:ℕ→ℕ)(η:ℝ)(hη:0<η)(hL:0<L)
    (hNonneg:∀i<n,0≤rankDeficit d L (r i) (R i))
    (B:ℝ)(hB:(∑i∈Finset.range n,rankDeficit d L (r i) (R i))≤B):
    (( (Finset.range n).filter (fun i=>η*blockLog L<rankDeficit d L (r i) (R i))).card:ℝ)*η*blockLog L≤B:=by
  let A:=(Finset.range n).filter (fun i=>η*blockLog L<rankDeficit d L (r i) (R i))
  have H:(A.card:ℝ)*η*blockLog L≤∑i∈A,rankDeficit d L (r i) (R i):=by
    calc
      _=∑i∈A,η*blockLog L:=by simp;ring
      _≤_:=Finset.sum_le_sum fun i hi=>(Finset.mem_filter.mp hi).2.le
  exact H.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i hi _=>hNonneg i (Finset.mem_range.mp hi))).trans hB)

/-- The full small-doubling rank-uniform tree result needed in
the literal Shmerkin/CSWZ inverse. Tube width is explicit
dimension-only (2d+1) times one child scale. All levels have
branching log R ≥ (rank−η) log(2^L), including collapsed scales.
No inverse theorem or output regularity is assumed. -/
theorem actual_small_doubling_rank {d:ℕ}(hd:Module.finrank ℝ E=d)(hd0:0<d)(η:ℝ)(hη:0<η)(L0:ℕ):
    ∃L:ℕ,L0≤L∧2≤L∧∃σ:ℝ,0<σ∧∃n0:ℕ,∀n≥n0,
    ∀(P0:Finset (Param d))(h0:P0.Nonempty)(b:OrthonormalBasis (Fin d) ℝ E)
    (hPg:GridPoints (baseScale L n) P0)(hHalf:∀x∈P0,∀i,0≤x i∧x i<1),
    ((P0+P0).card:ℝ)≤Real.exp (σ*(L*n:ℕ)*Real.log 2)*P0.card→
    ∃Q⊆P0,∃r R:ℕ→ℕ,rankTreeData b L n Q r R∧
      Real.log P0.card-Real.log Q.card≤η*(n:ℝ)*blockLog L∧
      ∀i<n,((r i:ℝ)-η)*blockLog L≤Real.log (R i):=by
  have hdR:0<(d:ℝ):=by exact_mod_cast hd0
  let β:=min (η/2) (η^2/(4*d))
  have hβ:0<β:=lt_min (by positivity) (by positivity)
  obtain ⟨L,hL0,hL,hCost⟩:=rankBlockCost_small d L0 (β/3) (by positivity)
  have hLog:0<blockLog L:=blockLog_pos (by omega)
  obtain ⟨k,q,hk,H⟩:=rank_tree_deficit_budget hd hd0 L hL
  let σ:=β/(3*k)
  have hkR:0<(k:ℝ):=by exact_mod_cast hk
  have hσ:0<σ:=by unfold σ;positivity
  obtain ⟨n0,hn0⟩:=exists_nat_gt (max (q:ℝ) (3*(q:ℝ)*d/β))
  refine ⟨L,hL0,hL,σ,hσ,n0,?_⟩
  intro n hn P0 h0 b hPg hHalf hDouble
  have hnR:(n0:ℝ)≤n:=by exact_mod_cast hn
  have hq:q≤n:=by exact_mod_cast (show (q:ℝ)≤n from (le_max_left _ _).trans (hn0.le.trans hnR))
  have hn':3*(q:ℝ)*d/β≤n:=(le_max_right _ _).trans (hn0.le.trans hnR)
  have hqB:(q:ℝ)*d≤(β/3)*(n:ℝ):=by linarith [(div_le_iff₀ hβ).mp hn']
  obtain ⟨P,hP,r,R,hTree,hLoss,hD⟩:=H P0 h0 n hq b hPg hHalf σ hDouble
  have hD':(∑i∈Finset.range n,rankDeficit d L (r i) (R i))≤β*(n:ℝ)*blockLog L:=by
    refine hD.trans ?_
    have hkσ:(k:ℝ)*σ=β/3:=by unfold σ;field_simp <;> ring
    rw [hkσ,Nat.cast_mul]
    have hE:(β/3)*((L:ℝ)*(n:ℝ))*Real.log 2=(β/3)*(n:ℝ)*blockLog L:=by rw [blockLog_eq];ring
    rw [hE]
    have H1:=mul_le_mul_of_nonneg_left hCost (Nat.cast_nonneg n)
    have H2:=mul_le_mul_of_nonneg_right hqB hLog.le
    unfold rankBlockCost at H1
    linarith
  let A:=(Finset.range n).filter (fun i=>η*blockLog L<rankDeficit d L (r i) (R i))
  have hN:∀i<n,0≤rankDeficit d L (r i) (R i):=fun i hi=>rankDeficit_nonneg (hTree.2 i hi).2.1 (hTree.2 i hi).2.2.2.1
  have hCount:(A.card:ℝ)*η*blockLog L≤β*(n:ℝ)*blockLog L:=rankDeficit_count r R η hη (by omega) hN _ hD'
  have hCount':(A.card:ℝ)*η≤β*(n:ℝ):=le_of_mul_le_mul_right hCount hLog
  have hCount'':(A.card:ℝ)*d≤η*(n:ℝ)/4:=by
    have hβU:β≤η^2/(4*d):=min_le_right _ _
    have HH:=mul_le_mul_of_nonneg_right hβU (Nat.cast_nonneg n)
    have HH':β*(4*d)*(n:ℝ)≤η^2*(n:ℝ):=by
      have H0:β*(4*d)≤η^2:=(le_div_iff₀ (by positivity)).mp hβU
      exact mul_le_mul_of_nonneg_right H0 (Nat.cast_nonneg n)
    have H0:(A.card:ℝ)*η*(4*d)≤β*(n:ℝ)*(4*d):=mul_le_mul_of_nonneg_right hCount' (by positivity)
    apply le_of_mul_le_mul_right _ hη
    nlinarith
  have hPgP:=gridPoint_subset hPg hP
  obtain ⟨Q,hQ,hQtree,hQLoss⟩:=rankTree_collapse b A hPgP hTree
  have hAfilter:A.filter (fun i=>i<n)=A:=Finset.filter_true_of_mem fun i hi=>Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  rw [hAfilter] at hQLoss
  refine ⟨Q,hQ.trans hP,collapsedRank A r,collapsedBranch A R,hQtree,?_,?_⟩
  · have hLogLoss:Real.log (rankExtractLoss d L)≤(η/2)*blockLog L:=by
      have hC1:0≤Real.log (digitRankConstant d):=Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (digitRankConst_pos d))
      have hC2:=rankError_nonneg d
      have hβ1:β≤η/2:=min_le_left _ _
      have HH:=mul_le_mul_of_nonneg_right hβ1 hLog.le
      have H0:=mul_le_mul_of_nonneg_right (show β/3≤β by linarith) hLog.le
      unfold rankBlockCost at hCost
      linarith
    have hPn:=cubeUniform_nonempty hTree.1
    have hQn:=cubeUniform_nonempty hQtree.1
    have H1:=Real.log_le_log (by exact_mod_cast h0.card_pos : 0<(P0.card:ℝ)) (by exact_mod_cast hLoss : (P0.card:ℝ)≤((rankExtractLoss d L)^n*P.card:ℕ))
    rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (pow_ne_zero _ (by exact_mod_cast (rankExtractLoss_pos d L).ne')) (by exact_mod_cast hPn.card_pos.ne'),Real.log_pow] at H1
    have H2:=Real.log_le_log (by exact_mod_cast hPn.card_pos : 0<(P.card:ℝ)) (by exact_mod_cast hQLoss : (P.card:ℝ)≤(((2^L)^d)^A.card*Q.card:ℕ))
    rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by exact_mod_cast hQn.card_pos.ne'),Real.log_pow,Nat.cast_pow,Real.log_pow] at H2
    change Real.log P.card≤(A.card:ℝ)*((d:ℝ)*blockLog L)+Real.log Q.card at H2
    have H3:=mul_le_mul_of_nonneg_left hLogLoss (Nat.cast_nonneg n)
    have H4:=mul_le_mul_of_nonneg_right hCount'' hLog.le
    have hNN:0≤η*(n:ℝ)*blockLog L:=mul_nonneg (mul_nonneg hη.le (Nat.cast_nonneg n)) hLog.le
    nlinarith
  · intro i hi
    by_cases hAi:i∈A
    · simp only [collapsedRank,collapsedBranch,if_pos hAi,Nat.cast_zero,Nat.cast_one,Real.log_one]
      nlinarith
    · simp only [collapsedRank,collapsedBranch,if_neg hAi]
      have H:rankDeficit d L (r i) (R i)≤η*blockLog L:=by
        apply le_of_not_gt
        intro H
        exact hAi (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi,H⟩)
      have HC:0≤Real.log (digitRankConstant d):=Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt (digitRankConst_pos d))
      unfold rankDeficit at H
      linarith

end
end R339.CSWZ
