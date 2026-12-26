import R339.CSWZBranchReflection
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 2000000

lemma branch_width_budget {n:ℝ}(hn:0 ≤ n)(L:Finset (ℝ×ℝ))
    (hB:∀p∈L,0 ≤ p.1∧p.1≤p.2∧p.2≤n)
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)):
    (∑p∈L,(p.2-p.1))≤n:=by
  simpa only [id_eq,sub_zero] using
    branch_monotone_increment_budget (f:=id) continuous_id monotone_id hn L hB hD

lemma branch_increment_nearfull {f:ℝ→ℝ}{D:ℝ≥0}(hf:LipschitzWith D f)
    {n ξ:ℝ}(hn:0 ≤ n)(L:Finset (ℝ×ℝ))
    (hB:∀p∈L,0 ≤ p.1∧p.1≤p.2∧p.2≤n)
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2))
    (hLen:(1-ξ)*n ≤ ∑p∈L,(p.2-p.1)):
    f n-f 0-(D:ℝ)*ξ*n ≤ ∑p∈L,(f p.2-f p.1):=by
  have H:=branch_deficit_budget hf hn L hB hD
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,sub_zero] at H
  have H2:=mul_le_mul_of_nonneg_left hLen (show 0≤(D:ℝ) from D.2)
  nlinarith only [H,H2]

lemma branch_sum_local_gain (L S:Finset (ℝ×ℝ))(hS:S⊆L)(g b:ℝ×ℝ→ℝ)
    {e η:ℝ}
    (hA:∀p∈S,b p-e*(p.2-p.1)-η*(p.2-p.1)≤g p)
    (hB:∀p∈L\S,b p-e*(p.2-p.1)≤g p):
    (∑p∈L,b p)-e*(∑p∈L,(p.2-p.1))-η*(∑p∈S,(p.2-p.1))≤∑p∈L,g p:=by
  have H1:=Finset.sum_le_sum hA
  have H2:=Finset.sum_le_sum hB
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum] at H1
  rw [Finset.sum_sub_distrib,←Finset.mul_sum] at H2
  rw [←Finset.sum_sdiff hS (f:=g),←Finset.sum_sdiff hS (f:=b),
    ←Finset.sum_sdiff hS (f:=fun p=>p.2-p.1)]
  nlinarith only [H1,H2]

/-- High-size exponent aggregation: distinct local exponent bounds
on the near-linear and the critical blocks, with actual disjoint
interval coverage and length control. -/
theorem actual_high_gain_sum {n k ξ θ e η:ℝ}
    (hn:0 ≤ n)(hk:0≤k)(he:0≤e)(hη:0≤η)
    (L S:Finset (ℝ×ℝ))(hS:S⊆L)(g:ℝ×ℝ→ℝ)
    (hB:∀p∈L,0 ≤ p.1∧p.1≤p.2∧p.2≤n)
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2))
    (hLen:(1-ξ)*n ≤ ∑p∈L,(p.2-p.1))
    (hSLen:(∑p∈S,(p.2-p.1))≤θ*n)
    (hA:∀p∈S,(k-e-η)*(p.2-p.1)≤g p)
    (hLin:∀p∈L\S,(k-e)*(p.2-p.1)≤g p):
    (k-e-η*θ-k*ξ)*n≤∑p∈L,g p:=by
  have H:=branch_sum_local_gain (e := e) (η := η) L S hS g (fun p=>k*(p.2-p.1))
     (fun p hp=>by dsimp only;have H:=hA p hp;nlinarith only [H])
    (fun p hp=>by dsimp only;have H:=hLin p hp;nlinarith only [H])
  rw [←Finset.mul_sum] at H
  have hK:=mul_le_mul_of_nonneg_left hLen hk
  have hE:=mul_le_mul_of_nonneg_left (branch_width_budget hn L hB hD) he
  have hηS:=mul_le_mul_of_nonneg_left hSLen hη
  nlinarith only [H,hK,hE,hηS]

/-- Sparse-size exponent aggregation retains each actual branch
increment; a Lipschitz deficit bound pays for uncovered scales. -/
theorem actual_sparse_gain_sum {f:ℝ→ℝ}{D:ℝ≥0}(hf:LipschitzWith D f)
    {n ξ θ e η:ℝ}(hn:0 ≤ n)(he:0≤e)(hη:0≤η)
    (L S:Finset (ℝ×ℝ))(hS:S⊆L)(g:ℝ×ℝ→ℝ)
    (hB:∀p∈L,0 ≤ p.1∧p.1≤p.2∧p.2≤n)
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2))
    (hLen:(1-ξ)*n ≤ ∑p∈L,(p.2-p.1))
    (hSLen:(∑p∈S,(p.2-p.1))≤θ*n)
    (hA:∀p∈S,f p.2-f p.1-(e+η)*(p.2-p.1)≤g p)
    (hLin:∀p∈L\S,f p.2-f p.1-e*(p.2-p.1)≤g p):
    f n-f 0-(e+η*θ+(D:ℝ)*ξ)*n≤∑p∈L,g p:=by
  have H:=branch_sum_local_gain (e := e) (η := η) L S hS g (fun p=>f p.2-f p.1)
     (fun p hp=>by dsimp only;have H:=hA p hp;nlinarith only [H]) hLin
  have hI:=branch_increment_nearfull hf hn L hB hD hLen
  have hE:=mul_le_mul_of_nonneg_left (branch_width_budget hn L hB hD) he
  have hηS:=mul_le_mul_of_nonneg_left hSLen hη
  nlinarith only [H,hI,hE,hηS]

/-- The integer decomposition has a uniformly bounded number of
blocks; this follows from true disjointness and minimum length. -/
lemma branch_block_count {n τ:ℝ}(hn:0<n)(hτ:0<τ)(L:Finset (ℝ×ℝ))
    (hB:∀p∈L,0≤p.1∧p.1≤p.2∧p.2≤n)
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2))
    (hW:∀p∈L,τ*n≤p.2-p.1):
    (L.card:ℝ)≤1/τ:=by
  have H:=Finset.sum_le_sum hW
  rw [Finset.sum_const,nsmul_eq_mul] at H
  have H2:=H.trans (branch_width_budget hn.le L hB hD)
  apply (le_div_iff₀ hτ).mpr
  apply (mul_le_mul_right hn).mp
  convert H2 using 1 <;> ring

/-- Explicit positive slack when the critical-block length fraction
is strictly smaller than one. -/
lemma branch_gain_slack {D k η θ:ℝ}(hD:0≤D)(hk:0≤k)(hη:0<η)(hθ:θ<1):
    ∃e ξ ρ:ℝ,0<e∧0<ξ∧0<ρ∧
      e+η*θ+k*ξ≤η-ρ∧e+η*θ+D*ξ≤η-ρ:=by
  let G:=η*(1-θ)
  have hG:0<G:=mul_pos hη (sub_pos.mpr hθ)
  let e:=G/8
  let ξ:=G/(8*(D+k+1))
  let ρ:=G/2
  have hDen:0<8*(D+k+1):=by positivity
  have hξ:0<ξ:=div_pos hG hDen
  have hEq:8*(D+k+1)*ξ=G:=by unfold ξ;field_simp
  have HK:k*ξ≤G/8:=by nlinarith only [hEq,mul_nonneg hD hξ.le,hξ]
  have HD:D*ξ≤G/8:=by nlinarith only [hEq,mul_nonneg hk hξ.le,hξ]
  refine ⟨e,ξ,ρ,by unfold e;positivity,hξ,by unfold ρ;positivity,?_,?_⟩
  · unfold e ρ G at *;nlinarith only [HK,hG]
  · unfold e ρ G at *;nlinarith only [HD,hG]

end
end R339.CSWZ
