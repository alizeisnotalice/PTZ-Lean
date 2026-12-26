import R339.CSWZBranchIntegerComplete
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

lemma open_disjoint_right_closed {a b c d:ℝ}(h:Disjoint (Ioo a b) (Ioo c d)):
    Disjoint (Ioc a b) (Ioc c d):=by
  apply Set.disjoint_left.mpr
  intro x hx hx'
  let y:ℝ:=(max a c+x)/2
  have H:max a c < x:=max_lt hx.1 hx'.1
  have hy1:a<y:=by unfold y;linarith only [H, le_max_left a c]
  have hy2:c<y:=by unfold y;linarith only [H, le_max_right a c]
  have hy3:y<x:=by unfold y;linarith only [H]
  exact Set.disjoint_left.mp h ⟨hy1,hy3.trans_le hx.2⟩ ⟨hy2,hy3.trans_le hx'.2⟩

def branchDeficit (D:ℝ)(f:ℝ→ℝ)(x:ℝ):ℝ:=D*x-f x

lemma branchDeficit_mono {f:ℝ→ℝ}{D:ℝ≥0}(hf:LipschitzWith D f):Monotone (branchDeficit D f):=by
  intro x y hxy
  have H:=hf.dist_le_mul y x
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hxy)] at H
  unfold branchDeficit
  nlinarith only [(abs_le.mp H).2]

def branchDeficitStieltjes {f:ℝ→ℝ}{D:ℝ≥0}(hf:LipschitzWith D f):StieltjesFunction where
  toFun:=branchDeficit D f
  mono':=branchDeficit_mono hf
  right_continuous':=fun x=>((continuous_const.mul continuous_id).sub hf.continuous).continuousAt.continuousWithinAt

/-- Finite interval deficit budget; proof via actual Stieltjes measure
of the monotone Lipschitz deficit, rather than an assumed scalar
partition identity. -/
theorem branch_deficit_budget {f:ℝ→ℝ}{D:ℝ≥0}(hf:LipschitzWith D f){A B:ℝ}(hAB:A ≤ B)
    (L:Finset (ℝ×ℝ))(hB:∀p∈L,A ≤ p.1∧p.1 ≤ p.2∧p.2 ≤ B)
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)):
    (∑p∈L,((D:ℝ)*(p.2-p.1)-(f p.2-f p.1))) ≤ (D:ℝ)*(B-A)-(f B-f A):=by
  let F:=branchDeficitStieltjes hf
  have hDisj:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioc p.1 p.2):=
    fun p hp q hq hpq=>open_disjoint_right_closed (hD hp hq hpq)
  have hSub:(⋃p∈L,Ioc p.1 p.2)⊆Ioc A B:=by
    intro x hx
    obtain ⟨p,hp,hx⟩:=Set.mem_iUnion₂.mp hx
    exact ⟨(hB p hp).1.trans_lt hx.1,hx.2.trans (hB p hp).2.2⟩
  have H:=measure_mono (μ:=F.measure) hSub
  rw [measure_biUnion_finset hDisj (fun _ _=>measurableSet_Ioc)] at H
  simp_rw [F.measure_Ioc] at H
  rw [←ENNReal.ofReal_sum_of_nonneg (fun p hp=>sub_nonneg.mpr (F.mono (hB p hp).2.1))] at H
  have HH: (∑p∈L,(F p.2-F p.1)) ≤ F B-F A:=(ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (F.mono hAB))).mp H
  have hE:∀p:ℝ×ℝ,F p.2-F p.1=(D:ℝ)*(p.2-p.1)-(f p.2-f p.1):=by
    intro p
    change (D:ℝ)*p.2-f p.2-((D:ℝ)*p.1-f p.1)=_
    ring
  have hABeq:F B-F A=(D:ℝ)*(B-A)-(f B-f A):=hE (A,B)
  rw [hABeq] at HH
  simpa only [hE] using HH

theorem branch_low_slope_budget {f:ℝ→ℝ}{D:ℝ≥0}(hf:LipschitzWith D f){A B s:ℝ}(hAB:A ≤ B)
    (L S:Finset (ℝ×ℝ))(hS:S⊆L)
    (hB:∀p∈L,A ≤ p.1∧p.1<p.2∧p.2 ≤ B)
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2))
    (hLow:∀p∈S,branchSlope f p.1 p.2 ≤ s):
    ((D:ℝ)-s)*(∑p∈S,(p.2-p.1)) ≤ (D:ℝ)*(B-A)-(f B-f A):=by
  have hAll:=branch_deficit_budget hf hAB L (fun p hp=>⟨(hB p hp).1,(hB p hp).2.1.le,(hB p hp).2.2⟩) hD
  have hNonneg:∀p∈L,0 ≤ (D:ℝ)*(p.2-p.1)-(f p.2-f p.1):=by
    intro p hp
    have H:branchDeficit D f p.1 ≤ branchDeficit D f p.2:=branchDeficit_mono hf (hB p hp).2.1.le
    unfold branchDeficit at H
    nlinarith only [H]
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑p∈S,((D:ℝ)*(p.2-p.1)-(f p.2-f p.1)):=Finset.sum_le_sum fun p hp=>by
      have H:=hLow p hp
      unfold branchSlope at H
      have H':=(div_le_iff₀ (sub_pos.mpr (hB p (hS hp)).2.1)).mp H
      nlinarith only [H']
    _ ≤ ∑p∈L,((D:ℝ)*(p.2-p.1)-(f p.2-f p.1)):=Finset.sum_le_sum_of_subset_of_nonneg hS (fun p hp _=>hNonneg p hp)
    _ ≤ _:=hAll

/-- The total superlinear-block length is smaller when the terminal
branching exponent is larger than the critical exponent. Actual
intervals and actual Lipschitz slope constraints are retained. -/
theorem high_branch_superlinear_length {f:ℝ→ℝ}{D:ℝ≥0}(hf:LipschitzWith D f)
    {n s eps t e0:ℝ}(hn:0 ≤ n)(hD:s+eps < (D:ℝ))(hf0:f 0=0)(hfN:(t-e0)*n ≤ f n)
    (L:Finset (ℝ×ℝ))(hB:∀p∈L,0 ≤ p.1∧p.1<p.2∧p.2 ≤ n)
    (hDisj:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)):
    let S:=L.filter fun p=>branchAlmostSuperlinear f s eps p.1 p.2
    (∑p∈S,(p.2-p.1)) ≤ ((D:ℝ)-t+e0)*n/((D:ℝ)-s-eps):=by
  classical
  let S:=L.filter fun p=>branchAlmostSuperlinear f s eps p.1 p.2
  have H:=branch_low_slope_budget hf hn L S (Finset.filter_subset _ _) hB hDisj
    (s:=s+eps) (fun p hp=>by
      have H:=(abs_le.mp (Finset.mem_filter.mp hp).2.1).2
      linarith only [H])
  rw [hf0,sub_zero,sub_zero] at H
  dsimp only
  apply (le_div_iff₀ (by linarith only [hD])).mpr
  nlinarith only [H,hfN]

end
end R339.CSWZ
