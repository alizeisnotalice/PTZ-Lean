import R339.CSWZBranchContactMesh
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

def branchDecomposition (f:ℝ→ℝ)(s eps:ℝ)(L:Finset (ℝ×ℝ)):Prop:=
  (∀p∈L,0 ≤ p.1∧p.1 < p.2∧p.2 ≤ 1)∧
  (L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)∧
  ∀p∈L,branchAlmostLinear f s eps p.1 p.2∨branchAlmostSuperlinear f s eps p.1 p.2

lemma gapClosedUnion_union (L G:Finset (ℝ×ℝ)):
    gapClosedUnion (L∪G)=gapClosedUnion L∪gapClosedUnion G:=by
  ext x
  simp only [gapClosedUnion,Set.mem_iUnion,Finset.mem_union,Set.mem_union]
  constructor
  · rintro ⟨p,hp,hxp⟩
    rcases hp with H|H
    · exact Or.inl ⟨p,H,hxp⟩
    · exact Or.inr ⟨p,H,hxp⟩
  · rintro (⟨p,hp,hxp⟩|⟨p,hp,hxp⟩)
    · exact ⟨p,Or.inl hp,hxp⟩
    · exact ⟨p,Or.inr hp,hxp⟩

lemma branchDecomposition_missing_bound {a ω:ℝ}{C U V:Set ℝ}(ha:0 ≤ a)(ha1:a ≤ 1)(hω:0 ≤ ω)
    (hL:volume ((Icc a 1\C)\U) ≤ ENNReal.ofReal ω)
    (hG:volume (C\V) ≤ ENNReal.ofReal ω):
    volume (Icc (0:ℝ) 1\(U∪V)) ≤ ENNReal.ofReal (a+2*ω):=by
  have hsub:Icc (0:ℝ) 1\(U∪V)⊆Icc 0 a∪(((Icc a 1\C)\U)∪(C\V)):=by
    intro x hx
    by_cases hxa:x ≤ a
    · exact Or.inl ⟨hx.1.1,hxa⟩
    · apply Or.inr
      by_cases hxC:x∈C
      · exact Or.inr ⟨hxC,fun H=>hx.2 (Or.inr H)⟩
      · exact Or.inl ⟨⟨⟨le_of_lt (lt_of_not_ge hxa),hx.1.2⟩,hxC⟩,fun H=>hx.2 (Or.inl H)⟩
  calc
    _ ≤ volume (Icc 0 a∪(((Icc a 1\C)\U)∪(C\V))):=measure_mono hsub
    _ ≤ volume (Icc 0 a)+volume (((Icc a 1\C)\U)∪(C\V)):=measure_union_le _ _
    _ ≤ volume (Icc 0 a)+(volume ((Icc a 1\C)\U)+volume (C\V)):=add_le_add_left (measure_union_le _ _) _
    _ ≤ ENNReal.ofReal a+(ENNReal.ofReal ω+ENNReal.ofReal ω):=by rw [Real.volume_Icc,sub_zero];exact add_le_add_left (add_le_add hL hG) _
    _=_:=by rw [←ENNReal.ofReal_add hω hω,←ENNReal.ofReal_add ha (by positivity),show a+(ω+ω)=a+2*ω by ring]

lemma finite_interval_length_from_missing (L:Finset (ℝ×ℝ))(hL:∀p∈L,p.1 ≤ p.2)
    {loss:ℝ}(hloss:0 ≤ loss)(hMiss:volume (Icc (0:ℝ) 1\gapClosedUnion L) ≤ ENNReal.ofReal loss):
    1-loss ≤ (∑p∈L,(p.2-p.1)):=by
  have hsum:volume (gapClosedUnion L) ≤ ENNReal.ofReal ((∑p∈L,(p.2-p.1))):=by
    unfold gapClosedUnion
    rw [ENNReal.ofReal_sum_of_nonneg (fun p hp=>sub_nonneg.mpr (hL p hp))]
    exact (measure_biUnion_finset_le L (fun p=>Icc p.1 p.2)).trans_eq (Finset.sum_congr rfl fun p hp=>Real.volume_Icc)
  have hCover:Icc (0:ℝ) 1⊆gapClosedUnion L∪(Icc (0:ℝ) 1\gapClosedUnion L):=by
    intro x hx
    by_cases H:x∈gapClosedUnion L
    · exact Or.inl H
    · exact Or.inr ⟨hx,H⟩
  have H:volume (Icc (0:ℝ) 1) ≤ ENNReal.ofReal ((∑p∈L,(p.2-p.1)))+ENNReal.ofReal loss:=
    (measure_mono hCover).trans ((measure_union_le _ _).trans (add_le_add hsum hMiss))
  rw [Real.volume_Icc,sub_zero,←ENNReal.ofReal_add (Finset.sum_nonneg fun p hp=>sub_nonneg.mpr (hL p hp)) hloss] at H
  have HH:1 ≤ ((∑p∈L,(p.2-p.1)))+loss:=(ENNReal.ofReal_le_ofReal_iff (add_nonneg (Finset.sum_nonneg fun p hp=>sub_nonneg.mpr (hL p hp)) hloss)).mp H
  linarith

/-- For an individual Lipschitz function, exact future-minimum gaps
and actual almost-linear meshes cover all but a controlled total
length. No decomposition theorem is assumed. -/
theorem actual_branch_decomposition {f:ℝ→ℝ}{D:ℝ≥0}(hf:LipschitzWith D f)(hf0:f 0=0)
    {s t e0 eps ω:ℝ}(hst:s < t)(he:0 < eps)(hω:0 < ω)
    (hLow:∀x∈Icc (0:ℝ) 1,t*x-e0 ≤ f x):
    ∃ L,branchDecomposition f s eps L ∧ 1-e0/(t-s)-2*ω ≤ (∑p∈L,(p.2-p.1)):=by
  let F:=fun x=>f x-s*x
  let C:=branchContact F
  have hF:Continuous F:=hf.continuous.sub (continuous_const.mul continuous_id)
  obtain ⟨a,ha,haMin,haE⟩:=branchContact_first hf.continuous hf0 hst hLow
  obtain ⟨L,hL,hLd,hLoss⟩:=branchGap_finite_cover hF ha (ENNReal.ofReal ω) (by positivity)
  obtain ⟨n,hGm⟩:=branchGoodMesh_cover hf he L hL (ENNReal.ofReal ω) (by positivity)
  let G:=branchGoodMesh f s eps L n
  let J:=L∪G
  have hGB:∀p∈G,0 ≤ p.1∧p.1 < p.2∧p.2 ≤ 1:=fun p hp=>branchGrid_bounds (Finset.mem_filter.mp hp).1
  have hJB:∀p∈J,0 ≤ p.1∧p.1 < p.2∧p.2 ≤ 1:=by
    intro p hp
    rcases Finset.mem_union.mp hp with hp|hp
    · exact ⟨(hL p hp).1.1.1,(hL p hp).2.2.1,(hL p hp).2.1.1.2⟩
    · exact hGB p hp
  have hCross:∀p∈L,∀q∈G,Disjoint (Ioo p.1 p.2) (Ioo q.1 q.2):=by
    intro p hp q hq
    have H:Disjoint (Icc q.1 q.2) (gapClosedUnion L):=(Finset.mem_filter.mp hq).2.2
    have hS:Ioo p.1 p.2⊆gapClosedUnion L:=by
      intro x hx
      exact Set.mem_iUnion₂.mpr ⟨p,hp,Ioo_subset_Icc_self hx⟩
    exact H.symm.mono hS Ioo_subset_Icc_self
  have hJd:(J:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2):=by
    intro p hp q hq hpq
    rcases Finset.mem_union.mp hp with hp|hp <;> rcases Finset.mem_union.mp hq with hq|hq
    · exact hLd hp hq hpq
    · exact hCross p hp q hq
    · exact (hCross q hq p hp).symm
    · exact branchGrid_pairwise n (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hpq
  refine ⟨J,⟨hJB,hJd,?_⟩,?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp|hp
    · exact Or.inr (branchGap_almostSuperlinear he.le (hL p hp))
    · exact Or.inl (Finset.mem_filter.mp hp).2.1
  · have hL':volume ((Icc a 1\C)\gapClosedUnion L) ≤ ENNReal.ofReal ω:=
      (measure_mono (diff_subset_diff_right (gapUnion_subset L))).trans hLoss.le
    have hMiss:=branchDecomposition_missing_bound (ω:=ω) ha.1.1 ha.1.2 hω.le hL' hGm.le
    rw [←gapClosedUnion_union] at hMiss
    have H:=finite_interval_length_from_missing J (fun p hp=>(hJB p hp).2.1.le) (by linarith only [ha.1.1,hω]) hMiss
    linarith only [H,haE]

end
end R339.CSWZ
