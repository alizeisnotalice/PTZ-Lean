import R339.CSWZBranchGainBudget
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset
open scoped Topology Classical BigOperators ENNReal NNReal
noncomputable section
set_option maxHeartbeats 4000000

def branchReflect (D n:ℝ)(f:ℝ→ℝ):ℝ→ℝ:=fun y=>D*y-f n+f (n-y)

lemma branchReflect_diff {f:ℝ→ℝ}{D:ℝ≥0}(hf:LipschitzWith D f)(hfMon:Monotone f)
    (n:ℝ){x y:ℝ}(hxy:x ≤ y):
    0 ≤ branchReflect D n f y-branchReflect D n f x∧branchReflect D n f y-branchReflect D n f x ≤ (D:ℝ)*(y-x):=by
  have H1:f (n-y) ≤ f (n-x):=hfMon (by linarith)
  have H2:=hf.dist_le_mul (n-x) (n-y)
  rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr H1),abs_of_nonneg (by linarith only [hxy])] at H2
  unfold branchReflect
  exact ⟨by nlinarith only [H2],by linarith only [H1]⟩

lemma branchReflect_actual {f:ℝ→ℝ}{D:ℝ≥0}(hf:LipschitzWith D f)(hfMon:Monotone f)(n:ℝ):
    Monotone (branchReflect D n f)∧LipschitzWith D (branchReflect D n f)∧
    branchReflect D n f 0=0:=by
  have hMon:Monotone (branchReflect D n f):=fun x y hxy=>sub_nonneg.mp (branchReflect_diff hf hfMon n hxy).1
  refine ⟨hMon,?_,by simp [branchReflect]⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases hxy:x ≤ y
  · rw [Real.dist_eq,Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (hMon hxy)),abs_of_nonpos (sub_nonpos.mpr hxy),neg_sub,neg_sub]
    exact (branchReflect_diff hf hfMon n hxy).2
  · have hyx:y ≤ x:=le_of_lt (lt_of_not_ge hxy)
    rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (hMon hyx)),abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact (branchReflect_diff hf hfMon n hyx).2

lemma branchReflect_slope {f:ℝ→ℝ}{D n a b:ℝ}(hab:a < b):
    branchSlope f (n-b) (n-a)=D-branchSlope (branchReflect D n f) a b:=by
  unfold branchSlope branchReflect
  have hW:b-a≠0:=sub_ne_zero.mpr hab.ne'
  rw [show n-a-(n-b)=b-a by ring]
  field_simp [hW]
  <;>ring

/-- Actual reflected superlinear block controls the TERMINAL
increment in the original branching function. This is the
Katz–Tao (tail) bound used in the sparse case. -/
lemma branchReflect_superlinear_tail {f:ℝ→ℝ}{D n k eps a b:ℝ}(hab:a < b)
    (h:branchAlmostSuperlinear (branchReflect D n f) (D-k) eps a b):
    |branchSlope f (n-b) (n-a)-k| ≤ eps∧
      ∀x∈Icc (n-b) (n-a),f (n-a)-f x ≤ k*(n-a-x)+eps*(b-a):=by
  refine ⟨?_,?_⟩
  · rw [branchReflect_slope hab,show D-branchSlope (branchReflect D n f) a b-k=-(branchSlope (branchReflect D n f) a b-(D-k)) by ring,abs_neg]
    exact h.1
  · intro x hx
    have HY:n-x∈Icc a b:=⟨by linarith only [hx.2],by linarith only [hx.1]⟩
    have H:=h.2 (n-x) HY
    unfold branchReflect at H
    rw [show n-(n-x)=x by ring] at H
    nlinarith only [H]

lemma branchReflect_linear_tail {f:ℝ→ℝ}{D n s eps a b:ℝ}(hab:a < b)
    (h:branchAlmostLinear (branchReflect D n f) s eps a b):
    branchSlope f (n-b) (n-a) ≤ D-s+eps∧
      ∀x∈Icc (n-b) (n-a),|f x-f (n-b)-branchSlope f (n-b) (n-a)*(x-(n-b))| ≤ 2*eps*(b-a):=by
  let g:=branchReflect D n f
  let v:=branchSlope g a b
  have hv:branchSlope f (n-b) (n-a)=D-v:=branchReflect_slope hab
  refine ⟨by rw [hv];linarith only [h.1],?_⟩
  intro x hx
  have HY:n-x∈Icc a b:=⟨by linarith only [hx.2],by linarith only [hx.1]⟩
  have hY:=h.2 (n-x) HY
  have hB:=h.2 b ⟨hab.le,le_rfl⟩
  change |g (n-x)-g a-v*(n-x-a)| ≤ eps*(b-a) at hY
  change |g b-g a-v*(b-a)| ≤ eps*(b-a) at hB
  have H:|(g (n-x)-g a-v*(n-x-a))-(g b-g a-v*(b-a))| ≤ 2*eps*(b-a):=
    (abs_sub _ _).trans (by linarith only [hY,hB])
  rw [hv]
  convert H using 1
  unfold g branchReflect
  rw [show n-(n-x)=x by ring]
  congr 1
  ring

lemma branchReflect_lower {f:ℝ→ℝ}{D n k e0:ℝ}
    (hTail:∀x∈Icc (0:ℝ) n,f n-f x ≤ k*(n-x)+e0*n):
    ∀y∈Icc (0:ℝ) n,(D-k)*y-e0*n ≤ branchReflect D n f y:=by
  intro y hy
  have H:=hTail (n-y) ⟨sub_nonneg.mpr hy.2,sub_le_self _ hy.1⟩
  unfold branchReflect
  nlinarith only [H]

def branchReflectCell (n:ℝ)(p:ℝ×ℝ):ℝ×ℝ:=(n-p.2,n-p.1)
lemma branchReflectCell_involutive (n:ℝ):Function.Involutive (branchReflectCell n):=by
  intro p
  apply Prod.ext <;> unfold branchReflectCell <;> ring

lemma branchReflect_pairwise (n:ℝ)(L:Finset (ℝ×ℝ))
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)):
    ((L.image (branchReflectCell n)):Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2):=by
  intro p hp q hq hpq
  obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hp
  obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp hq
  have hab:a≠b:=fun H=>hpq (congrArg (branchReflectCell n) H)
  apply Set.disjoint_left.mpr
  intro x hx hx'
  have hX:n-x∈Ioo a.1 a.2:=by
    change n-a.2 < x∧x < n-a.1 at hx
    exact ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
  have hX':n-x∈Ioo b.1 b.2:=by
    change n-b.2 < x∧x < n-b.1 at hx'
    exact ⟨by linarith only [hx'.2],by linarith only [hx'.1]⟩
  exact Set.disjoint_left.mp (hD ha hb hab) hX hX'

/-- Summing real increments over disjoint intervals of a monotone
continuous function cannot exceed the full increment. -/
lemma branch_monotone_increment_budget {f:ℝ→ℝ}(hf:Continuous f)(hm:Monotone f){A B:ℝ}(hAB:A ≤ B)
    (L:Finset (ℝ×ℝ))(hB:∀p∈L,A ≤ p.1∧p.1 ≤ p.2∧p.2 ≤ B)
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2)):
    (∑p∈L,(f p.2-f p.1)) ≤ f B-f A:=by
  let F:StieltjesFunction:=⟨f,hm,fun x=>hf.continuousAt.continuousWithinAt⟩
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
  exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr (F.mono hAB))).mp H

/-- Small total terminal count forces the sum of lengths of large
slope blocks to be small; the reflected superlinear branch has
large original chord slope. -/
theorem sparse_branch_large_slope_length {f:ℝ→ℝ}(hf:Continuous f)(hm:Monotone f)
    {n k t:ℝ}(hn:0 ≤ n)(hk:0 < k)(hf0:f 0=0)(hfN:f n ≤ t*n)
    (L S:Finset (ℝ×ℝ))(hS:S⊆L)(hB:∀p∈L,0 ≤ p.1∧p.1<p.2∧p.2 ≤ n)
    (hD:(L:Set (ℝ×ℝ)).PairwiseDisjoint (fun p=>Ioo p.1 p.2))
    (hLarge:∀p∈S,k ≤ branchSlope f p.1 p.2):
    (∑p∈S,(p.2-p.1)) ≤ (t/k)*n:=by
  have hTotal:=branch_monotone_increment_budget hf hm hn L (fun p hp=>⟨(hB p hp).1,(hB p hp).2.1.le,(hB p hp).2.2⟩) hD
  have hNonneg:∀p∈L,0 ≤ f p.2-f p.1:=fun p hp=>sub_nonneg.mpr (hm (hB p hp).2.1.le)
  have H:k*(∑p∈S,(p.2-p.1)) ≤ f n-f 0:=by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑p∈S,(f p.2-f p.1):=Finset.sum_le_sum fun p hp=>(le_div_iff₀ (sub_pos.mpr (hB p (hS hp)).2.1)).mp (hLarge p hp)
      _ ≤ _:=Finset.sum_le_sum_of_subset_of_nonneg hS (fun p hp _=>hNonneg p hp)
      _ ≤ _:=hTotal
  rw [hf0,sub_zero] at H
  apply (mul_le_mul_left hk).mp
  have H':k*(t/k)*n=t*n:=by field_simp [hk.ne']
  rw [←mul_assoc,H']
  exact H.trans hfN

end
end R339.CSWZ
