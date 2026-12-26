import R339.CSWZBranchStable
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
namespace R339.CSWZ
open Set MeasureTheory Filter Metric Finset BoundedContinuousFunction
open scoped Topology Classical BigOperators ENNReal NNReal unitInterval
noncomputable section
set_option maxHeartbeats 4000000

def branchFns (D:ℝ≥0)(t e0:ℝ):Set (I→ᵇℝ):=
  {f|f 0=0∧(∀x:I,t*(x:ℝ)-e0 ≤ f x)∧LipschitzWith D f}

lemma branchFns_closed (D:ℝ≥0)(t e0:ℝ):IsClosed (branchFns D t e0):=by
  have he:branchFns D t e0={f:I→ᵇℝ|f 0=0}∩(⋂x:I,{f|t*(x:ℝ)-e0 ≤ f x})∩
    (⋂x:I,⋂y:I,{f|dist (f x) (f y) ≤ (D:ℝ)*dist x y}):=by
    ext f
    simp only [branchFns,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter,lipschitzWith_iff_dist_le_mul,and_assoc]
  rw [he]
  exact ((isClosed_eq continuous_eval_const continuous_const).inter
    (isClosed_iInter fun x=>isClosed_le continuous_const continuous_eval_const)).inter
    (isClosed_iInter fun x=>isClosed_iInter fun y=>isClosed_le (continuous_eval_const.dist continuous_eval_const) continuous_const)

lemma branchFns_compact (D:ℝ≥0)(t e0:ℝ):IsCompact (branchFns D t e0):=by
  apply arzela_ascoli₂ (Icc (-(D:ℝ)) (D:ℝ)) isCompact_Icc _ (branchFns_closed D t e0)
  · intro f x hf
    have H:=hf.2.2.dist_le_mul x 0
    rw [hf.1,Real.dist_eq,sub_zero] at H
    have hX:dist x 0 ≤ 1:=by
      change dist (x:ℝ) (0:ℝ) ≤ 1
      rw [Real.dist_eq,sub_zero,abs_of_nonneg x.2.1]
      exact x.2.2
    exact abs_le.mp (H.trans (by simpa using mul_le_mul_of_nonneg_left hX D.coe_nonneg))
  · exact Metric.equicontinuous_of_continuity_modulus (fun r=>(D:ℝ)*r)
      (by
        have H:Tendsto (fun r:ℝ=>(D:ℝ)*r) (𝓝 0) (𝓝 ((D:ℝ)*0)):=tendsto_const_nhds.mul tendsto_id
        simpa using H) _
      (fun x y f=>f.2.2.2.dist_le_mul x y)

def branchExtend (f:I→ᵇℝ):ℝ→ℝ:=fun x=>f (Set.projIcc 0 1 zero_le_one x)

lemma branchExtend_of_mem (f:I→ᵇℝ){x:ℝ}(hx:x∈Icc (0:ℝ) 1):
    branchExtend f x=f ⟨x,hx⟩:=by unfold branchExtend;rw [Set.projIcc_of_mem _ hx]

lemma branchExtend_lip {f:I→ᵇℝ}{D:ℝ≥0}(hf:LipschitzWith D f):
    LipschitzWith D (branchExtend f):=by
  simpa [branchExtend,Function.comp_def] using hf.comp (LipschitzWith.projIcc (show (0:ℝ) ≤ 1 by norm_num))

lemma finite_positive_lower_bound {A:Type*}(L:Finset A)(f:A→ℝ)(h:∀p∈L,0 < f p):
    ∃τ:ℝ,0 < τ∧∀p∈L,τ ≤ f p:=by
  induction L using Finset.induction_on with
  | empty=>exact ⟨1,by norm_num,by simp⟩
  | @insert p L hp ih=>
    obtain ⟨τ,hτ,hτL⟩:=ih (fun q hq=>h q (Finset.mem_insert_of_mem hq))
    refine ⟨min τ (f p),lt_min hτ (h p (Finset.mem_insert_self _ _)),?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hτL q hq)

/-- Uniform minimum block length for all Lipschitz functions with
the same lower slope error. This is the compactness component
of the branching-function decomposition, with explicit slack
for later integer rounding. -/
theorem actual_branch_decomposition_uniform (D:ℝ≥0){s t e0 eps ω:ℝ}
    (hst:s < t)(he:0 < eps)(hω:0 < ω):
    ∃τ:ℝ,0 < τ∧∀f:ℝ→ℝ,LipschitzWith D f→f 0=0→
      (∀x∈Icc (0:ℝ) 1,t*x-e0 ≤ f x)→
      ∃L,branchDecomposition f s eps L∧(∀p∈L,τ ≤ p.2-p.1)∧
        1-e0/(t-s)-2*ω ≤ (∑p∈L,(p.2-p.1)):=by
  let A:=branchFns D t e0
  have hA:=branchFns_compact D t e0
  have hEach:∀f:A,∃L:Finset (ℝ×ℝ),∃τ:ℝ,0 < τ∧(∀p∈L,τ ≤ p.2-p.1)∧
      branchDecomposition (branchExtend f.1) s (eps/4) L∧1-e0/(t-s)-2*ω ≤ (∑p∈L,(p.2-p.1)):=by
    intro f
    have hf0:branchExtend f.1 0=0:=by
      rw [branchExtend_of_mem _ unitInterval.zero_mem]
      exact f.2.1
    have hfLow:∀x∈Icc (0:ℝ) 1,t*x-e0 ≤ branchExtend f.1 x:=by
      intro x hx
      rw [branchExtend_of_mem _ hx]
      exact f.2.2.1 ⟨x,hx⟩
    obtain ⟨L,hL,hLen⟩:=actual_branch_decomposition (branchExtend_lip f.2.2.2) hf0 hst (show 0 < eps/4 by positivity) hω hfLow
    obtain ⟨τ,hτ,hW⟩:=finite_interval_min_width L fun p hp=>(hL.1 p hp).2.1
    exact ⟨L,τ,hτ,hW,hL,hLen⟩
  choose L τ hτ hW hDec hLen using hEach
  let U:=fun f:A=>Metric.ball f.1 (eps/8*τ f)
  have hCov:A⊆⋃f:A,U f:=by
    intro g hg
    refine Set.mem_iUnion.mpr ⟨⟨g,hg⟩,?_⟩
    change dist g g < eps/8*τ ⟨g,hg⟩
    rw [dist_self]
    exact mul_pos (by positivity) (hτ _)
  obtain ⟨T,hT⟩:=hA.elim_finite_subcover U (fun _=>isOpen_ball) hCov
  obtain ⟨τ0,hτ0,hMin⟩:=finite_positive_lower_bound T τ (fun p _=>hτ p)
  refine ⟨τ0,hτ0,?_⟩
  intro f hf hf0 hfL
  let g:I→ᵇℝ:=BoundedContinuousFunction.mkOfCompact ⟨fun x=>f (x:ℝ),hf.continuous.comp continuous_subtype_val⟩
  have hg:g∈A:=by
    refine ⟨hf0,fun x=>hfL x x.2,?_⟩
    simpa [g,Function.comp_def] using hf.comp (LipschitzWith.subtype_val (I:Set ℝ))
  obtain ⟨p,hp,hpg⟩:=Set.mem_iUnion₂.mp (hT hg)
  have hd:dist g p.1 < eps/8*τ p:=hpg
  have hNear:∀y∈Icc (0:ℝ) 1,|f y-branchExtend p.1 y| ≤ eps/8*τ p:=by
    intro y hy
    rw [branchExtend_of_mem _ hy]
    change dist (g ⟨y,hy⟩) (p.1 ⟨y,hy⟩) ≤ eps/8*τ p
    exact (BoundedContinuousFunction.dist_coe_le_dist _).trans hd.le
  exact ⟨L p,branchDecomposition_perturb he.le (hτ p) (L p) (hDec p) (hW p) hNear,
    fun q hq=>(hMin p hp).trans (hW p q hq),hLen p⟩

end
end R339.CSWZ
