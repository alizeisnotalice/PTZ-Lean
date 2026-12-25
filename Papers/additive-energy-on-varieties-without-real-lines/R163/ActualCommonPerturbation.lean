import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Instances.Real.Lemmas

namespace R163.Actual
open Set Filter
open scoped Topology
noncomputable section
attribute [local instance] Classical.propDecidable

/-- Common small positive level, avoiding finitely many exceptional
values per chosen source, while preserving its actual local label.
Finite source list, arbitrary label type. -/
theorem finite_common_positive_perturbation {ι A:Type*} [Fintype ι] [Nonempty ι]
    (f:ι→ℝ→ℝ) (L:ι→ℝ→A) (x:ι→ℝ)
    (bad:ι→Set ℝ) (hbad:∀ i,(bad i).Finite)
    (hf:∀ i,Continuous (f i)) (hzero:∀ i,f i (x i)=0)
    (hnonneg:∀ i t,0≤f i t)
    (hzfinite:∀ i,({t:ℝ|f i t=0}:Set ℝ).Finite)
    (hL:∀ i,∀ᶠ t in 𝓝 (x i),L i t=L i (x i)) :
    ∃ ε:ℝ,0<ε ∧ ∀ i,ε∉bad i ∧ ∃ t,f i t=ε ∧ L i t=L i (x i) := by
  classical
  have hchoose:∀ i,∃ y:ℝ,x i<y ∧ 0<f i y ∧
      ∀ t∈Icc (x i) y,L i t=L i (x i) := by
    intro i
    obtain ⟨δ,hδ,hδL⟩:=Metric.mem_nhds_iff.mp (hL i)
    have hi:(Ioo (x i) (x i+δ):Set ℝ).Infinite:=Set.Ioo_infinite (by linarith)
    obtain ⟨y,hy⟩:=(hi.diff (hzfinite i)).nonempty
    have hfy:0<f i y:=lt_of_le_of_ne (hnonneg i y) (Ne.symm hy.2)
    refine ⟨y,hy.1.1,hfy,?_⟩
    intro t ht
    apply hδL
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [ht.1],by linarith [ht.2,hy.1.2]⟩
  choose y hy hfy hyL using hchoose
  obtain ⟨i0,hi0,hmin⟩:=Finset.exists_min_image (Finset.univ:Finset ι) (fun i=>f i (y i)) Finset.univ_nonempty
  let B:=⋃ i,bad i
  have hB:B.Finite:=Set.finite_iUnion hbad
  have hI:(Ioo (0:ℝ) (f i0 (y i0))).Infinite:=Set.Ioo_infinite (hfy i0)
  obtain ⟨ε,hε⟩:=(hI.diff hB).nonempty
  refine ⟨ε,hε.1.1,fun i=>⟨fun h=>hε.2 (mem_iUnion.mpr ⟨i,h⟩),?_⟩⟩
  have hle:ε≤f i (y i):=hε.1.2.le.trans (hmin i (Finset.mem_univ i))
  have hle0:f i (x i)≤ε:=by rw [hzero];exact hε.1.1.le
  obtain ⟨t,ht,he⟩:=intermediate_value_Icc (hy i).le (hf i).continuousOn ⟨hle0,hle⟩
  exact ⟨t,he,hyL i t ht⟩

end
end R163.Actual
