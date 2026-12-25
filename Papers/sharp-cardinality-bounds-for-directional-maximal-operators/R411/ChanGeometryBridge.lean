import R411.ChanLocalNet
import R411.GeometryTestFamily
namespace R411
open Set Filter Metric
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2100000

lemma chanCrossMask_mono {d:ℕ} {A B:Set (DVec d)} (hAB:A⊆B) :
    actualCrossMask A⊆actualCrossMask B := by
  rintro ξ ⟨x,hx,y,hy,hxneg,hypos⟩
  exact ⟨x,interior_mono hAB hx,y,interior_mono hAB hy,hxneg,hypos⟩

def chanChartNormal {d:ℕ} (ξ:DVec (d+1)) : DVec d :=
  (WithLp.equiv 2 _).symm (fun j=>ξ j.succ)

lemma chanChartFrequency_reconstruct {d:ℕ} (ξ:DVec (d+1)) :
    actualChartFrequency (ξ 0) (chanChartNormal ξ)=ξ := by
  ext j
  refine Fin.cases ?_ (fun i=>?_) j <;> rfl

lemma chanChartEval_normal {d:ℕ} (ξ:DVec (d+1)) (p:DVec d) :
    actualChartEval ξ p=ξ 0+inner ℝ (chanChartNormal ξ) p := by
  nth_rw 1 [←chanChartFrequency_reconstruct ξ]
  exact actualChartEval_frequency _ _ _

/-- Strict crossing of a subset of a simplex forces both signs on the
actual simplex vertices. -/
theorem chanCrossMask_simplex_subset {d k:ℕ} {C:Set (DVec d)}
    (z:Fin k→DVec d) (hC:C⊆convexHull ℝ (range z))
    {ξ:DVec (d+1)} (hCross:ξ∈actualCrossMask C) :
    (∃ j,0 < actualChartEval ξ (z j)) ∧ (∃ j,actualChartEval ξ (z j) < 0) := by
  obtain ⟨x,hx,y,hy,hxneg,hypos⟩:=hCross
  constructor
  · by_contra! h
    let B : Set (DVec d):={p|inner ℝ (chanChartNormal ξ) p ≤ -ξ 0}
    have hConv : Convex ℝ B := convex_halfSpace_le ((innerSL ℝ (chanChartNormal ξ)).toLinearMap.isLinear) _
    have hSub : range z⊆B := by
      rintro _ ⟨i,rfl⟩
      have H := h i
      rw [chanChartEval_normal] at H
      change inner ℝ (chanChartNormal ξ) (z i) ≤ -ξ 0
      linarith
    have hyB := (convexHull_min hSub hConv) (hC (interior_subset hy))
    change inner ℝ (chanChartNormal ξ) y ≤ -ξ 0 at hyB
    rw [chanChartEval_normal] at hypos
    linarith
  · by_contra! h
    let B : Set (DVec d):={p|-ξ 0 ≤ inner ℝ (chanChartNormal ξ) p}
    have hConv : Convex ℝ B := convex_halfSpace_ge ((innerSL ℝ (chanChartNormal ξ)).toLinearMap.isLinear) _
    have hSub : range z⊆B := by
      rintro _ ⟨i,rfl⟩
      have H := h i
      rw [chanChartEval_normal] at H
      change -ξ 0 ≤ inner ℝ (chanChartNormal ξ) (z i)
      linarith
    have hxB := (convexHull_min hSub hConv) (hC (interior_subset hx))
    change -ξ 0 ≤ inner ℝ (chanChartNormal ξ) x at hxB
    rw [chanChartEval_normal] at hxneg
    linarith

end
end R411
