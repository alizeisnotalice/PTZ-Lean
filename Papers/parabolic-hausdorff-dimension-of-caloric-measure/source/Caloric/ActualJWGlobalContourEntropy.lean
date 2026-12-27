import Caloric.ActualJWGlobalContourResidue
import Caloric.ActualJWContourHeight

noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex
set_option maxHeartbeats 2000000

theorem jw_actual_global_contour_entropy_lower {ι:Type*}[Fintype ι]
    (μ:Measure ℂ)[IsFiniteMeasure μ]{K:Set ℂ}(hK:IsCompact K)(hMass:μ K=1)
    (hConn:IsPreconnected Kᶜ)(γ:ℝ)(hRad:∀z∈K,‖z‖≤1/2)
    (A:ι→Set ℂ)(c:ι→ℂ)(B:ι→ℝ)(Q:∀i,JWPhysicalLevelContour μ K (A i) (c i) γ (B i))
    (root:ι)(hCover:K⊆⋃i,A i)
    (hDisj:Pairwise (fun i j=>Disjoint (ball (c i) (Q i).outer) (ball (c j) (Q j).outer)))
    (hUnit:∀i,ball (c i) (Q i).outer⊆ball 0 1)
    (hNonneg:∀z∉K,0≤jwExteriorPotential μ K z+γ):
    -Real.log 2≤∑i,jwNormalizedContourEntropy μ K
      (jwRadialGraph (c i) ((Q i).radius∘jwAngleDirection)):=by
  let E(i:ι):=jwNormalizedContourEntropy μ K (jwRadialGraph (c i) ((Q i).radius∘jwAngleDirection))
  have hBudget:γ≤(∑i,E i)+(Q root).level:=
    jw_actual_global_contour_residue_budget μ hK hMass hConn γ hRad A c B Q root hCover hDisj hUnit hNonneg
  have hH: (Q root).level≤γ+Real.log 2:=(Q root).height_upper hK hMass hRad (hUnit root)
  change -Real.log 2≤∑i,E i
  calc
    -Real.log 2=γ-(γ+Real.log 2):=by ring
    _≤γ-(Q root).level:=sub_le_sub_left hH γ
    _≤∑i,E i:=(sub_le_iff_le_add).2 hBudget
end Caloric.Actual
