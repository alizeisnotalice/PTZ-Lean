import R210.ActualEndpointLpSpace
import R210.ActualPolygonHull
namespace R210.Actual
open MeasureTheory Set Filter Complex Metric
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 2300000

abbrev L4:=PLp 4
abbrev L43:=PLp (ENNReal.ofReal (4/3:ℝ))
local instance : Fact (1≤ENNReal.ofReal (4/3:ℝ)):=⟨by norm_num⟩
local instance : Fact (1≤ENNReal.ofReal (4:ℝ)):=⟨by norm_num⟩

/-- The literal whole-space strong norms of the actual Fourier
multipliers by the convex hull of the N equally spaced unit vectors.
The operators are the unique continuous extensions of their true
L² action, and their norms are genuine Mathlib operator norms. -/
theorem paper_R210_theorem_full_Lp :
    ∃ c C:ℝ,0<c∧0<C∧∀ (N:ℕ),3≤N→∀ α:ℝ,
      polygon N α=convexHull ℝ (polygonVertices N α) ∧
      ∃ (A4:PLp (ENNReal.ofReal (4:ℝ))→L[ℂ]PLp (ENNReal.ofReal (4:ℝ)))
        (A43:L43→L[ℂ]L43),
        (∀ (f:L2) (hf:MemLp f (ENNReal.ofReal (4:ℝ)) volume),
          A4 (hf.toLp f)=ᵐ[volume] T (polygonSymbol N α) f) ∧
        (∀ (f:L2) (hf:MemLp f (ENNReal.ofReal (4/3:ℝ)) volume),
          A43 (hf.toLp f)=ᵐ[volume] T (polygonSymbol N α) f) ∧
        c*Real.log (2+(N:ℝ))≤‖A4‖∧‖A4‖=‖A43‖∧‖A43‖≤C*Real.log (2+(N:ℝ)):=by
  obtain ⟨c,C,hc,hC,H⟩:=paper_R210_theorem_1_1
  obtain ⟨B,hB,HB⟩:=actual_polygon_endpoint_four
  refine ⟨c,C,hc,hC,?_⟩
  intro N hN α
  let m:=polygonSymbol N α
  let K:=B*Real.log (2+(N:ℝ))
  have hK:0≤K:=mul_nonneg hB.le (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N]))
  have H4:EndpointBound m 4 (ENNReal.ofReal K):=HB N hN α
  have H43:EndpointBound m (4/3) (ENNReal.ofReal K):=(actual_polygon_endpoint_duality hN α hK).mp H4
  let A4:=actualEndpointOperator m hK H4
  let A43:=actualEndpointOperator m hK H43
  have HNorm4:=endpointNorm_eq_actual m hK H4
  have HNorm43:=endpointNorm_eq_actual m hK H43
  have HM:=H N hN α
  rw [HNorm4,HNorm43] at HM
  exact ⟨polygon_eq_convexHull hN α,A4,A43,
    actualEndpointOperator_on_L2 m hK H4,actualEndpointOperator_on_L2 m hK H43,HM⟩

end
end R210.Actual
