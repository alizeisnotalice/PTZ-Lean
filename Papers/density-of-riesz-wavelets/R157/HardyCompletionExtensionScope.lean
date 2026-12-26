import R157.HardyCompletionMaximum
import R157.HardyAnalyticExtensionEquiv
namespace R157
open Set Metric Matrix
noncomputable section
variable {d m n:ℕ}{A:Aut (d+1)}

/-- Ordinary completion with the literal analytic-extension formulation
of the source hypothesis and the actual boundary values of that
extension. The added H² columns need not have boundary evaluations
for necessity. Sufficiency uses polynomial columns at the attained
minimal count. -/
theorem actual_source_Hardy_completion_of_extension (R:SourceReferenceMultiwavelet A m)
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)(hexp:Expansive A)
    (P:HardyMatrixData m n)
    (F:ℂ→VChannel n→L[ℂ]VChannel m)
    (hF:AnalyticOnNhd ℂ F (closedBall 0 1))
    (hAgree:EqOn (hardySymbol P.coeff) F (ball 0 1)):
    ∃z0∈closedBall (0:ℂ) 1,
      let k:=m-(coronaMatrixOfOperator (F z0)).rank
      (∀z∈closedBall (0:ℂ) 1,m-(coronaMatrixOfOperator (F z)).rank≤k) ∧
      (∀q:ℕ,(∃Q:HardyMatrixData m q,SourceHardyFrame R (appendHardyData P Q))↔k≤q) ∧
      (∀η:ℝ,0<η→∃Q:HardyMatrixData m k,(∃N:ℕ,∀j≥N,Q.coeff j=0)∧
        ‖hardyDataToLp Q‖<η∧SourceHardyFrame R (appendHardyData P Q)):=by
  obtain ⟨hP,hEq⟩:=actual_Hardy_near_disk_extension P F hF hAgree
  obtain ⟨z0,hz0,hBound,hMin,hSmall⟩:=actual_source_Hardy_completion_minimum R M hA hexp P hP
  refine ⟨z0,hz0,?_ ,?_ ,?_⟩
  · intro z hz
    simpa only [hEq hz,hEq hz0] using hBound z hz
  · simpa only [hEq hz0] using hMin
  · rw [←hEq hz0]
    exact hSmall
end
end R157
