import Caloric.ActualJWStoppedGridBudget
import Caloric.ActualJWEntropyMassArithmetic

/-! Exact remaining analytic interface for the genuine post-stopping
disk configuration. This is a named proposition awaiting the actual
contour/Stokes theorem, NOT an axiom nor a proved assertion.
It mentions actual infinity laws, physical disks and physical entropy
bad-cell selection; no global carrier conclusion is a premise.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators Classical
namespace Caloric.Actual
open Set Filter Metric MeasureTheory
open JWGridSquare

def JWActualStoppedEntropyBound (e C:ℝ)(N₀ k₀ M₀:ℕ):Prop:=
  ∀{N k:ℕ},N₀≤N→k₀≤k→∀{S A:Finset (JWGridSquare N)}
    (D:JWStoppingState N k S A),D.active.Nonempty→
    gridComplexHomeomorph N '' D.actualObstacle⊆ball (0:ℂ) (1/2)→
    ∀M:ℝ,(M₀:ℝ)≤M→1≤M→M^2≤Real.log (1/jwMesh N)→
    (∀P∈D.active,∀x∈P.cell,∀t:ℝ,(P.unitSide:ℝ)≤t→
      D.actualStateLaw (actualOpenBall x t)≤ENNReal.ofReal (18*M*(t*physicalMesh N)))→
    ∑P∈jwStoppedTypeII D e,(D.actualStateLaw P.cell).toReal≤
      C*(Real.log (Real.log (1/jwMesh N))/Real.log (1/jwMesh N))/e

def JWActualStoppedEntropyAll : Prop :=
  ∀e:ℝ,0<e→e≤1/8→∃C:ℝ,0≤C∧∃N₀ k₀ M₀:ℕ,JWActualStoppedEntropyBound e C N₀ k₀ M₀

end Caloric.Actual
