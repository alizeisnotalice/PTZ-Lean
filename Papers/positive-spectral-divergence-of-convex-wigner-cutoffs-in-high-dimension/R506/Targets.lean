import R506.Wigner
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Convex.Topology
open MeasureTheory Set
open scoped InnerProductSpace
noncomputable section
namespace PTZ.R506
abbrev Phase (d : ℕ) := EuclideanSpace ℝ (Fin d ⊕ Fin d)
def posProj {d : ℕ} (z : Phase d) : Spatial d := (WithLp.equiv 2 _).symm (fun i => z (Sum.inl i))
def freqProj {d : ℕ} (z : Phase d) : Spatial d := (WithLp.equiv 2 _).symm (fun i => z (Sum.inr i))
def signedCutoff {d : ℕ} (E : Set (Phase d)) (f : Spatial d → ℂ) : ℝ :=
  ∫ z in E, (wigner f f (posProj z) (freqProj z)).re
def mass {d : ℕ} (f : Spatial d → ℂ) : ℝ := ∫ t : Spatial d, ‖f t‖^2
def hscale (R : ℝ) := (1/10000:ℝ) * R^(-3:ℤ)

/-- A real-analytic defining function with nonzero boundary derivative and
positive second fundamental form (outward normal, with the positive sign
convention for spheres). -/
def regularAnalyticPositive {d : ℕ} (E : Set (Phase d)) : Prop :=
  ∃ F : Phase d → ℝ, (∀ z, AnalyticAt ℝ F z) ∧
    E = {z | F z ≤ 0} ∧ ∀ z, F z = 0 → fderiv ℝ F z ≠ 0 ∧
       ∀ v, v ≠ 0 → fderiv ℝ F z v = 0 → 0 < (fderiv ℝ (fderiv ℝ F) z v) v

/-- Independent literal target for Theorem 1.1 ordinary version.  A definition
of the challenge is not a proof.  Balls are closed as defined in the paper. -/
def ordinaryTarget : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∃ c R₀ : ℝ, 0 < c ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
    ∃ (E : Set (Phase d)) (f : SchwartzMap (Spatial d) ℂ),
      IsCompact E ∧ Convex ℝ E ∧ Metric.closedBall 0 (R - hscale R) ⊆ E ∧
      E ⊆ Metric.closedBall 0 R ∧ mass f = 1 ∧ c * R^((d:ℝ)-7/2) ≤ signedCutoff E f

/-- Independent target for Theorem 1.1's real-analytic positive-curvature
version. The radius is reduced by 2h, as in the original. -/
def analyticTarget : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∃ c R₀ : ℝ, 0 < c ∧ 1 ≤ R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
    ∃ (E : Set (Phase d)) (f : SchwartzMap (Spatial d) ℂ),
      IsCompact E ∧ Convex ℝ E ∧ regularAnalyticPositive E ∧
      Metric.closedBall 0 (R - 2 * hscale R) ⊆ E ∧ E ⊆ Metric.closedBall 0 R ∧
      mass f = 1 ∧ c * R^((d:ℝ)-7/2) ≤ signedCutoff E f
end PTZ.R506
