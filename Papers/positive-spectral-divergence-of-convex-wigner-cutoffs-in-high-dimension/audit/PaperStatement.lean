import R506

/-! Independent statement checks: state the Fourier kernel, normalisation,
boundary/curvature criterion, quantifiers, and exponents without importing any
target definitions as assumptions. The four theorem examples use only the proof
constants and definitionally reduce the local paper notation. -/
open Set MeasureTheory Complex
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace PTZ.R506.PaperCheck
abbrev X (d:ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Z (d:ℕ) := EuclideanSpace ℝ (Fin d ⊕ Fin d)
def I {d:ℕ} (E:Set (Z d)) (f:X d→ℂ) : ℝ :=
  ∫ z in E, (∫ y : X d,
    let x : X d := (WithLp.equiv 2 _).symm (fun j => z (Sum.inl j))
    let ξ : X d := (WithLp.equiv 2 _).symm (fun j => z (Sum.inr j))
    Complex.exp (((-2*Real.pi*⟪y,ξ⟫_ℝ:ℝ):ℂ)*Complex.I) *
      f (x + (1/2:ℝ) • y) * conj (f (x - (1/2:ℝ) • y))).re

def curvature {d:ℕ} (E:Set (Z d)) : Prop :=
  ∃ F : Z d → ℝ, (∀ z, AnalyticAt ℝ F z) ∧ E = {z | F z ≤ 0} ∧
    ∀ z, F z=0 → fderiv ℝ F z ≠ 0 ∧
      ∀ v, v ≠ 0 → fderiv ℝ F z v = 0 → (fderiv ℝ (fderiv ℝ F) z v) v > 0

example : ∀ d:ℕ, 4≤d → ∃ c R₀:ℝ, 0<c ∧ 1≤R₀ ∧ ∀ R:ℝ, R₀≤R →
    ∃ (E:Set (Z d)) (f:SchwartzMap (X d) ℂ),
      IsCompact E ∧ Convex ℝ E ∧ Metric.closedBall 0 (R-(1/10000:ℝ)*R^(-3:ℤ))⊆E ∧
      E⊆Metric.closedBall 0 R ∧ (∫ x:X d, ‖f x‖^2)=1 ∧
      c*R^((d:ℝ)-7/2)≤I E f := theorem_1_1

example : ∀ d:ℕ, 4≤d → ∃ c R₀:ℝ, 0<c ∧ 1≤R₀ ∧ ∀ R:ℝ, R₀≤R →
    ∃ (E:Set (Z d)) (f:SchwartzMap (X d) ℂ),
      IsCompact E ∧ Convex ℝ E ∧ curvature E ∧
      Metric.closedBall 0 (R-2*((1/10000:ℝ)*R^(-3:ℤ)))⊆E ∧
      E⊆Metric.closedBall 0 R ∧ (∫ x:X d, ‖f x‖^2)=1 ∧
      c*R^((d:ℝ)-7/2)≤I E f := theorem_1_1_analytic

example (d:ℕ) (hd:4≤d) : ∃ c R₀:ℝ, 0<c ∧ 1≤R₀ ∧ ∀ R:ℝ, R₀≤R →
    ∃ (E:Set (Z d)) (f:SchwartzMap (X d) ℂ),
      IsCompact E ∧ Convex ℝ E ∧ curvature E ∧
      Metric.closedBall 0 (R-2*((1/10000:ℝ)*R^(-3:ℤ)))⊆E ∧
      E⊆Metric.closedBall 0 R ∧ (∫ x:X d, ‖f x‖^2)=1 ∧
      c*(volume.real E)^((2*(d:ℝ)-7)/(4*d))≤I E f := critical_volume_family d hd

example (d:ℕ) (hd:4≤d) (δ M:ℝ) (hδ:δ < (2*(d:ℝ)-7)/(4*d)) (hM:0<M) :
    ∃ (E:Set (Z d)) (f:SchwartzMap (X d) ℂ),
      IsCompact E ∧ Convex ℝ E ∧ curvature E ∧ (∫ x:X d, ‖f x‖^2)=1 ∧
      M*(volume.real E)^δ < I E f := no_volume_loss d hd δ M hδ hM

-- The real signed objective is *equal* to the full complex integral, not
-- merely a bound on an unrelated real component.
example (d:ℕ) (E:Set (Z d)) (f:X d→ℂ) :
    (I E f:ℂ) = ∫ z in E, wigner f f (posProj z) (freqProj z) :=
  signedCutoff_eq_complex_integral E f
end PTZ.R506.PaperCheck
