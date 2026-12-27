import Caloric.ActualContactLossBound
import Caloric.ActualLiteralContactCover

noncomputable section
open scoped Topology InnerProductSpace MeasureTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory

/-- Exact numbered Lemma 4 with the literal upper-eigenvalue threshold
and true physical Jacobian of the published contact map. -/
theorem actual_literal_contact_loss {n : ℕ} (hn : 0<n)
    {φ : OrdinaryST n→ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφN : (tsupport φ).Nonempty) {B t0 : ℝ} (hB : 0<B)
    (hTime : ∀ z∈tsupport φ,t0<z.2) :
    ∃ a0≥(1:ℝ),∃ D : Set (OrdinaryST n),∃ C : ℝ,
      IsOpen D ∧ IsCompact (closure D) ∧ closure D⊆{z | t0<z.2} ∧
      tsupport φ⊆D ∧ 0≤C ∧
      ∀ v : OrdinaryST n→ℝ,∀ hv : ContDiff ℝ 2 v,
        (∀ z,0<v z) →
        (∀ z,t0≤z.2→0<v z ∧ v z≤B) →
        (∀ z,t0<z.2→0≤physDefect v z) →
        let M := ∫ z,φ z^2*physDefect v z
        let L (z : OrdinaryST n) := max a0 (max (largestSpatialEigenvalue hn hv z)
          (max (-timeDerivative v z) (‖spatialGradient v z‖^2/(2*v z))))
        M≤1 → ∀ a≥a0,
          let X := ∫ z in D,φ z^2*(1-{w | L w≤a}.indicator (contactJacobian v a) z)
          0≤X ∧ X≤M/a+C/(a*√a) := by
  obtain ⟨a0,ha0,D,C,hD,hK,hT,hSupport,hC,hLoss⟩ :=
    actual_contact_loss_uniform hφ hφc hφN hB hTime
  refine ⟨a0,ha0,D,C,hD,hK,hT,hSupport,hC,?_⟩
  intro v hv hV hBound hDefect M L hM a ha X
  have hEq (z : OrdinaryST n) : L z=contactOpening v a0 z :=
    (contactOpening_literal_eigenvalue hn hv ha0 z).symm
  have hSet : {z | L z≤a}={z | contactAdmissible v a0 a z} := by
    ext z;change (L z≤a ↔ _)
    rw [hEq]
    exact contactOpening_le_iff ha0 (hV z)
  have hX : X=contactLossIntegral (fun z=>φ z^2) v D a0 a := by
    unfold X contactLossIntegral contactLoss
    rw [hSet]
  rw [hX]
  exact hLoss v hv hBound hDefect hM a ha
end Caloric.Actual
