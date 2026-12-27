import Caloric.ActualUpperTheorem
import Caloric.ActualLiteralContactLoss

noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory Function

/-- Literal Proposition 1, using the exact top eigenvalue opening
and true physical source, gradient energy and logarithmic entropy.
All uniform hypotheses are precisely the physical rates proved
for the regularized contact graph. -/
theorem actual_literal_integrated_contact {n : ℕ} (hn : 0<n)
    {φ : OrdinaryST n→ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφN : (tsupport φ).Nonempty) {B t0 m A : ℝ}
    (hB : 0<B) (hm : 0<m) (hA : 0≤A)
    (hTime : ∀ z∈tsupport φ,t0<z.2) :
    ∃ a0≥(1:ℝ),∃ C : ℝ,0≤C ∧
      ∀ v : OrdinaryST n→ℝ,∀ hv : ContDiff ℝ 2 v, (∀ z,0<v z) →
      (∀ z,t0≤z.2→0<v z ∧ v z≤B) →
      (∀ z,t0<z.2→0≤physDefect v z) →
      ∀ ℓ≥(0:ℝ),
      let ψ : OrdinaryST n→ℝ := fun z=>φ z^2
      let L (z : OrdinaryST n) := max a0 (max (largestSpatialEigenvalue hn hv z)
          (max (-timeDerivative v z) (‖spatialGradient v z‖^2/(2*v z))))
      let Y := ∫ z,ψ z*L z
      m≤physicalContactMass ψ v → physicalContactMass ψ v≤1 →
      physicalContactEntropy ψ v≤A*(1+ℓ) →
      physicalContactEnergy ψ v/2≤Y ∧
        Y≤physicalContactEntropy ψ v+C*log (2+ℓ) := by
  obtain ⟨a0,ha0,C,hC,hProp⟩ := actual_integrated_contact_uniform hφ hφc hφN hB hm hA hTime
  refine ⟨a0,ha0,C,hC,?_⟩
  intro v hv hV hBound hF ℓ hℓ ψ L Y hM hM1 hH
  have hEq (z : OrdinaryST n) : L z=contactOpening v a0 z :=
    (contactOpening_literal_eigenvalue hn hv ha0 z).symm
  have hY : Y=physicalContactOpeningIntegral ψ v a0 := by
    unfold Y physicalContactOpeningIntegral
    simp_rw [hEq]
  rw [hY]
  exact hProp v hv hV hBound hF ℓ hℓ hM hM1 hH

/-- The supremum of the actual upper Hausdorff dimensions over
open domains and nonzero first-exit laws, in the chosen time direction.
The canonical Wiener measure was constructed without an existence axiom. -/
def actualCaloricDimension (n : ℕ) (c : Clock) : ℝ≥0∞ :=
  sSup {d : ℝ≥0∞ | ∃ Ω : Set (SpaceTime n),∃ z∈Ω,IsOpen Ω ∧
    caloricMeasure (wienerMeasure n) c Ω z≠0 ∧
    d=upperMeasureDim (caloricMeasure (wienerMeasure n) c Ω z)}

/-- Literal upper half of published Theorem 1, for the actual
supremum over all domains and poles, both clocks. The strict lower
construction is a separate theorem and is not asserted here. -/
theorem actual_caloric_dimension_upper (n : ℕ) (hn : 0<n) (c : Clock) :
    actualCaloricDimension n c≤(n:ℝ≥0∞)+4/3 := by
  unfold actualCaloricDimension
  apply sSup_le
  rintro d ⟨Ω,z,hz,hΩ,hμ,rfl⟩
  exact actual_caloric_upper hn (wienerLaw_actual n) hΩ c hz

/-- The upper dimension limit is attained by a genuine full Borel
carrier of the actual caloric measure for every interior pole, not
just an infimum over an abstract family. -/
theorem actual_caloric_full_carrier {n : ℕ} (hn : 0<n)
    {P : Measure (SpatialPath n)} (hP : WienerLaw P) {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (c : Clock) {z : SpaceTime n} (hz : z∈Ω) :
    ∃ E : Set (SpaceTime n),MeasurableSet E ∧
      caloricMeasure P c Ω z Eᶜ=0 ∧ dimH E≤(n:ℝ≥0∞)+4/3 := by
  let b : ℝ≥0 := n+4/3
  have hb : (b:ℝ≥0∞)=(n:ℝ≥0∞)+4/3 := by
    unfold b
    rw [ENNReal.coe_add,ENNReal.coe_div] <;> norm_num
  rw [←hb]
  apply upperMeasureDim_carrier_at_bound _ b
  rw [hb]
  exact actual_caloric_upper hn hP hΩ c hz

end Caloric.Actual
