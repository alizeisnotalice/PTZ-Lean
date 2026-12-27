import Caloric.ActualHarmonicTruncation
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.IntermediateValue

/-! Genuine component reduction for the stochastic harmonic measure.
Every continuous path beginning in an open domain stays in the
connected component of its pole before the first exit. Thus it is
enough to prove a dimension-one carrier theorem for connected bounded
planar domains rather than arbitrary open sets. This is one actual
separable prerequisite for the cited Jones–Wolff theorem; the complex
potential-theoretic dimension estimate itself remains separate.
Source-only draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Metric

theorem harmonic_before_exit_component {n : ℕ} {D : Set (Spatial n)} (hD : IsOpen D)
    {x : Spatial n} {p : SpatialPath n} (hp : p 0=0) {u : ℝ≥0}
    (hu : (u:ℝ≥0∞) < harmonicExitTime D x p) :
    x+√(2:ℝ) • p u∈connectedComponentIn D x := by
  let F : ℝ≥0→Spatial n := fun t=>x+√(2:ℝ) • p t
  have hF : Continuous F := continuous_const.add (p.continuous.const_smul (√(2:ℝ)))
  have hS : IsPreconnected (F '' Icc 0 u) := isPreconnected_Icc.image F hF.continuousOn
  have hx : x∈F '' Icc 0 u := ⟨0,⟨zero_le,zero_le⟩,by simp [F,hp]⟩
  have hsub : F '' Icc 0 u ⊆ D := by
    rintro _ ⟨t,ht,rfl⟩
    apply harmonic_before_exit hD
    apply lt_of_le_of_lt _ hu
    exact_mod_cast ht.2
  exact hS.subset_connectedComponentIn hx hsub (mem_image_of_mem F ⟨zero_le,le_rfl⟩)

theorem harmonic_exit_component_time {n : ℕ} {D : Set (Spatial n)} (hD : IsOpen D)
    {x : Spatial n} {p : SpatialPath n} (hp : p 0=0) :
    harmonicExitTime (connectedComponentIn D x) x p=harmonicExitTime D x p := by
  let C := connectedComponentIn D x
  have hC : IsOpen C := hD.connectedComponentIn
  have hCD : C⊆D := connectedComponentIn_subset D x
  apply le_antisymm
  · by_cases ht : harmonicExitTime D x p=∞
    · rw [ht]
      exact le_top
    · let τ := (harmonicExitTime D x p).toNNReal
      have hOut : trajectory .forward (harmonicPole x) p τ∉harmonicCylinder C := by
        intro h
        exact harmonic_exit_outside hD ht (hCD h)
      have hle := exitTime_le_of_outside_at (c:=.forward) (harmonicCylinder_open hC)
        (harmonicPole x) p τ hOut
      exact hle.trans_eq (ENNReal.coe_toNNReal ht)
  · by_contra! ht
    have hfin : harmonicExitTime C x p≠∞ := ne_top_of_lt ht
    let u := (harmonicExitTime C x p).toNNReal
    have hu : (u:ℝ≥0∞)<harmonicExitTime D x p := by
      rw [ENNReal.coe_toNNReal hfin]
      exact ht
    exact harmonic_exit_outside hC hfin (harmonic_before_exit_component hD hp hu)

theorem harmonic_exit_component_point {n : ℕ} {D : Set (Spatial n)} (hD : IsOpen D)
    {x : Spatial n} {p : SpatialPath n} (hp : p 0=0) :
    harmonicExitPoint (connectedComponentIn D x) x p=harmonicExitPoint D x p := by
  rw [harmonicExitPoint_formula,harmonicExitPoint_formula,harmonic_exit_component_time hD hp]

theorem harmonicMeasure_component_eq {n : ℕ} {D : Set (Spatial n)} (hD : IsOpen D)
    (x : Spatial n) :
    harmonicMeasure (connectedComponentIn D x) x=harmonicMeasure D x := by
  have hp : ∀ᵐ p∂wienerMeasure n,p 0=0 := wiener_zero_ae (wienerLaw_actual n)
  have hSet :
      {p | harmonicExitTime (connectedComponentIn D x) x p≠∞}=ᵐ[wienerMeasure n]
      {p | harmonicExitTime D x p≠∞} := by
    filter_upwards [hp] with p hp
    simp [harmonic_exit_component_time hD hp]
  unfold harmonicMeasure
  rw [Measure.restrict_congr_set hSet]
  apply Measure.map_congr
  filter_upwards [ae_restrict_of_ae hp] with p hp
  exact harmonic_exit_component_point hD hp

/-- Exact sufficient bounded-connected original Jones–Wolff input.
This remains a statement (not a theorem asserted without proof). -/
def JonesWolffConnectedBoundedBrownian : Prop :=
  ∀ (D : Set (Spatial 2)),IsOpen D → IsConnected D → Bornology.IsBounded D →
    ∀ x∈D, ∃ E : Set (Spatial 2),MeasurableSet E ∧
      harmonicMeasure D x Eᶜ=0 ∧ dimH E≤1

theorem JonesWolff_bounded_of_connected (hJW : JonesWolffConnectedBoundedBrownian) :
    JonesWolffBoundedBrownian := by
  intro D hD hBound x hx
  let C:=connectedComponentIn D x
  have hCopen : IsOpen C := hD.connectedComponentIn
  have hCconn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hx
  have hxC : x∈C := mem_connectedComponentIn hx
  have hCB : Bornology.IsBounded C := hBound.subset (connectedComponentIn_subset D x)
  obtain ⟨E,hE,hFull,hDim⟩ := hJW C hCopen hCconn hCB x hxC
  exact ⟨E,hE,(harmonicMeasure_component_eq hD x) ▸ hFull,hDim⟩

theorem harmonicGap_two_of_JW_connected (hJW : JonesWolffConnectedBoundedBrownian) :
    harmonicGap 2=1 :=
  harmonicGap_two_of_JW (JonesWolff_bounded_of_connected hJW)

#print axioms harmonic_before_exit_component
#print axioms harmonicMeasure_component_eq
#print axioms JonesWolff_bounded_of_connected
#print axioms harmonicGap_two_of_JW_connected
end Caloric.Actual
