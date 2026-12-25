import R411.ThinHaarReceiver
namespace R411
noncomputable section

/-- All three main theorems of R411 Version 3 at their actual objects and
quantifiers. Does not include extra §8 extensions. -/
def PaperR411MainTheorems : Prop :=
  PaperLineTheorem ∧ PaperMikhlinTheorem ∧ PaperThinTheorem

/-- Complete formal reduction of the three principal theorems to the
explicit external ingredients of the original mathematical proof.
These ingredients are not themselves asserted unconditionally here:
Katz, Chan geometry (two formulations), DPP local positive comparison,
scalar weak Hilbert-star, Honzik local Marcinkiewicz, and the common
Haar subspace intersection law. All inequalities and limits in the
actual operator receivers are genuinely Lean-proved. -/
theorem paper_R411_main_from_external_ingredients
    (P : ActualPositiveBandlimitedKernel) (χ : ActualSmoothCompactLowCutoff)
    (hKatz : ActualKatzPlanarBound)
    (hGeom : ∀ d : ℕ, 2 ≤ d → ActualSmoothGeometricDensity d)
    (hDPP : ∀ d : ℕ, 2 ≤ d → ∀ F : ℕ,ActualFacetSwitchLocalTheorem d F P χ)
    (hW : ScalarHilbertWeakOne)
    (hMikhlinGeom : ∀ d : ℕ, 2 ≤ d → ActualMikhlinGeometricDensity d)
    (hHonzik : ∀ d : ℕ, 2 ≤ d → ActualHonzikLocalBound (d+1))
    (hHaar : ∀ m k : ℕ, 1 ≤ k → k+2 ≤ m → ActualThinGeometricLaw (m-k+1) k m) :
    PaperR411MainTheorems := by
  let hLine := paper_line_theorem_from_external_ingredients P χ hKatz hGeom hDPP hW
  exact ⟨hLine,paper_mikhlin_from_geometry_Honzik hMikhlinGeom hHonzik,
    paper_thin_theorem_from_common_geom hLine hHaar⟩

/-- The actual kernel and cutoff choices can be discharged by proven
existence. Only the explicitly stated classical mathematical inputs
remain. -/
theorem paper_R411_main_from_named_ingredients
    (hKatz : ActualKatzPlanarBound)
    (hGeom : ∀ d : ℕ, 2 ≤ d → ActualSmoothGeometricDensity d)
    (hDPP : ∀ (P : ActualPositiveBandlimitedKernel) (χ : ActualSmoothCompactLowCutoff),
      ∀ d : ℕ, 2 ≤ d → ∀ F : ℕ,ActualFacetSwitchLocalTheorem d F P χ)
    (hW : ScalarHilbertWeakOne)
    (hMikhlinGeom : ∀ d : ℕ, 2 ≤ d → ActualMikhlinGeometricDensity d)
    (hHonzik : ∀ d : ℕ, 2 ≤ d → ActualHonzikLocalBound (d+1))
    (hHaar : ∀ m k : ℕ, 1 ≤ k → k+2 ≤ m → ActualThinGeometricLaw (m-k+1) k m) :
    PaperR411MainTheorems := by
  obtain ⟨P⟩ := actualPositiveBandlimitedKernel_exists
  obtain ⟨χ⟩ := actualSmoothCompactLowCutoff_exists
  exact paper_R411_main_from_external_ingredients P χ hKatz hGeom (hDPP P χ) hW hMikhlinGeom hHonzik hHaar

end
end R411
