import R411.ThinCommonSlicingProof
import R411.SharedGeometry
namespace R411
noncomputable section

/-- Actual whole Theorem 1.3 is obtained from actual Theorem 1.1,
without any remaining geometric probability-law hypothesis. Generic
true subspace intersections, measurable rotation-equivariant directional
law, exact polar product measure, arbitrary radii and actual positivity
transfer are all proved in Lean. -/
theorem paper_thin_from_actual_line (hLine : PaperLineTheorem) : PaperThinTheorem :=
  paper_thin_theorem_from_common_geom hLine (fun m k hk hm=>actualThinGeometricLaw_proved hk (by omega))

/-- All three original main theorems, with the external dependency list
reduced to five precisely scoped author's classical geometric/analytic
ingredients. In particular, Haar geometry is proved and the common
Chan geometry supplies both the positive and Mikhlin branches. -/
theorem paper_R411_main_from_five_ingredients
    (hKatz : ActualKatzPlanarBound)
    (hGeom : ∀ d : ℕ, 2 ≤ d → ActualSmoothGeometricDensity d)
    (hDPP : ∀ (P : ActualPositiveBandlimitedKernel) (χ : ActualSmoothCompactLowCutoff),
      ∀ d : ℕ, 2 ≤ d → ∀ F : ℕ,ActualFacetSwitchLocalTheorem d F P χ)
    (hW : ScalarHilbertWeakOne)
    (hHonzik : ∀ d : ℕ, 2 ≤ d → ActualHonzikLocalBound (d+1)) :
    PaperR411MainTheorems := by
  obtain ⟨P⟩ := actualPositiveBandlimitedKernel_exists
  obtain ⟨χ⟩ := actualSmoothCompactLowCutoff_exists
  let hLine := paper_line_theorem_from_external_ingredients P χ hKatz hGeom (hDPP P χ) hW
  exact ⟨hLine,paper_mikhlin_from_geometry_Honzik
    (fun d hd=>actualMikhlinGeometricDensity_of_smooth (hGeom d hd)) hHonzik,
    paper_thin_from_actual_line hLine⟩

end
end R411
