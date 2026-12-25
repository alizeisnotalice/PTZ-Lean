import R136.ActualR136TheoremTwo
import R17.ActualEndpointBVLimit
import R17.ActualSmoothVariation

namespace R136
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1500000

/-- The actual cited endpoint input follows from the independent
R17 smooth theorem and the actual arbitrary-BV limit receiver. No
remaining theorem-parameter or custom axiom. -/
theorem actual_R136_positive_aperture_global_BV {n:ℕ} (hn:1≤n) (α:ℝ) (hα:0<α):
    PositiveApertureGlobalBV n α:=by
  letI:Nonempty (Fin (n+1)):=⟨0⟩
  have hd:2≤n+1:=by omega
  obtain ⟨C,hC,H⟩:=R17.actual_smooth_symmetric_variation n hd hα (le_refl α)
  have hSmooth:∃ C:ℝ,0<C ∧ ∀β:ℝ,α≤β→β≤α→R17.SmoothDyadicBandVariation (n+1) β C:=by
    refine ⟨C,hC,?_⟩
    intro β hβ hβ' g hg hgc N
    exact H β hβ hβ' g hg hgc N
  obtain ⟨K,hK,HK⟩:=R17.actual_positive_aperture_BV_after_smooth hd α α hα (le_refl α) hSmooth
  refine ⟨K,hK,?_⟩
  intro g hg G hN
  exact HK α (le_refl _) (le_refl _) g hg G hN

/-- R136 Theorem 1.2's actual vector singular-measure formula, with the
cited endpoint theorem now genuinely proved in the imported R17 chain. -/
theorem actual_R136_theorem_1_2_jump {n:ℕ} (hn:1≤n) (α:ℝ) (hα:0<α):
    ∀u:BVSpace (n+1)→ℝ,Integrable u volume→
    ∀G:PolarGradient univ u,
    let g:=fun y=>|u y|
    let U:=actualMaxReal α g
    LocallyIntegrable U volume ∧ ∃ (H:PolarGradient univ g)(K:PolarGradient univ U),
      let ν:=((surfaceMeasure n).restrict (actualJumpSet g)).withDensity (maximalJumpWeight α g)
      K.mass.singularPart volume=ν ∧
      (∀ v:BVSpace (n+1),∀ S:Set (BVSpace (n+1)),
      (∫ x in S,@inner ℝ _ _ (K.polar x) v ∂(K.mass.singularPart volume))=
        ∫ x in S,@inner ℝ _ _ (H.polar x) v ∂ν):=
  actual_R136_theorem_1_2_jump_after_endpoint hn α hα (actual_R136_positive_aperture_global_BV hn α hα)

/-- R136 Theorem 1.2 exact universal W11 threshold, without external
premises: d≥2 and all positive apertures, real signed BV inputs. -/
theorem actual_R136_theorem_1_2_threshold {n:ℕ} (hn:1≤n) (α:ℝ) (hα:0<α):
    (∃ C:ℝ,0<C ∧ ∀u:BVSpace (n+1)→ℝ,Integrable u volume→∀G:PolarGradient univ u,
      let U:=actualMaxReal α (fun y=>|u y|)
      LocallyIntegrable U volume ∧
      ∃ F:BVSpace (n+1)→BVSpace (n+1),Integrable F volume ∧
        (∫ x,‖F x‖)≤C*(G.mass univ).toReal ∧
        ∀ (φ:BVSpace (n+1)→ℝ),ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ→HasCompactSupport φ→
          ∀v:BVSpace (n+1),-(∫ x,U x*fderiv ℝ φ x v)=∫ x,φ x*@inner ℝ _ _ (F x) v) ↔ 1≤α:=
  actual_R136_theorem_1_2_threshold_after_endpoint hn α hα (actual_R136_positive_aperture_global_BV hn α hα)

end
end R136
