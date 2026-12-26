import AcuteSets.ProjectionVariance
import AcuteSets.CoordinatePacking
import AcuteSets.SpreadTransfer
import AcuteSets.Whitening

noncomputable section
namespace AcuteSets
open Set MeasureTheory Filter
open scoped InnerProductSpace Pointwise ENNReal BigOperators
variable {n : ℕ} {S : Finset (Point (n+1))}

theorem imageD_symmetric (W : Point (n+1) ≃L[ℝ] Point (n+1)) :
    -(W '' differenceBody S)=W '' differenceBody S := by
  ext x; constructor
  · intro hx
    have hnx : -x∈W '' differenceBody S := by simpa using hx
    obtain ⟨y,hy,he⟩ := hnx
    exact ⟨-y,D_neg hy,by rw [map_neg,he,neg_neg]⟩
  · rintro ⟨y,hy,rfl⟩
    have hnx : -(W y)∈W '' differenceBody S := ⟨-y,D_neg hy,map_neg W y⟩
    simpa using hnx

theorem imageD_positive (W : Point (n+1) ≃L[ℝ] Point (n+1))
    (hfull : (interior (hull S)).Nonempty) : 0<volume.real (W '' differenceBody S) := by
  rw [measureReal_def,Measure.addHaar_image_continuousLinearEquiv volume W,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (abs_nonneg _),←measureReal_def]
  exact mul_pos (abs_pos.mpr (LinearEquiv.isUnit_det' W.toLinearEquiv).ne_zero)
    (D_positive_of_hull_interior hfull)

/-- Lemma 2.1 of the exact manuscript. Its normalization is the actual
whitened Lebesgue-volume law on the difference body, established by
`exists_whitening`. Every subset, direction and real center is retained. -/
theorem first_moment_spread (W : Point (n+1) ≃L[ℝ] Point (n+1))
    (hS : IsAcute (S : Set (Point (n+1)))) (hfull : (interior (hull S)).Nonempty)
    (hW : ∀ v : Point (n+1), directionalMoment (W '' differenceBody S) v=‖v‖^2)
    (H : Finset (Point (n+1))) (hH : H⊆S) {a : Point (n+1)} (ha : ‖a‖=1) (c : ℝ) :
    let f := ((1/2:ℝ)^(n+1))*H.card
    max (max (f-1/2) (6*f/5-611/1000)) (7*f/5-373/500) ≤
      Real.sqrt 2*((1/2:ℝ)^(n+1))*(∑ p∈H,|⟪a,W p⟫_ℝ-c|) := by
  let C := W '' differenceBody S
  have hC : IsCompact C := D_compact.image W.continuous
  have hCv : Convex ℝ C := D_convex.linear_image W.toLinearMap
  have hpos : 0<volume.real C := imageD_positive W hfull
  have hsym : -C=C := imageD_symmetric W
  obtain ⟨B,hB,hG,htan⟩ := actual_direction_tangents hC hCv hpos hsym hW ha
  let T := W.trans (basisCoords B)
  let g := sectionDensity (basisCoords B '' C)
  have he : T '' differenceBody S=basisCoords B '' C := by
    change (basisCoords B ∘ W) '' differenceBody S=basisCoords B '' (W '' differenceBody S)
    rw [Set.image_comp]
  have hpack := actual_slice_packing T hS hfull H hH
  rw [he] at hpack
  have hfirst (p : Point (n+1)) : T p 0=⟪a,W p⟫_ℝ := by
    change basisCoords B (W p) 0=⟪a,W p⟫_ℝ
    rw [basisCoords_first,hB]
  simp_rw [hfirst] at hpack
  have htest (z : ℝ) (hz : 0≤z) (hz1 : z≤2/5) :=
    spread_tangent_transfer H (fun p=>⟪a,W p⟫_ℝ) hG
      (pow_nonneg (by norm_num : (0:ℝ)≤1/2) (n+1)) hpack (htan z hz hz1) c
  have h0 := htest 0 (by norm_num) (by norm_num)
  have h1 := htest (1/5) (by norm_num) (by norm_num)
  have h2 := htest (2/5) (by norm_num) (by norm_num)
  apply spread_three_tangents _ h1 h2
  simpa using h0

/-- A single actual covariance coordinate map works for every subset,
unit vector and real center. Existence of the coordinates is proved, not
assumed as a hypothesis on the original finite acute set. -/
theorem exists_covariance_spread (hS : IsAcute (S : Set (Point (n+1))))
    (hfull : (interior (hull S)).Nonempty) :
    ∃ W : Point (n+1) ≃L[ℝ] Point (n+1),
      (∀ v : Point (n+1), directionalMoment (W '' differenceBody S) v=‖v‖^2) ∧
      (∀ v : Point (n+1), ∫ x, ⟪v,x⟫_ℝ ∂normalizedBody (W '' differenceBody S)=0) ∧
      ∀ H : Finset (Point (n+1)), H⊆S → ∀ a : Point (n+1), ‖a‖=1 → ∀ c : ℝ,
      let f := ((1/2:ℝ)^(n+1))*H.card
      max (max (f-1/2) (6*f/5-611/1000)) (7*f/5-373/500) ≤
      Real.sqrt 2*((1/2:ℝ)^(n+1))*(∑ p∈H,|⟪a,W p⟫_ℝ-c|) := by
  obtain ⟨W,hW⟩ := exists_whitening (D_compact (S:=S)) (D_positive_of_hull_interior hfull)
  refine ⟨W,hW,normalizedBody_mean_zero (imageD_symmetric W),?_⟩
  intro H hH a ha c
  exact first_moment_spread W hS hfull hW H hH ha c

end AcuteSets
