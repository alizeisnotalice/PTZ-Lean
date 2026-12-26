import AcuteSets.ExteriorDensity

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric
open scoped InnerProductSpace ENNReal
variable {n m : ℕ} {S : Finset (Point (n+1))}

/-- Positivity of every unit-normal support threshold is forced by the
actual centered interior ball, not an additional geometric premise. -/
theorem halfspace_threshold_positive (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) {r : ℝ} (hr : 0<r) (hball : ball (0:Point (n+1)) r⊆halfspaceBody N b) :
    ∀ i,0<b i := by
  intro i
  have hx : (r/2) • N i∈ball (0:Point (n+1)) r := by
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),hN i,mul_one]
    linarith
  have hh := hball hx i
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hN i,one_pow,mul_one] at hh
  linarith

/-- Actual surface-normalized second-coordinate body, complete literal
numbered Lemma 4.2: mean one radius, all truncated moments and survival
bounds, genuine interior-distance density, genuine exterior-distance
density bounded by exp on the whole exterior. The area normalization
and positive thresholds, axes and radii are all constructed. -/
theorem exists_area_normalized_radius_literal (W : Point (n+1) ≃L[ℝ] Point (n+1))
    (hfull : (interior (hull S)).Nonempty) :
    ∃ r : ℝ,0<r ∧ ∃ m : ℕ,∃ N : Fin (m+1)→Point (n+1),∃ b : Fin (m+1)→ℝ,
      ∃ B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1)),
      ∃ hn : ∀ i,(positiveCoeffs N i).Nonempty,
      (∀ i,‖N i‖=1) ∧ (∀ i,B i 0=N i) ∧ (∀ i,0<b i) ∧ Function.Injective (fun i=>(N i,b i)) ∧
      secondBody W r S=halfspaceBody N b ∧ 0<volume.real (halfspaceBody N b) ∧
      facetArea N b B=volume.real (halfspaceBody N b) ∧
      IsProbabilityMeasure (radiusLaw N b hn B) ∧
      (∫ t,t ∂radiusLaw N b hn B)=1 ∧
      (∀ v,0≤v→1-Real.exp (-v)≤(∫ t,min t v ∂radiusLaw N b hn B) ∧
        1-v≤tailProb (radiusLaw N b hn B) v) ∧
      Measure.map (fun x=>infDist x (frontier (secondBody W r S))) (normalizedBody (secondBody W r S))=
        volume.withDensity (radiusTailDensity (radiusLaw N b hn B)) ∧
      ∃ g : ℝ→ℝ≥0∞,Measurable g ∧ exteriorDistanceLaw (secondBody W r S)=volume.withDensity g ∧
        g≤ᵐ[(volume : Measure ℝ)] expExteriorDensity := by
  obtain ⟨r,hr,m,N,b,B,hN,hB,hp,hC,hpos,hA⟩ := exists_area_normalized_secondBody (S:=S) W hfull
  have hc : IsCompact (halfspaceBody N b) := hC ▸ secondBody_compact W r
  obtain ⟨e,he,hball⟩ := secondBody_center_ball W hr hfull
  rw [hC] at hball
  have hb := halfspace_threshold_positive N b hN he hball
  have hne : (halfspaceBody N b).Nonempty := ⟨0,hball (mem_ball_self he)⟩
  have hn (i : Fin (m+1)) := positiveCoeffs_nonempty N b hN hc hne i
  obtain ⟨hmean,hmom⟩ := actual_radius_estimates N b hN hc hpos hp hn B hB hA
  refine ⟨r,hr,m,N,b,B,hn,hN,hB,hb,hp,hC,hpos,hA,radiusLaw_probability N b hc hpos hn B hA,hmean,hmom,?_,?_⟩
  · rw [hC]
    exact actual_interior_distance_density N b hN hc hpos hp hn B hB hA
  · rw [hC]
    exact actual_exterior_distance_density N b hN hc hb hpos hp B hB hA

end AcuteSets
