import AcuteSets.VarianceUpper

noncomputable section
namespace AcuteSets
open Set MeasureTheory
open scoped InnerProductSpace ENNReal Pointwise BigOperators
variable {n : ℕ} {S : Finset (Point (n+1))}

/-- Actual probability measure of the uniform vertex in the whitened
set (equal masses on the original distinct vertices). -/
def uniformVertexLaw (W : Point (n+1) ≃L[ℝ] Point (n+1)) (S : Finset (Point (n+1))) : Measure (Point (n+1)) :=
  ((S.card:ℝ≥0∞)⁻¹) • (∑ p∈S,Measure.dirac (W p))

theorem uniformVertexLaw_probability (W : Point (n+1) ≃L[ℝ] Point (n+1)) (S : Finset (Point (n+1)))
    (hS : 0<S.card) : IsProbabilityMeasure (uniformVertexLaw W S) := by
  refine ⟨?_⟩
  rw [uniformVertexLaw,Measure.smul_apply,smul_eq_mul,Measure.finset_sum_apply]
  simp only [measure_univ,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast hS.ne') (ENNReal.natCast_ne_top S.card)

theorem uniformVertex_integral (W : Point (n+1) ≃L[ℝ] Point (n+1)) (S : Finset (Point (n+1)))
    (g : Point (n+1)→ℝ) :
    (∫ x,g x ∂uniformVertexLaw W S)=(∑ p∈S,g (W p))/S.card := by
  have hi (p : Point (n+1)) : Integrable g (Measure.dirac (W p)) := integrable_dirac (by simp)
  rw [uniformVertexLaw,integral_smul_measure,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,
    integral_finset_sum_measure (fun p _=>hi p)]
  simp_rw [integral_dirac]
  rw [div_eq_mul_inv,mul_comm]

theorem uniformVertex_mean (W : Point (n+1) ≃L[ℝ] Point (n+1)) (S : Finset (Point (n+1))) (a : Point (n+1)) :
    (∫ x,⟪a,x⟫_ℝ ∂uniformVertexLaw W S)=vertexMean W S a := uniformVertex_integral W S _

theorem uniformVertex_variance (W : Point (n+1) ≃L[ℝ] Point (n+1)) (S : Finset (Point (n+1))) (a : Point (n+1)) :
    (∫ x,(⟪a,x⟫_ℝ-(∫ y,⟪a,y⟫_ℝ ∂uniformVertexLaw W S))^2 ∂uniformVertexLaw W S)=vertexVariance W S a := by
  rw [uniformVertex_mean,uniformVertex_integral]
  rfl

/-- Literal second assertion of Lemma 2.3 with the actual normalized
uniform probability measure P on the transformed vertices, not just a
finite expression named variance. -/
theorem uniform_vertex_variance_upper (W : Point (n+1) ≃L[ℝ] Point (n+1))
    (hS : IsAcute (S : Set (Point (n+1)))) (hfull : (interior (hull S)).Nonempty)
    (hW : ∀ v : Point (n+1),directionalMoment (W '' differenceBody S) v=‖v‖^2)
    {a : Point (n+1)} (ha : ‖a‖=1) :
    let ρ := ((1/2:ℝ)^(n+1))*S.card
    ρ*(∫ x,(⟪a,x⟫_ℝ-(∫ y,⟪a,y⟫_ℝ ∂uniformVertexLaw W S))^2 ∂uniformVertexLaw W S)≤4/ρ-ρ := by
  rw [uniformVertex_variance]
  exact vertex_variance_upper W hS hfull hW ha

/-- Both statements of the exact Lemma 2.3, simultaneously in one actual
whitening coordinate map, for every subset and unit direction and every
real center. -/
theorem exists_covariance_second_moments (hS : IsAcute (S : Set (Point (n+1))))
    (hfull : (interior (hull S)).Nonempty) :
    ∃ W : Point (n+1) ≃L[ℝ] Point (n+1),
      (∀ v : Point (n+1),directionalMoment (W '' differenceBody S) v=‖v‖^2) ∧
      (∀ v : Point (n+1),∫ x,⟪v,x⟫_ℝ ∂normalizedBody (W '' differenceBody S)=0) ∧
      IsProbabilityMeasure (uniformVertexLaw W S) ∧
      (∀ H : Finset (Point (n+1)), H⊆S→∀ a : Point (n+1),‖a‖=1→∀ c : ℝ,
        L2 (((1/2:ℝ)^(n+1))*H.card)≤((1/2:ℝ)^(n+1))*(∑ p∈H,(⟪a,W p⟫_ℝ-c)^2)) ∧
      (∀ a : Point (n+1),‖a‖=1→
        let ρ := ((1/2:ℝ)^(n+1))*S.card
        ρ*(∫ x,(⟪a,x⟫_ℝ-(∫ y,⟪a,y⟫_ℝ ∂uniformVertexLaw W S))^2 ∂uniformVertexLaw W S)≤4/ρ-ρ) := by
  obtain ⟨W,hW⟩ := exists_whitening (D_compact (S:=S)) (D_positive_of_hull_interior hfull)
  have hSpos : 0<S.card := by
    by_contra! h
    have he : S=∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    obtain ⟨x,hx⟩ := hfull
    have hx' := interior_subset hx
    simp [hull,he] at hx'
  exact ⟨W,hW,normalizedBody_mean_zero (imageD_symmetric W),uniformVertexLaw_probability W S hSpos,
    fun H hH a ha c=>subset_second_spread W hS hfull hW H hH ha c,
    fun a ha=>uniform_vertex_variance_upper W hS hfull hW ha⟩

/-- Literal interval-integral normalization of the published L₂(f),
including the endpoint f=1 where log² is integrated in Lebesgue sense. -/
theorem L2_literal {f : ℝ} (hf : f∈Icc (0:ℝ) 1) :
    L2 f=4*((1/2:ℝ)*(intervalIntegral (fun u : ℝ=>Real.log (1-u)^2) 0 f volume))-f := by
  unfold L2 laplaceQuantileSq
  rw [integral_div,intervalIntegral.integral_of_le hf.1,integral_Ioc_eq_integral_Ioo]
  ring

end AcuteSets
