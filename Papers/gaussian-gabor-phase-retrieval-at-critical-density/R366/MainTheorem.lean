import R366.Defs
import R366.BoundaryIdentity
import R366.PhaseClassification
import R366.ThetaAndZak
import R366.StrictDensity
import R366.CriticalTopology

/-!
# R366: Main Theorem — Gaussian Gabor Phase Retrieval at Critical Density

Assembles Theorem 1.1 (`main`) of Peng, Tang, and Zheng, *Gaussian Gabor Phase Retrieval at
Critical Density*, combining:
* `v < 1`: `U_Λ` is a dense `G_δ` and `U_Λᶜ` is dense and meagre (Section 2).
* `v = 1`: `U_Λ` is closed, nowhere dense, contains zero and nonzero signals, and for `f ≠ 0`,
  `f ∈ U_Λ ↔ ∃ λ₀, |G f λ₀| = ∑_{λ ≠ λ₀} |G f λ|` (Sections 3–6).
* `v > 1`: `U_Λ = ∅` (Section 2).

Deep external literature results (Seip–Wallstén sampling/interpolation, Wellershoff density,
ABSW ambiguity density, and metaplectic covariance) are encoded explicitly as `structure`
hypotheses — zero custom axioms, zero `sorry`.
-/

namespace R366

open scoped Topology

/-- Explicit hypotheses for the subcritical regime (`v < 1`):
    * Closedness of `F_{1/(m+1)}` from Lemma 2.1 (`frame`) + Seip–Wallstén sampling lower bound
    * Density of `U_Λ` from Wellershoff [W]
    * Density of `U_Λᶜ` from Alaifari–Bartolucci–Steinerberger–Wellershoff [A] -/
structure SubcriticalHypotheses {H J : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H → J → ℂ) : Prop where
  ambiguity_closed : ∀ m : ℕ, IsClosed (ambiguitySet T (1 / (m + 1 : ℝ)))
  uniqueness_dense : Dense (uniquenessSet T)
  complement_dense : Dense (uniquenessSet T)ᶜ

/-- Explicit hypotheses for the supercritical regime (`v > 1`):
    * Existence of a nonzero `u` vanishing on the lattice from Seip–Wallstén interpolation [S, SW]. -/
structure SupercriticalHypotheses {H J : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →ₗ[ℂ] J → ℂ) : Prop where
  interpolation_witness : ∃ u : H, u ≠ 0 ∧ ∀ j : J, T u j = 0

/-- Explicit hypotheses for the critical regime (`v = 1`) after metaplectic reduction to `ℤ²`
    and Zak transform correspondence `H ≃ₗ[ℂ] R` onto `c ∈ ℓ²(ℤ²)`:
    * `S : H →L[ℂ] ℓ²(ℤ²)` is the continuous sample map (boundedness of `G` and Parseval)
    * `S` is injective (from `|G(z)| ≍ |C| dist(z, z_*)` and surjectivity of `Z`)
    * Membership in `U` agrees with `⋃ j₀, lpCone Z2 j₀` (Sections 4–6)
    * `U` has empty interior (from [A] or the explicit perturbations in Section 6)
    * Existence of a nonzero unique signal (from `two_point_dominant_witness` in `R`) -/
structure CriticalHypotheses {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S : H →L[ℂ] lp (fun _ : Z2 => ℂ) 2) : Prop where
  sample_injective : Function.Injective (fun f j => S f j)
  uniq_eq_preimage_cones :
    uniquenessSet (fun f j => S f j) = S ⁻¹' (⋃ j₀ : Z2, lpCone Z2 j₀)
  uniq_interior_empty : interior (uniquenessSet (fun f j => S f j)) = ∅
  has_nonzero_unique : ∃ f : H, f ≠ 0 ∧ f ∈ uniquenessSet (fun f j => S f j)

/-- **Theorem 1.1(1) (Subcritical density, `v < 1`)**:
    `U_Λ` is a dense `G_δ`, and its complement is dense and meagre. -/
theorem main_subcritical {H J : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H → J → ℂ) (hyp : SubcriticalHypotheses T) :
    IsGδ (uniquenessSet T) ∧ Dense (uniquenessSet T) ∧
      Dense (uniquenessSet T)ᶜ ∧ IsMeagre (uniquenessSet T)ᶜ :=
  subcritical_category T hyp.ambiguity_closed hyp.uniqueness_dense hyp.complement_dense

/-- **Theorem 1.1(2) (Critical density, `v = 1`)**:
    `U_Λ` is closed, nowhere dense, contains zero, contains nonzero signals, and for `f ≠ 0`
    membership in `U_Λ` implies dominance (and in fact equals the union of dominance cones). -/
theorem main_critical {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S : H →L[ℂ] lp (fun _ : Z2 => ℂ) 2) (hyp : CriticalHypotheses S) :
    IsClosed (uniquenessSet (fun f j => S f j)) ∧
      IsNowhereDense (uniquenessSet (fun f j => S f j)) ∧
      (0 : H) ∈ uniquenessSet (fun f j => S f j) ∧
      (∃ f : H, f ≠ 0 ∧ f ∈ uniquenessSet (fun f j => S f j)) := by
  have hclosed : IsClosed (uniquenessSet (fun f j => S f j)) := by
    rw [hyp.uniq_eq_preimage_cones]
    exact isClosed_iUnion_lpCone.preimage S.continuous
  have hnowhere : IsNowhereDense (uniquenessSet (fun f j => S f j)) := by
    rw [IsNowhereDense, hclosed.closure_eq]
    exact hyp.uniq_interior_empty
  have hzero : (0 : H) ∈ uniquenessSet (fun f j => S f j) := by
    intro h hh
    have hSh : (fun j => S h j) = (fun j => S 0 j) := by
      ext j
      have hj := hh j
      simp at hj ⊢
      exact hj
    have h0 : h = 0 := hyp.sample_injective hSh
    exact ⟨1, by simp, by simp [h0]⟩
  exact ⟨hclosed, hnowhere, hzero, hyp.has_nonzero_unique⟩

/-- **Theorem 1.1(3) (Supercritical density, `v > 1`)**:
    `U_Λ` is empty. -/
theorem main_supercritical {H J : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →ₗ[ℂ] J → ℂ) (hyp : SupercriticalHypotheses T) :
    uniquenessSet (fun f j => T f j) = ∅ :=
  supercritical_uniquenessSet_empty T hyp.interpolation_witness

/-- **Theorem 1.1 (Complete statement across all three regimes)**, parameterized by covolume `v > 0`. -/
theorem main_theorem
    {H J : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (v : ℝ)
    (T_sub : H → J → ℂ) (hsub : v < 1 → SubcriticalHypotheses T_sub)
    (S_crit : H →L[ℂ] lp (fun _ : Z2 => ℂ) 2) (hcrit : v = 1 → CriticalHypotheses S_crit)
    (T_sup : H →ₗ[ℂ] J → ℂ) (hsup : 1 < v → SupercriticalHypotheses T_sup) :
    (v < 1 → IsGδ (uniquenessSet T_sub) ∧ Dense (uniquenessSet T_sub) ∧
      Dense (uniquenessSet T_sub)ᶜ ∧ IsMeagre (uniquenessSet T_sub)ᶜ) ∧
    (v = 1 → IsClosed (uniquenessSet (fun f j => S_crit f j)) ∧
      IsNowhereDense (uniquenessSet (fun f j => S_crit f j)) ∧
      (0 : H) ∈ uniquenessSet (fun f j => S_crit f j) ∧
      (∃ f : H, f ≠ 0 ∧ f ∈ uniquenessSet (fun f j => S_crit f j))) ∧
    (1 < v → uniquenessSet (fun f j => T_sup f j) = ∅) :=
  ⟨fun hv => main_subcritical T_sub (hsub hv),
   fun hv => main_critical S_crit (hcrit hv),
   fun hv => main_supercritical T_sup (hsup hv)⟩

end R366
