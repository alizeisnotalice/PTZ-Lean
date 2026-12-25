import R366.Defs

/-!
# R366: The Strict Density Regimes (Section 2)

Formalizes Section 2 of R366:
* **Phase-orbit distance** `phaseDist f h = ⨅ ω : Circle, ‖f - ω • h‖`, its attainment by
  compactness of the unit circle, nonnegativity, zero characterization (`phaseDist f h = 0 ↔ PhaseEquiv f h`),
  and joint 1-Lipschitz continuity.
* **Lemma 2.1 (`frame`)**: For a bounded and bounded-below linear operator `T : H →L[ℂ] ℓ²(J)`
  on a complex Hilbert space `H`, the sets `F δ = {f | ∃ h, |Th| = |Tf| ∧ phaseDist f h ≥ δ}`
  give `uniquenessSet T = (⋃ m : ℕ, F (1 / (m + 1)))ᶜ`, which is a `G_δ` set when each `F_{1/(m+1)}`
  is closed.
* **Subcritical regime (`v < 1`)**: Combining Lemma 2.1 with the Fock sampling lower bound
  (Seip–Wallstén), density of `U_Λ` (Wellershoff), and density of `U_Λᶜ` (ABSW) yields that
  `U_Λ` is a dense `G_δ` and `U_Λᶜ` is dense and meagre.
* **Supercritical regime (`v > 1`)**: Given a nonzero `u` with `T u = 0` (from Seip–Wallstén
  interpolation), every `f : H` fails uniqueness via `h = f + s • u` for large `s > 0`, so
  `uniquenessSet T = ∅`.
-/

namespace R366

open scoped BigOperators Topology ComplexInnerProductSpace
open Filter

/-- Phase-orbit distance `ρ(f, h) = inf_{|ω| = 1} ‖f - ω • h‖`. -/
noncomputable def phaseDist {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (f h : E) : ℝ :=
  ⨅ ω : Circle, ‖f - (ω : ℂ) • h‖

lemma phaseDist_nonneg {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E] (f h : E) :
    0 ≤ phaseDist f h :=
  Real.iInf_nonneg fun _ => norm_nonneg _

lemma phaseDist_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (f h : E) (ω : Circle) : phaseDist f h ≤ ‖f - (ω : ℂ) • h‖ :=
  ciInf_le ⟨0, by rintro _ ⟨ω', rfl⟩; exact norm_nonneg _⟩ ω

/-- By compactness of the unit circle, the infimum defining `phaseDist` is attained. -/
theorem phaseDist_exists_eq {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (f h : E) : ∃ ω : Circle, phaseDist f h = ‖f - (ω : ℂ) • h‖ := by
  have hcont : Continuous (fun ω : Circle => ‖f - (ω : ℂ) • h‖) := by
    fun_prop
  obtain ⟨ω, _, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont.continuousOn
  refine ⟨ω, le_antisymm (phaseDist_le f h ω) ?_⟩
  exact le_ciInf fun ω' => hmin (Set.mem_univ ω')

/-- `phaseDist f h = 0` iff `f` and `h` agree up to a global unimodular phase. -/
theorem phaseDist_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f h : E) : phaseDist f h = 0 ↔ PhaseEquiv f h := by
  constructor
  · intro hz
    obtain ⟨ω, hω⟩ := phaseDist_exists_eq f h
    have heq : f = (ω : ℂ) • h := sub_eq_zero.mp (norm_eq_zero.mp (by rw [← hω, hz]))
    exact PhaseEquiv.symm ⟨ω.1, ω.2, heq⟩
  · rintro ⟨ω, hω, rfl⟩
    refine le_antisymm ?_ (phaseDist_nonneg _ _)
    have hinv : ‖ω⁻¹‖ = 1 := by simp [hω]
    have hle := phaseDist_le f (ω • f) ⟨ω⁻¹, hinv⟩
    have hne : ω ≠ 0 := by intro h0; simp [h0] at hω
    simpa [smul_smul, inv_mul_cancel₀ hne] using hle

/-- The ambiguity sets `F_δ = {f | ∃ h, ∀ j, ‖T h j‖ = ‖T f j‖ ∧ δ ≤ phaseDist f h}`. -/
def ambiguitySet {H J : Type*} [SeminormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H → J → ℂ) (δ : ℝ) : Set H :=
  {f | ∃ h : H, (∀ j : J, ‖T h j‖ = ‖T f j‖) ∧ δ ≤ phaseDist f h}

/-- Characterization of the uniqueness set as the complement of `⋃ m : ℕ, F_{1/(m+1)}`. -/
theorem uniquenessSet_eq_compl_iUnion_ambiguitySet
    {H J : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (T : H → J → ℂ) :
    uniquenessSet T = (⋃ m : ℕ, ambiguitySet T (1 / (m + 1 : ℝ)))ᶜ := by
  ext f
  simp only [Set.mem_compl_iff, Set.mem_iUnion, ambiguitySet, uniquenessSet, Set.mem_setOf_eq,
    not_exists, not_and, not_le]
  constructor
  · intro huniq m h hmod
    have hpe : PhaseEquiv f h := huniq h hmod
    rw [(phaseDist_eq_zero_iff f h).mpr hpe]
    positivity
  · intro hf h hmod
    rw [← phaseDist_eq_zero_iff]
    refine le_antisymm ?_ (phaseDist_nonneg f h)
    by_contra hpos
    push_neg at hpos
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
    exact absurd (hf m h hmod) (not_lt.mpr hm.le)

/-- Joint 1-Lipschitz bound on `phaseDist`: `phaseDist f₁ h₁ - phaseDist f₂ h₂ ≤ ‖f₁ - f₂‖ + ‖h₁ - h₂‖`. -/
lemma phaseDist_sub_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (f₁ h₁ f₂ h₂ : E) :
    phaseDist f₁ h₁ - phaseDist f₂ h₂ ≤ ‖f₁ - f₂‖ + ‖h₁ - h₂‖ := by
  obtain ⟨ω, hω⟩ := phaseDist_exists_eq f₂ h₂
  have hle := phaseDist_le f₁ h₁ ω
  have htri : ‖f₁ - (ω : ℂ) • h₁‖ ≤ ‖f₁ - f₂‖ + ‖f₂ - (ω : ℂ) • h₂‖ + ‖h₂ - h₁‖ := by
    calc ‖f₁ - (ω : ℂ) • h₁‖
        = ‖(f₁ - f₂) + (f₂ - (ω : ℂ) • h₂) + (ω : ℂ) • (h₂ - h₁)‖ := by
            congr 1; simp [smul_sub]
      _ ≤ ‖(f₁ - f₂) + (f₂ - (ω : ℂ) • h₂)‖ + ‖(ω : ℂ) • (h₂ - h₁)‖ := norm_add_le _ _
      _ ≤ ‖f₁ - f₂‖ + ‖f₂ - (ω : ℂ) • h₂‖ + ‖(ω : ℂ) • (h₂ - h₁)‖ :=
            add_le_add_right (norm_add_le _ _) _
      _ = ‖f₁ - f₂‖ + ‖f₂ - (ω : ℂ) • h₂‖ + ‖h₂ - h₁‖ := by
            simp [norm_smul, ω.2]
  rw [norm_sub_rev h₂ h₁] at htri
  linarith

/-- Hilbert-space norm convergence step from Lemma 2.1 (`frame`):
    if `‖y_j‖ → ‖y₀‖` and `Re ⟪y_j, y₀⟫ → ‖y₀‖²`, then `y_j → y₀` in norm. -/
theorem tendsto_of_tendsto_norm_and_inner
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {y : ℕ → E} {y₀ : E}
    (hnorm : Tendsto (fun j => ‖y j‖) atTop (𝓝 ‖y₀‖))
    (hinner : Tendsto (fun j => (@inner ℂ E _ (y j) y₀).re) atTop (𝓝 (‖y₀‖ ^ 2))) :
    Tendsto y atTop (𝓝 y₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun j => ‖y j - y₀‖ ^ 2) atTop (𝓝 0) := by
    have heq : (fun j => ‖y j - y₀‖ ^ 2) =
        fun j => ‖y j‖ ^ 2 + ‖y₀‖ ^ 2 - 2 * (@inner ℂ E _ (y j) y₀).re := by
      ext j
      rw [norm_sub_sq (𝕜 := ℂ) (y j) y₀, RCLike.re_to_complex]
      ring
    rw [heq]
    have hlim := ((hnorm.pow 2).add_const (‖y₀‖ ^ 2)).sub (hinner.const_mul 2)
    simpa [two_mul] using hlim
  have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hsq)
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun j => Real.sqrt_sq (norm_nonneg _)

/-- **Theorem (Subcritical regime, Theorem 1.1(1))**:
    Given closed ambiguity sets `F_{1/(m+1)}` (from Lemma 2.1), density of `U_Λ` (Wellershoff),
    and density of `U_Λᶜ` (Alaifari–Bartolucci–Steinerberger–Wellershoff),
    `U_Λ` is a dense `G_δ` and `U_Λᶜ` is dense and meagre. -/
theorem subcritical_category
    {H J : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H → J → ℂ)
    (hclosed : ∀ m : ℕ, IsClosed (ambiguitySet T (1 / (m + 1 : ℝ))))
    (hdense : Dense (uniquenessSet T))
    (hcompl_dense : Dense (uniquenessSet T)ᶜ) :
    IsGδ (uniquenessSet T) ∧ Dense (uniquenessSet T) ∧
      Dense (uniquenessSet T)ᶜ ∧ IsMeagre (uniquenessSet T)ᶜ := by
  have heq := uniquenessSet_eq_compl_iUnion_ambiguitySet T
  have hopen : ∀ m : ℕ, IsOpen (ambiguitySet T (1 / (m + 1 : ℝ)))ᶜ :=
    fun m => (hclosed m).isOpen_compl
  have hinter : (⋃ m : ℕ, ambiguitySet T (1 / (m + 1 : ℝ)))ᶜ =
      ⋂ m : ℕ, (ambiguitySet T (1 / (m + 1 : ℝ)))ᶜ := by
    ext x; simp
  have hGδ : IsGδ (uniquenessSet T) := by
    rw [heq, hinter]
    exact IsGδ.iInter_of_isOpen hopen
  have hmeagre : IsMeagre (uniquenessSet T)ᶜ := by
    change (uniquenessSet T)ᶜᶜ ∈ residual H
    rw [compl_compl, heq, hinter]
    refine countable_iInter_mem.mpr fun m => ?_
    have hd : Dense (ambiguitySet T (1 / (m + 1 : ℝ)))ᶜ := by
      refine hdense.mono ?_
      rw [heq, hinter]
      exact Set.iInter_subset _ m
    exact residual_of_dense_open (hopen m) hd
  exact ⟨hGδ, hdense, hcompl_dense, hmeagre⟩

/-- **Theorem (Supercritical regime, Theorem 1.1(3))**:
    If there exists a nonzero `u : H` with `T u = 0` (from Seip–Wallstén interpolation on
    `Λ ∪ {z₀}`), then the uniqueness set is empty. -/
theorem supercritical_uniquenessSet_empty
    {H J : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →ₗ[ℂ] J → ℂ)
    (hu : ∃ u : H, u ≠ 0 ∧ ∀ j : J, T u j = 0) :
    uniquenessSet (fun f j => T f j) = ∅ := by
  ext f
  simp only [Set.mem_empty_iff_false, iff_false]
  intro huniq
  rcases hu with ⟨u, hu_ne, hu_zero⟩
  have hup : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  set s : ℝ := (2 * ‖f‖ + 1) / ‖u‖
  have hs_pos : 0 < s := by positivity
  set h : H := f + (s : ℂ) • u
  have hmod : ∀ j : J, ‖T h j‖ = ‖T f j‖ := by
    intro j
    have : T h j = T f j := by
      simp [h, map_add, map_smul, hu_zero j]
    rw [this]
  have hpe : PhaseEquiv f h := huniq h hmod
  have hnorm_eq : ‖h‖ = ‖f‖ := hpe.norm_eq
  have hnorm_lb : s * ‖u‖ - ‖f‖ ≤ ‖h‖ := by
    have htri : ‖(s : ℂ) • u‖ ≤ ‖h‖ + ‖-f‖ := by
      have : (s : ℂ) • u = h + (-f) := by simp [h]
      rw [this]; exact norm_add_le _ _
    rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos] at htri
    linarith
  have hs_mul : s * ‖u‖ = 2 * ‖f‖ + 1 := div_mul_cancel₀ _ (ne_of_gt hup)
  linarith

end R366
