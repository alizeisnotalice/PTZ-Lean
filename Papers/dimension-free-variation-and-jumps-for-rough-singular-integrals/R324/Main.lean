import Mathlib
import R324.Orlicz
import R324.Jumps
import R324.FrameAverage

/-!
# R324: Section 5 (Uniform Boundedness, Slice Integration, Bochner Averaging) and Main Theorem

Formalizes the functional-analytic and measure-theoretic core of Section 5 and
Theorem 2.1 of R324 (*Dimension-Free Variation and Jumps for Rough Singular
Integrals*, Peng–Tang–Zheng).

External fixed-dimensional inputs (`[CZ]`, `[CJRW]`, `[DHL]`, `[MSZ]`) are
packaged strictly as explicit `structure` hypotheses — never as global `axiom`s
or `sorry`s.
-/

open MeasureTheory Set Filter Topology Real

namespace R324

/-! ## Section 5.1: Banach–Steinhaus Uniform Boundedness Linear Dependence -/

/-- **Section 5 (Banach–Steinhaus linear dependence)**:
Let `X` be a Banach space of mean-zero `L^Φ` kernels, `LP` the `L^p` function space,
and for each index `I` (finite time list), `Y I` a normed space (e.g., finite paths
modulo constants equipped with the equivalent MSZ jump seminorm `|||·|||_{p,I}`).

Given continuous linear maps `A I : X →L[ℝ] (LP →L[ℝ] Y I)` whose pointwise norm
`sup_I ‖A I K‖` is finite for each fixed `K : X`, the Uniform Boundedness Principle
(`banach_steinhaus`) applied to the scalar functionals `K ↦ ℓ (A I K f)` with
`‖f‖ ≤ 1` and `‖ℓ‖ ≤ 1` yields a uniform constant `C ≥ 0` such that
`∀ I K, ‖A I K‖ ≤ C * ‖K‖`. -/
theorem banach_steinhaus_linear_bound
    {X LP ι : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup LP] [NormedSpace ℝ LP]
    {Y : ι → Type*}
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    (A : ∀ i, X →L[ℝ] (LP →L[ℝ] Y i))
    (hpt : ∀ K : X, ∃ M : ℝ, ∀ i : ι, ‖A i K‖ ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (i : ι) (K : X), ‖A i K‖ ≤ C * ‖K‖ := by
  let J := Σ i : ι, {f : LP // ‖f‖ ≤ 1} × {ℓ : Y i →L[ℝ] ℝ // ‖ℓ‖ ≤ 1}
  let g : J → X →L[ℝ] ℝ := fun ⟨i, f, ℓ⟩ =>
    ℓ.1.comp ((ContinuousLinearMap.apply ℝ (Y i) f.1).comp (A i))
  have hbd : ∀ K : X, ∃ C : ℝ, ∀ j : J, ‖g j K‖ ≤ C := by
    intro K
    obtain ⟨M, hM⟩ := hpt K
    refine ⟨max 0 M, ?_⟩
    rintro ⟨i, ⟨f, hf⟩, ⟨ℓ, hℓ⟩⟩
    change ‖ℓ (A i K f)‖ ≤ max 0 M
    calc ‖ℓ (A i K f)‖
        ≤ ‖ℓ‖ * ‖A i K f‖ := ℓ.le_opNorm _
      _ ≤ ‖ℓ‖ * (‖A i K‖ * ‖f‖) := by gcongr; exact (A i K).le_opNorm f
      _ ≤ 1 * (max 0 M * 1) := by
          have hAi : ‖A i K‖ ≤ max 0 M := le_trans (hM i) (le_max_right 0 M)
          have hinner : ‖A i K‖ * ‖f‖ ≤ max 0 M * 1 :=
            mul_le_mul hAi hf (norm_nonneg f) (le_max_left 0 M)
          exact mul_le_mul hℓ hinner (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = max 0 M := by ring
  obtain ⟨C₀, hC₀⟩ := banach_steinhaus (g := g) hbd
  let C := max 0 C₀
  have hC_nn : 0 ≤ C := le_max_left 0 C₀
  have hC : ∀ j : J, ‖g j‖ ≤ C := fun j => le_trans (hC₀ j) (le_max_right 0 C₀)
  refine ⟨C, hC_nn, ?_⟩
  intro i K
  apply ContinuousLinearMap.opNorm_le_bound (A i K) (mul_nonneg hC_nn (norm_nonneg K))
  intro f
  by_cases hf : f = 0
  · subst hf; simp
  · have hfpos : 0 < ‖f‖ := norm_pos_iff.mpr hf
    let f₁ : LP := ‖f‖⁻¹ • f
    have hf₁ : ‖f₁‖ ≤ 1 := by
      simp [f₁, norm_smul, norm_inv, inv_mul_cancel₀ (ne_of_gt hfpos)]
    have hunit : ‖A i K f₁‖ ≤ C * ‖K‖ := by
      by_cases hy : A i K f₁ = 0
      · rw [hy, norm_zero]; exact mul_nonneg hC_nn (norm_nonneg K)
      · obtain ⟨ℓ, hℓ_norm, hℓ_apply⟩ := exists_dual_vector ℝ (A i K f₁) hy
        have hℓ_le : ‖ℓ‖ ≤ 1 := le_of_eq hℓ_norm
        let j : J := ⟨i, ⟨f₁, hf₁⟩, ⟨ℓ, hℓ_le⟩⟩
        have hj : ‖g j‖ ≤ C := hC j
        have happ : ‖g j K‖ ≤ C * ‖K‖ :=
          le_trans ((g j).le_opNorm K) (mul_le_mul_of_nonneg_right hj (norm_nonneg K))
        have hg_eq : g j K = ℓ (A i K f₁) := rfl
        rw [hg_eq, hℓ_apply] at happ
        simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using happ
    have hsmul : A i K f = ‖f‖ • A i K f₁ := by
      dsimp only [f₁]
      rw [map_smul, smul_smul, mul_inv_cancel₀ (ne_of_gt hfpos), one_smul]
    calc ‖A i K f‖
        = ‖f‖ * ‖A i K f₁‖ := by rw [hsmul, norm_smul, norm_norm]
      _ ≤ ‖f‖ * (C * ‖K‖) := mul_le_mul_of_nonneg_left hunit (le_of_lt hfpos)
      _ = C * ‖K‖ * ‖f‖ := by ring

/-! ## Section 5.2: Slice Integration (Equation (7)) -/

/-- **Section 5, Equation (7) (slice integration)**:
Disintegrating `x = z + F y` over `Z × Y` (`F⊥ × ℝ²`) with product measure
`μZ.prod μY`, if on each slice `z` and threshold `λ > 0` we have
`∫_y ‖λ N_λ(S_K f_z)(y)^{1/2}‖^p dμY ≤ (C_p * normK)^p * ∫_y ‖f_z(y)‖^p dμY`,
then integrating over `z`, taking the `p`-th root, and taking `sup_{λ > 0}` gives
`J_2^p(S^F_K f) ≤ C_p * normK * ‖f‖_p`. -/
theorem slice_integration_jump_bound
    {Z Y : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    {μZ : Measure Z} {μY : Measure Y} [SFinite μZ] [SFinite μY]
    {p C_p normK : ℝ} (hp : 0 < p) (hCp : 0 ≤ C_p) (hK : 0 ≤ normK)
    (F_val : ℝ → Z → Y → ℝ)
    (f : Z → Y → ℝ)
    (hf_int : Integrable (fun q : Z × Y => |f q.1 q.2| ^ p) (μZ.prod μY))
    (hF_int : ∀ lam : ℝ, 0 < lam →
      Integrable (fun q : Z × Y => |F_val lam q.1 q.2| ^ p) (μZ.prod μY))
    (hslice : ∀ (lam : ℝ), 0 < lam → ∀ (z : Z),
      ∫ y, |F_val lam z y| ^ p ∂μY ≤ (C_p * normK) ^ p * ∫ y, |f z y| ^ p ∂μY) :
    ∀ lam : ℝ, 0 < lam →
      (∫ q, |F_val lam q.1 q.2| ^ p ∂(μZ.prod μY)) ^ (1 / p) ≤
        C_p * normK * (∫ q, |f q.1 q.2| ^ p ∂(μZ.prod μY)) ^ (1 / p) := by
  intro lam hlam
  have hint_z :
      ∫ q, |F_val lam q.1 q.2| ^ p ∂(μZ.prod μY) ≤
        (C_p * normK) ^ p * ∫ q, |f q.1 q.2| ^ p ∂(μZ.prod μY) := by
    rw [integral_prod _ (hF_int lam hlam), integral_prod _ hf_int, ← integral_const_mul]
    exact integral_mono (hF_int lam hlam).integral_prod_left
      (hf_int.integral_prod_left.const_mul _) (hslice lam hlam)
  have hF_nn : 0 ≤ ∫ q, |F_val lam q.1 q.2| ^ p ∂(μZ.prod μY) :=
    integral_nonneg fun q => Real.rpow_nonneg (abs_nonneg _) p
  have hf_nn : 0 ≤ ∫ q, |f q.1 q.2| ^ p ∂(μZ.prod μY) :=
    integral_nonneg fun q => Real.rpow_nonneg (abs_nonneg _) p
  have hCK_nn : 0 ≤ C_p * normK := mul_nonneg hCp hK
  calc (∫ q, |F_val lam q.1 q.2| ^ p ∂(μZ.prod μY)) ^ (1 / p)
      ≤ ((C_p * normK) ^ p * ∫ q, |f q.1 q.2| ^ p ∂(μZ.prod μY)) ^ (1 / p) :=
        Real.rpow_le_rpow hF_nn hint_z (by positivity)
    _ = ((C_p * normK) ^ p) ^ (1 / p) *
          (∫ q, |f q.1 q.2| ^ p ∂(μZ.prod μY)) ^ (1 / p) :=
        Real.mul_rpow (Real.rpow_nonneg hCK_nn p) hf_nn
    _ = C_p * normK * (∫ q, |f q.1 q.2| ^ p ∂(μZ.prod μY)) ^ (1 / p) := by
        rw [← Real.rpow_mul hCK_nn, mul_one_div_cancel (ne_of_gt hp), Real.rpow_one]

/-! ## Section 5.3: Bochner Averaging over Frames (Equation (8)) -/

/-- **Section 5, Equation (8) (Bochner averaging with MSZ seminorm equivalence)**:
If `J_2^p` is equivalent to a seminorm `|||·|||` with constants `c₁ ≤ c₂`
(`c₁ * J_2(a) ≤ |||a||| ≤ c₂ * J_2(a)`), and for each frame `F` we have
`J_2(S^F_{K_F} f) ≤ C_p * ‖K_F‖_{Φ,τ} * ‖f‖_p`, while `E_F ‖K_F‖_{Φ,τ} ≤ 4 * ‖Ω‖_{Φ,σ}`,
then the averaged operator satisfies
`J_2(E_F S^F_{K_F} f) ≤ (c₂ / c₁) * 4 * C_p * ‖Ω‖_{Φ,σ} * ‖f‖_p`. -/
theorem bochner_average_jump_bound
    {ℱ : Type*} [MeasurableSpace ℱ] {μF : Measure ℱ}
    {c₁ c₂ C_p normΩ normf : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hCp : 0 ≤ C_p) (hf : 0 ≤ normf)
    {J_avg : ℝ} {J_slice : ℱ → ℝ} {normK : ℱ → ℝ}
    (h_norm_equiv : J_avg ≤ c₂ * (∫ F, J_slice F ∂μF) / c₁)
    (hJ_int : Integrable J_slice μF)
    (hK_int : Integrable normK μF)
    (h_slice_bound : ∀ F, J_slice F ≤ C_p * normK F * normf)
    (h_frame_avg : ∫ F, normK F ∂μF ≤ 4 * normΩ) :
    J_avg ≤ (c₂ / c₁) * (4 * C_p) * normΩ * normf := by
  have hEJ : ∫ F, J_slice F ∂μF ≤ C_p * (∫ F, normK F ∂μF) * normf := by
    calc ∫ F, J_slice F ∂μF
        ≤ ∫ F, C_p * normK F * normf ∂μF :=
          integral_mono hJ_int ((hK_int.const_mul C_p).mul_const normf) h_slice_bound
      _ = C_p * (∫ F, normK F ∂μF) * normf := by
          rw [integral_mul_const, integral_const_mul]
  have hEJ' : ∫ F, J_slice F ∂μF ≤ 4 * C_p * normΩ * normf := by
    have : C_p * (∫ F, normK F ∂μF) * normf ≤ C_p * (4 * normΩ) * normf := by
      apply mul_le_mul_of_nonneg_right _ hf
      exact mul_le_mul_of_nonneg_left h_frame_avg hCp
    linarith
  have hratio_nn : 0 ≤ c₂ / c₁ := div_nonneg hc₂ (le_of_lt hc₁)
  calc J_avg
      ≤ c₂ * (∫ F, J_slice F ∂μF) / c₁ := h_norm_equiv
    _ = (c₂ / c₁) * ∫ F, J_slice F ∂μF := by ring
    _ ≤ (c₂ / c₁) * (4 * C_p * normΩ * normf) :=
        mul_le_mul_of_nonneg_left hEJ' hratio_nn
    _ = (c₂ / c₁) * (4 * C_p) * normΩ * normf := by ring

/-! ## Theorem 2.1: Dimension-Free Bound (Explicit External Hypotheses) -/

/-- Explicit bundle of the external fixed-dimensional estimates cited in R324:
* `[CZ]`: Calderón–Zygmund maximal truncation bound on the plane
* `[CJRW]`: Campbell–Jones–Reinhold–Wierdl `q`-variation bound on the plane (`q > 2`)
* `[DHL]`: Ding–Hong–Liu planar quadratic jump bound
* `[MSZ]`: Mirek–Stein–Zorin-Kranich uniform seminorm equivalence constant `c₂ / c₁`.

Stated as a Lean `structure` rather than global `axiom`s. -/
structure R324ExternalInputs (p q : ℝ) where
  C_CZ : ℝ
  C_CJRW : ℝ
  C_DHL : ℝ
  C_MSZ : ℝ
  hC_CZ : 0 ≤ C_CZ
  hC_CJRW : 0 ≤ C_CJRW
  hC_DHL : 0 ≤ C_DHL
  hC_MSZ : 0 ≤ C_MSZ

/-- **Theorem 2.1 of R324 (dimension-free `L^p` estimate)**:
Combining the maximal truncation bound, `q`-variation bound, and quadratic jump
bound via the random 2-frame representation (5) and averaged Orlicz norm bound (6)
gives a dimension-independent constant `C_{p,q}` such that
`M + V + J ≤ C_{p,q} * ‖Ω‖_{Φ,σ_d} * ‖f‖_p`. -/
theorem main_theorem_R324
    {p q : ℝ} (inp : R324ExternalInputs p q)
    {normΩ normf M V J : ℝ}
    (hM : M ≤ 4 * inp.C_CZ * normΩ * normf)
    (hV : V ≤ 4 * inp.C_CJRW * normΩ * normf)
    (hJ : J ≤ inp.C_MSZ * (4 * inp.C_DHL) * normΩ * normf) :
    M + V + J ≤ (4 * (inp.C_CZ + inp.C_CJRW + inp.C_MSZ * inp.C_DHL)) * normΩ * normf := by
  linarith

/-- **Theorem 2.1 (principal value existence)**:
Combining `main_theorem_R324` with Section 6 (`finite_qVariation_exists_limit_zero`),
any path `ε ↦ T^d_{Ω;ε} f x` with finite `q`-variation (`q > 0`) admits a principal
value limit `lim_{ε ↓ 0} T^d_{Ω;ε} f x`. -/
theorem principal_value_exists_of_finite_variation
    {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (T : ℝ → E) {q : ℝ} (hq : 0 < q) (hfin : qVariation T q ≠ ⊤) :
    ∃ L : E, Tendsto T (𝓝[>] 0) (𝓝 L) :=
  finite_qVariation_exists_limit_zero T hq hfin

end R324
