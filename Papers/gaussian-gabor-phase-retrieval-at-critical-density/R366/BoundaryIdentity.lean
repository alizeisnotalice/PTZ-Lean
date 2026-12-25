import R366.Defs

/-!
# R366: Boundary Identity Without Absolute Summability (Section 4)

Formalizes Lemma 4.1 (`abel`) and its three immediate consequences from Section 4 of R366:
* The Abel/heat-kernel damping factor `ρ_t(k) = exp(-4π² t |k|²)`
* Abstract `ε-η` proof of the boundary limit `lim_{t ↓ 0} ∑ ρ_t(k) c_k = 0` from the
  weighted heat-kernel Cauchy-Schwarz decomposition
* Consequence 1: For `c ∈ ℓ¹(ℤ²)`, `∑ c_k = 0`
* Consequence 2: No nonzero sequence satisfying the boundary identity can lie on a single ray
* Consequence 3: If after rotation `c_{j₀} > 0` and `c_k ≤ 0` for all `k ≠ j₀`, then the
  boundary identity implies absolute summability and exact dominance `|c_{j₀}| = ∑_{k ≠ j₀} |c_k|`
-/

namespace R366

open scoped BigOperators Topology
open Filter

/-- The Abel/Gaussian heat-kernel damping factor `ρ_t(k) = exp(-4π² t |k|²)`. -/
noncomputable def abelWeight (t : ℝ) (k : Z2) : ℝ :=
  Real.exp (-4 * Real.pi ^ 2 * t * z2NormSq k)

lemma abelWeight_pos (t : ℝ) (k : Z2) : 0 < abelWeight t k :=
  Real.exp_pos _

lemma abelWeight_le_one {t : ℝ} (ht : 0 ≤ t) (k : Z2) : abelWeight t k ≤ 1 := by
  unfold abelWeight
  exact Real.exp_le_one_iff.mpr (by
    have h1 : 0 ≤ 4 * Real.pi ^ 2 * t * z2NormSq k := by
      have := z2NormSq_nonneg k
      positivity
    linarith)

lemma abelWeight_anti {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) (k : Z2) :
    abelWeight t₂ k ≤ abelWeight t₁ k := by
  unfold abelWeight
  apply Real.exp_le_exp.mpr
  have hk := z2NormSq_nonneg k
  have hp : 0 ≤ 4 * Real.pi ^ 2 := by positivity
  have h1 : 4 * Real.pi ^ 2 * t₁ ≤ 4 * Real.pi ^ 2 * t₂ := mul_le_mul_of_nonneg_left h hp
  have h2 : 4 * Real.pi ^ 2 * t₁ * z2NormSq k ≤ 4 * Real.pi ^ 2 * t₂ * z2NormSq k :=
    mul_le_mul_of_nonneg_right h1 hk
  linarith

lemma tendsto_abelWeight_one (k : Z2) :
    Tendsto (fun t : ℝ => abelWeight t k) (𝓝[>] 0) (𝓝 1) := by
  have hcont : Continuous (fun t : ℝ => abelWeight t k) := by
    unfold abelWeight
    fun_prop
  have hval : abelWeight 0 k = 1 := by simp [abelWeight]
  exact (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).trans (by rw [hval])

/-- Predicate stating that `c : Z2 → ℂ` satisfies the Abel boundary identity (Lemma 4.1). -/
def SatisfiesBoundaryIdentity (c : Z2 → ℂ) : Prop :=
  (∀ t : ℝ, 0 < t → Summable (fun k : Z2 => (abelWeight t k : ℂ) * c k)) ∧
    Tendsto (fun t : ℝ => ∑' k : Z2, (abelWeight t k : ℂ) * c k) (𝓝[>] 0) (𝓝 0)

/-- The `ε-η` step at the end of the proof of Lemma 4.1 (`abel`):
    given the Cauchy-Schwarz split `|I(t)| ≤ a(η) * B + C_norm * b(η, t)` with `a(η) → 0`
    as `η ↓ 0` and `b(η, t) → 0` as `t ↓ 0` for each `η > 0`, deduce `lim_{t ↓ 0} I(t) = 0`. -/
theorem boundary_limit_of_split
    {I : ℝ → ℂ} {a : ℝ → ℝ} {b : ℝ → ℝ → ℝ} {B C_norm : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C_norm)
    (hsplit : ∀ η : ℝ, 0 < η → ∀ t : ℝ, 0 < t → t ≤ 1 →
      ‖I t‖ ≤ a η * B + C_norm * b η t)
    (ha : Tendsto a (𝓝[>] 0) (𝓝 0))
    (hb : ∀ η : ℝ, 0 < η → Tendsto (b η) (𝓝[>] 0) (𝓝 0)) :
    Tendsto I (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Pick η > 0 so that a η * B < ε / 2
  have hB1 : 0 < B + 1 := by linarith
  have ha_evt : ∀ᶠ η in 𝓝[>] (0 : ℝ), a η < (ε / 2) / (B + 1) :=
    ha.eventually (gt_mem_nhds (div_pos (half_pos hε) hB1))
  have hpos_evt : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
  rcases (ha_evt.and hpos_evt).exists with ⟨η, hη_a, hη_pos⟩
  have hterm1 : a η * B < ε / 2 := by
    by_cases hBz : B = 0
    · simp [hBz, half_pos hε]
    · have hBp : 0 < B := lt_of_le_of_ne hB (Ne.symm hBz)
      by_cases han : a η ≤ 0
      · nlinarith [half_pos hε]
      · push_neg at han
        calc a η * B < a η * (B + 1) := by nlinarith
          _ < ((ε / 2) / (B + 1)) * (B + 1) := mul_lt_mul_of_pos_right hη_a hB1
          _ = ε / 2 := div_mul_cancel₀ _ (ne_of_gt hB1)
  -- For this fixed η, pick t small so that C_norm * b η t < ε / 2 and t ≤ 1
  have hC1 : 0 < C_norm + 1 := by linarith
  have hb_evt : ∀ᶠ t in 𝓝[>] (0 : ℝ), b η t < (ε / 2) / (C_norm + 1) :=
    (hb η hη_pos).eventually (gt_mem_nhds (div_pos (half_pos hε) hC1))
  have ht_pos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have ht_le1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ 1 := by
    have : Set.Ioc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT one_pos
    filter_upwards [this] with t ht using ht.2
  filter_upwards [hb_evt, ht_pos, ht_le1] with t hbt ht0 ht1
  rw [dist_zero_right]
  have hterm2 : C_norm * b η t < ε / 2 := by
    by_cases hCz : C_norm = 0
    · simp [hCz, half_pos hε]
    · by_cases hbn : b η t ≤ 0
      · nlinarith [half_pos hε]
      · push_neg at hbn
        calc C_norm * b η t < C_norm * ((ε / 2) / (C_norm + 1)) := by
              exact mul_lt_mul_of_pos_left hbt (lt_of_le_of_ne hC (Ne.symm hCz))
          _ ≤ (C_norm + 1) * ((ε / 2) / (C_norm + 1)) := by
              have hdiv : 0 < (ε / 2) / (C_norm + 1) := div_pos (half_pos hε) hC1
              nlinarith
          _ = ε / 2 := mul_div_cancel₀ _ (ne_of_gt hC1)
  linarith [hsplit η hη_pos t ht0 ht1]

/-- Rotating a sequence by a constant phase preserves `SatisfiesBoundaryIdentity`. -/
lemma SatisfiesBoundaryIdentity.smul {c : Z2 → ℂ} (hc : SatisfiesBoundaryIdentity c) (ω : ℂ) :
    SatisfiesBoundaryIdentity (fun k => ω * c k) := by
  constructor
  · intro t ht
    have := (hc.1 t ht).mul_left ω
    refine this.congr fun k => ?_
    ring
  · have hlim := hc.2.const_mul ω
    rw [mul_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hmul : (fun k : Z2 => (abelWeight t k : ℂ) * (ω * c k)) =
        fun k : Z2 => ω * ((abelWeight t k : ℂ) * c k) := by ext k; ring
    rw [hmul, tsum_mul_left]

/-- **Consequence 1 of Lemma 4.1**: For an absolutely summable sequence satisfying the
    boundary identity, the sum of all coefficients is zero. -/
theorem tsum_eq_zero_of_boundary_of_summable {c : Z2 → ℂ}
    (habs : Summable (fun k : Z2 => ‖c k‖))
    (hbd : SatisfiesBoundaryIdentity c) :
    ∑' k : Z2, c k = 0 := by
  have htend : Tendsto (fun t : ℝ => ∑' k : Z2, (abelWeight t k : ℂ) * c k)
      (𝓝[>] 0) (𝓝 (∑' k : Z2, c k)) := by
    refine tendsto_tsum_of_dominated_convergence (f := fun t k => (abelWeight t k : ℂ) * c k)
      (g := c) (bound := fun k => ‖c k‖) habs ?_ ?_
    · intro k
      have h1 := (Complex.continuous_ofReal.continuousAt.tendsto.comp (tendsto_abelWeight_one k))
      have h2 := h1.mul_const (c k)
      simpa using h2
    · filter_upwards [self_mem_nhdsWithin] with t ht k
      have hw0 : 0 ≤ abelWeight t k := (abelWeight_pos t k).le
      have hw1 : abelWeight t k ≤ 1 := abelWeight_le_one ht.le k
      calc ‖(abelWeight t k : ℂ) * c k‖
          = |abelWeight t k| * ‖c k‖ := by simp [norm_mul, Complex.norm_real]
        _ = abelWeight t k * ‖c k‖ := by rw [abs_of_nonneg hw0]
        _ ≤ 1 * ‖c k‖ := mul_le_mul_of_nonneg_right hw1 (norm_nonneg _)
        _ = ‖c k‖ := one_mul _
  exact tendsto_nhds_unique htend hbd.2

/-- **Consequence 2 of Lemma 4.1**: No nonzero sequence satisfying the boundary identity
    can have all its entries lying on a single closed ray `{r * ω | r ≥ 0}`. -/
theorem no_nonzero_single_ray {c : Z2 → ℂ} {ω : ℂ} (hω : ω ≠ 0)
    (hray : ∀ k : Z2, ∃ r : ℝ, 0 ≤ r ∧ c k = (r : ℂ) * ω)
    (hbd : SatisfiesBoundaryIdentity c) :
    c = 0 := by
  by_contra hc
  have ⟨j₀, hj₀⟩ : ∃ j₀ : Z2, c j₀ ≠ 0 := by
    by_contra h; push_neg at h; exact hc (funext h)
  -- Rotate by ω⁻¹ so all entries are nonnegative real numbers
  have hbd' := hbd.smul ω⁻¹
  have hnonneg : ∀ k : Z2, ∃ r : ℝ, 0 ≤ r ∧ ω⁻¹ * c k = (r : ℂ) := by
    intro k
    rcases hray k with ⟨r, hr, hck⟩
    exact ⟨r, hr, by rw [hck]; field_simp [hω]⟩
  have hpos : ∃ r₀ : ℝ, 0 < r₀ ∧ ω⁻¹ * c j₀ = (r₀ : ℂ) := by
    rcases hnonneg j₀ with ⟨r₀, hr₀, heq⟩
    have hrne : r₀ ≠ 0 := by
      intro h0
      simp [h0] at heq
      rcases heq with h1 | h2
      · exact hω h1
      · exact hj₀ h2
    exact ⟨r₀, lt_of_le_of_ne hr₀ (Ne.symm hrne), heq⟩
  rcases hpos with ⟨r₀, hr₀, heqj₀⟩
  -- For every t > 0, Re(∑ ρ_t(k) ω⁻¹ c_k) ≥ ρ_t(j₀) r₀
  have hlower : ∀ t : ℝ, 0 < t →
      abelWeight t j₀ * r₀ ≤ (∑' k : Z2, (abelWeight t k : ℂ) * (ω⁻¹ * c k)).re := by
    intro t ht
    have hsum := hbd'.1 t ht
    have hre_sum : Summable (fun k : Z2 => ((abelWeight t k : ℂ) * (ω⁻¹ * c k)).re) :=
      Complex.reCLM.summable hsum
    have hre_eq : (∑' k : Z2, (abelWeight t k : ℂ) * (ω⁻¹ * c k)).re =
        ∑' k : Z2, ((abelWeight t k : ℂ) * (ω⁻¹ * c k)).re :=
      Complex.reCLM.map_tsum hsum
    rw [hre_eq]
    have hterm_nn : ∀ k : Z2, 0 ≤ ((abelWeight t k : ℂ) * (ω⁻¹ * c k)).re := by
      intro k
      rcases hnonneg k with ⟨r, hr, hck⟩
      rw [hck]
      simp [mul_nonneg (abelWeight_pos t k).le hr]
    have hle := hre_sum.le_tsum j₀ (fun k _ => hterm_nn k)
    have hval : ((abelWeight t j₀ : ℂ) * (ω⁻¹ * c j₀)).re = abelWeight t j₀ * r₀ := by
      rw [heqj₀]; simp
    linarith
  have hlim_lhs : Tendsto (fun t : ℝ => abelWeight t j₀ * r₀) (𝓝[>] 0) (𝓝 r₀) := by
    simpa using (tendsto_abelWeight_one j₀).mul_const r₀
  have hlim_rhs : Tendsto (fun t : ℝ => (∑' k : Z2, (abelWeight t k : ℂ) * (ω⁻¹ * c k)).re)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using Complex.continuous_re.continuousAt.tendsto.comp hbd'.2
  have hle_lim : r₀ ≤ 0 := le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (eventually_of_mem self_mem_nhdsWithin hlower)
  linarith

/-- **Consequence 3 of Lemma 4.1**: If `c j₀ > 0` (real) and `c k ≤ 0` (real) for all `k ≠ j₀`,
    and `c` satisfies the boundary identity, then `c` is absolutely summable and satisfies
    exact dominance `‖c j₀‖ = ∑'_{k ≠ j₀} ‖c k‖`. -/
theorem dominantAt_of_single_positive_of_boundary {c : Z2 → ℂ} {j₀ : Z2}
    (hj₀ : ∃ r₀ : ℝ, 0 < r₀ ∧ c j₀ = (r₀ : ℂ))
    (hother : ∀ k : Z2, k ≠ j₀ → ∃ r : ℝ, 0 ≤ r ∧ c k = (-(r : ℂ)))
    (hbd : SatisfiesBoundaryIdentity c) :
    DominantAt c j₀ := by
  classical
  rcases hj₀ with ⟨r₀, hr₀, hc₀⟩
  -- For every t > 0, the real series over k ≠ j₀ sums to ρ_t(j₀) r₀ - Re(S(t))
  have hsplit_t : ∀ t : ℝ, 0 < t →
      Summable (fun k : {k : Z2 // k ≠ j₀} => abelWeight t k * ‖c k‖) ∧
        ∑' k : {k : Z2 // k ≠ j₀}, abelWeight t k * ‖c k‖ =
          abelWeight t j₀ * r₀ - (∑' k : Z2, (abelWeight t k : ℂ) * c k).re := by
    intro t ht
    have hsum := hbd.1 t ht
    have hre_sum : Summable (fun k : Z2 => ((abelWeight t k : ℂ) * c k).re) :=
      Complex.reCLM.summable hsum
    have hre_eq : (∑' k : Z2, (abelWeight t k : ℂ) * c k).re =
        ∑' k : Z2, ((abelWeight t k : ℂ) * c k).re :=
      Complex.reCLM.map_tsum hsum
    rw [hre_eq, tsum_eq_add_tsum_ne hre_sum]
    have hval0 : ((abelWeight t j₀ : ℂ) * c j₀).re = abelWeight t j₀ * r₀ := by
      rw [hc₀]; simp
    have hterm : ∀ k : {k : Z2 // k ≠ j₀},
        ((abelWeight t k : ℂ) * c k).re = -(abelWeight t k * ‖c k‖) := by
      intro k
      rcases hother k.1 k.2 with ⟨r, hr, hck⟩
      rw [hck]
      have hnorm : ‖(-(r : ℂ))‖ = r := by
        simp [abs_of_nonneg hr]
      rw [hnorm]
      simp
    have hsub_sum : Summable (fun k : {k : Z2 // k ≠ j₀} =>
        ((abelWeight t k : ℂ) * c k).re) :=
      hre_sum.subtype _
    have hneg_sum : Summable (fun k : {k : Z2 // k ≠ j₀} => abelWeight t k * ‖c k‖) := by
      refine hsub_sum.neg.congr fun k => ?_
      rw [hterm k]; ring
    refine ⟨hneg_sum, ?_⟩
    have htsum_eq : ∑' k : {k : Z2 // k ≠ j₀}, ((abelWeight t k : ℂ) * c k).re =
        -(∑' k : {k : Z2 // k ≠ j₀}, abelWeight t k * ‖c k‖) := by
      rw [show (fun k : {k : Z2 // k ≠ j₀} => ((abelWeight t k : ℂ) * c k).re) =
          fun k : {k : Z2 // k ≠ j₀} => -(abelWeight t k * ‖c k‖) from funext hterm]
      exact tsum_neg
    linarith [hval0, htsum_eq]
  have hlim_rhs : Tendsto (fun t : ℝ =>
      abelWeight t j₀ * r₀ - (∑' k : Z2, (abelWeight t k : ℂ) * c k).re)
      (𝓝[>] 0) (𝓝 r₀) := by
    have h1 : Tendsto (fun t : ℝ => abelWeight t j₀ * r₀) (𝓝[>] 0) (𝓝 r₀) := by
      have h := (tendsto_abelWeight_one j₀).mul_const r₀; rwa [one_mul] at h
    have h2 : Tendsto (fun t : ℝ => (∑' k : Z2, (abelWeight t k : ℂ) * c k).re)
        (𝓝[>] 0) (𝓝 0) := by
      have h := Complex.continuous_re.continuousAt.tendsto.comp hbd.2
      rwa [Complex.zero_re] at h
    have h3 := h1.sub h2; rwa [sub_zero] at h3
  -- Bound every finite partial sum of ‖c k‖ (k ≠ j₀) by r₀
  have hfin_le : ∀ s : Finset {k : Z2 // k ≠ j₀}, ∑ k ∈ s, ‖c k‖ ≤ r₀ := by
    intro s
    have hlim_s : Tendsto (fun t : ℝ => ∑ k ∈ s, abelWeight t k * ‖c k‖)
        (𝓝[>] 0) (𝓝 (∑ k ∈ s, ‖c k‖)) :=
      tendsto_finset_sum s fun k _ => by
        have h := (tendsto_abelWeight_one k.1).mul_const ‖c k.1‖; rwa [one_mul] at h
    refine le_of_tendsto_of_tendsto hlim_s hlim_rhs ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ⟨hsum_t, heq_t⟩ := hsplit_t t ht
    have hle := hsum_t.sum_le_tsum s (fun k _ => mul_nonneg (abelWeight_pos t k).le (norm_nonneg _))
    linarith
  have hsummable : Summable (fun k : {k : Z2 // k ≠ j₀} => ‖c k‖) :=
    summable_of_sum_le (fun _ => norm_nonneg _) hfin_le
  refine ⟨hsummable, ?_⟩
  have hnorm0 : ‖c j₀‖ = r₀ := by rw [hc₀]; simp [abs_of_pos hr₀]
  rw [hnorm0]
  -- By dominated convergence, ∑_{k ≠ j₀} ρ_t(k) ‖c k‖ → ∑_{k ≠ j₀} ‖c k‖
  have hlim_lhs : Tendsto (fun t : ℝ => ∑' k : {k : Z2 // k ≠ j₀}, abelWeight t k * ‖c k‖)
      (𝓝[>] 0) (𝓝 (∑' k : {k : Z2 // k ≠ j₀}, ‖c k‖)) := by
    refine tendsto_tsum_of_dominated_convergence
      (f := fun (t : ℝ) (k : {k : Z2 // k ≠ j₀}) => abelWeight t k.1 * ‖c k.1‖)
      (g := fun (k : {k : Z2 // k ≠ j₀}) => ‖c k.1‖)
      (bound := fun (k : {k : Z2 // k ≠ j₀}) => ‖c k.1‖) hsummable ?_ ?_
    · intro k
      have hk := (tendsto_abelWeight_one k.1).mul_const ‖c k.1‖
      rwa [one_mul] at hk
    · filter_upwards [self_mem_nhdsWithin] with t ht k
      have hw0 : 0 ≤ abelWeight t k.1 := (abelWeight_pos t k.1).le
      have hw1 : abelWeight t k.1 ≤ 1 := abelWeight_le_one ht.le k.1
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hw0 (norm_nonneg _))]
      exact mul_le_of_le_one_left (norm_nonneg _) hw1
  have heq_evt : (fun t : ℝ => ∑' k : {k : Z2 // k ≠ j₀}, abelWeight t k.1 * ‖c k.1‖) =ᶠ[𝓝[>] 0]
      (fun t : ℝ => abelWeight t j₀ * r₀ - (∑' k : Z2, (abelWeight t k : ℂ) * c k).re) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hsplit_t t ht).2
  exact (tendsto_nhds_unique (hlim_lhs.congr' heq_evt) hlim_rhs).symm

end R366
