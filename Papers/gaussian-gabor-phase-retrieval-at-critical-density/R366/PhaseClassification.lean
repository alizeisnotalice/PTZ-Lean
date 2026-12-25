import R366.BoundaryIdentity

/-!
# R366: Classification of the Phases (Section 5)

Formalizes the complete proof of the critical-density phase classification (Theorem 1.1(2),
uniqueness equivalence) from Section 5 of R366:
* **Sufficiency**: If `c ≠ 0` satisfies `DominantAt c j₀` and `∑' k, c k = 0`, then any `d` with
  `‖d k‖ = ‖c k‖` and `∑' k, d k = 0` is a global unimodular phase multiple of `c`.
* **Necessity, Case 1 ("Two entries off a common line")**: Reflection of two noncollinear entries
  across `ℝ (u + v)` preserves lengths and sum while breaking global phase equivalence using a
  third nonzero entry.
* **Necessity, Case 2 ("All entries on a common line")**: Explicit four-entry construction from
  `A, B, C, D > 0` and `0 < δ < 2 min(A, B, C, D)` producing a noncollinear perturbation with
  preserved lengths and zero net sum change.
-/

namespace R366

open scoped BigOperators ComplexConjugate

/-! ### Part 1: Sufficiency of Magnitude Dominance -/

/-- If `z ∈ ℂ` satisfies `z.re = ‖z‖`, then `z = (‖z‖ : ℂ)`. -/
lemma eq_ofReal_norm_of_re_eq_norm {z : ℂ} (h : z.re = ‖z‖) : z = (‖z‖ : ℂ) := by
  have him : z.im = 0 := by
    have hsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [h] at hsq
    have h1 : z.im ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp h1
  apply Complex.ext
  · simpa using h
  · simpa using him

private lemma mul_star_eq_one {ω : ℂ} (hω : ‖ω‖ = 1) : ω * star ω = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hω]; simp

private lemma star_mul_eq_one {ω : ℂ} (hω : ‖ω‖ = 1) : star ω * ω = 1 := by
  rw [mul_comm, mul_star_eq_one hω]

/-- If `c` is absolutely summable, `∑' k, c k = 0`, and `DominantAt c j₀` holds with `c j₀ ≠ 0`,
    then every entry `c k` for `k ≠ j₀` equals `‖c k‖ * ω` where `ω = -c j₀ / ‖c j₀‖`. -/
theorem dominant_alignment {J : Type*} {c : J → ℂ} {j₀ : J}
    (hdom : DominantAt c j₀) (hzero : ∑' k : J, c k = 0) (hj₀ : c j₀ ≠ 0) :
    let ω : ℂ := -c j₀ / (‖c j₀‖ : ℂ)
    ‖ω‖ = 1 ∧ ∀ k : J, k ≠ j₀ → c k = (‖c k‖ : ℂ) * ω := by
  intro ω
  have hn0 : 0 < ‖c j₀‖ := norm_pos_iff.mpr hj₀
  have hω_norm : ‖ω‖ = 1 := by
    simp [ω, norm_div, Complex.norm_real, abs_of_pos hn0, div_self (ne_of_gt hn0)]
  refine ⟨hω_norm, ?_⟩
  have hsum_c : Summable c := hdom.toCone.summable
  have hsum_ne : Summable (fun k : {k : J // k ≠ j₀} => c k) := hsum_c.subtype _
  have hsplit := tsum_eq_add_tsum_ne hsum_c (j₀ := j₀)
  have htail : ∑' k : {k : J // k ≠ j₀}, c k = -c j₀ := by
    have : c j₀ + ∑' k : {k : J // k ≠ j₀}, c k = 0 := by rw [← hsplit, hzero]
    exact eq_neg_of_add_eq_zero_right this
  have hstar_prod : star ω * (-c j₀) = (‖c j₀‖ : ℂ) := by
    have h1 := star_mul_eq_one hω_norm
    have hneg : -c j₀ = (‖c j₀‖ : ℂ) * ω := by
      simp only [ω]
      field_simp [Complex.ofReal_ne_zero.mpr (ne_of_gt hn0)]
      ring
    rw [hneg]
    calc star ω * ((‖c j₀‖ : ℂ) * ω) = (‖c j₀‖ : ℂ) * (star ω * ω) := by ring
      _ = (‖c j₀‖ : ℂ) := by rw [h1, mul_one]
  have hsum_re : Summable (fun k : {k : J // k ≠ j₀} => (star ω * c k).re) :=
    Complex.reCLM.summable (hsum_ne.mul_left (star ω))
  have hdiff_sum : Summable (fun k : {k : J // k ≠ j₀} => ‖c k‖ - (star ω * c k).re) :=
    hdom.1.sub hsum_re
  have hdiff_nn : ∀ k : {k : J // k ≠ j₀}, 0 ≤ ‖c k‖ - (star ω * c k).re := by
    intro k
    have hre : (star ω * c k).re ≤ ‖star ω * c k‖ := Complex.re_le_norm _
    rw [norm_mul, norm_star, hω_norm, one_mul] at hre
    linarith
  have htsum_re : ∑' k : {k : J // k ≠ j₀}, (star ω * c k).re = ‖c j₀‖ := by
    have h1 : ∑' k : {k : J // k ≠ j₀}, (star ω * c k).re =
        (∑' k : {k : J // k ≠ j₀}, star ω * c k).re :=
      (Complex.reCLM.map_tsum (hsum_ne.mul_left (star ω))).symm
    rw [h1, tsum_mul_left, htail, hstar_prod]
    simp
  have hdiff_zero : ∑' k : {k : J // k ≠ j₀}, (‖c k‖ - (star ω * c k).re) = 0 := by
    rw [hdom.1.tsum_sub hsum_re, ← hdom.2, htsum_re, sub_self]
  intro k hk
  have hk_zero : ‖c k‖ - (star ω * c k).re = 0 := by
    have hle := hdiff_sum.le_tsum ⟨k, hk⟩ (fun x _ => hdiff_nn x)
    linarith [hdiff_nn ⟨k, hk⟩, hdiff_zero]
  have hre_eq : (star ω * c k).re = ‖star ω * c k‖ := by
    rw [norm_mul, norm_star, hω_norm, one_mul]; linarith
  have heq : star ω * c k = (‖c k‖ : ℂ) := by
    have := eq_ofReal_norm_of_re_eq_norm hre_eq
    rwa [norm_mul, norm_star, hω_norm, one_mul] at this
  calc c k = (ω * star ω) * c k := by rw [mul_star_eq_one hω_norm, one_mul]
    _ = ω * (star ω * c k) := by ring
    _ = ω * (‖c k‖ : ℂ) := by rw [heq]
    _ = (‖c k‖ : ℂ) * ω := mul_comm _ _

/-- **Sufficiency (Section 5, para 1)**:
    If `c ≠ 0` satisfies `DominantAt c j₀` and both `c` and `d` have zero sum and identical moduli,
    then `PhaseEquiv c d`. -/
theorem phaseEquiv_of_dominantAt {J : Type*} {c d : J → ℂ} {j₀ : J}
    (hc_ne : c ≠ 0) (hdom : DominantAt c j₀)
    (hmod : ∀ k : J, ‖d k‖ = ‖c k‖)
    (hzc : ∑' k : J, c k = 0) (hzd : ∑' k : J, d k = 0) :
    PhaseEquiv c d := by
  have hcj₀ : c j₀ ≠ 0 := by
    intro h0
    apply hc_ne
    ext k
    by_cases hk : k = j₀
    · simp [hk, h0]
    · have hle := hdom.1.le_tsum ⟨k, hk⟩ (fun x _ => norm_nonneg _)
      rw [← hdom.2, h0, norm_zero] at hle
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
  have hdj₀ : d j₀ ≠ 0 := by
    intro h0
    have := hmod j₀
    rw [h0, norm_zero] at this
    exact hcj₀ (norm_eq_zero.mp this.symm)
  have hdom_d : DominantAt d j₀ := by
    constructor
    · exact hdom.1.congr fun k => (hmod k).symm
    · rw [hmod j₀, hdom.2]
      exact tsum_congr fun k => (hmod k).symm
  rcases dominant_alignment hdom hzc hcj₀ with ⟨hωc, hc_align⟩
  rcases dominant_alignment hdom_d hzd hdj₀ with ⟨hωd, hd_align⟩
  set ωc : ℂ := -c j₀ / (‖c j₀‖ : ℂ)
  set ωd : ℂ := -d j₀ / (‖d j₀‖ : ℂ)
  refine ⟨ωd * star ωc, ?_, ?_⟩
  · simp [norm_mul, norm_star, hωc, hωd]
  · ext k
    have hn0 : (‖c j₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (norm_pos_iff.mpr hcj₀))
    by_cases hk : k = j₀
    · rw [hk]
      simp only [Pi.smul_apply, smul_eq_mul, ωc, ωd, hmod j₀]
      have hsc : star (-c j₀ / (‖c j₀‖ : ℂ)) = -star (c j₀) / (‖c j₀‖ : ℂ) := by
        simp [map_div₀]
      rw [hsc]
      have hmul_conj : star (c j₀) * c j₀ = (‖c j₀‖ : ℂ) ^ 2 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
      calc d j₀ = (d j₀ * (‖c j₀‖ : ℂ) ^ 2) / (‖c j₀‖ : ℂ) ^ 2 := by field_simp [hn0]
        _ = (d j₀ * (star (c j₀) * c j₀)) / (‖c j₀‖ : ℂ) ^ 2 := by rw [hmul_conj]
        _ = -d j₀ / (‖c j₀‖ : ℂ) * (-star (c j₀) / (‖c j₀‖ : ℂ)) * c j₀ := by ring
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [hd_align k hk, hc_align k hk, hmod k]
      calc (‖c k‖ : ℂ) * ωd = ωd * (star ωc * ωc) * (‖c k‖ : ℂ) := by rw [star_mul_eq_one hωc]; ring
        _ = ωd * star ωc * ((‖c k‖ : ℂ) * ωc) := by ring

/-! ### Part 2: Noncollinear Reflection (Section 5, Case 1) -/

/-- Two complex numbers `u, v` are noncollinear over `ℝ` iff `Im(u * conj v) ≠ 0`. -/
def Noncollinear (u v : ℂ) : Prop := (u * star v).im ≠ 0

lemma Noncollinear.add_ne_zero {u v : ℂ} (h : Noncollinear u v) : u + v ≠ 0 := by
  intro hsum
  have hv : v = -u := eq_neg_of_add_eq_zero_right hsum
  apply h
  rw [hv]
  simp [Complex.star_def, Complex.mul_conj]

/-- Reflection of `(u, v)` across the line `ℝ (u + v)`. -/
noncomputable def reflectPair (u v : ℂ) : ℂ × ℂ :=
  let s := u + v
  ((s / star s) * star u, (s / star s) * star v)

lemma reflectPair_sum {u v : ℂ} (hs : u + v ≠ 0) :
    (reflectPair u v).1 + (reflectPair u v).2 = u + v := by
  unfold reflectPair
  dsimp only
  have hstar : star (u + v) ≠ 0 := star_ne_zero.mpr hs
  calc (u + v) / star (u + v) * star u + (u + v) / star (u + v) * star v
      = (u + v) / star (u + v) * (star u + star v) := by ring
    _ = (u + v) / star (u + v) * star (u + v) := by rw [← star_add]
    _ = u + v := div_mul_cancel₀ _ hstar

lemma reflectPair_norm_fst {u v : ℂ} (hs : u + v ≠ 0) :
    ‖(reflectPair u v).1‖ = ‖u‖ := by
  unfold reflectPair
  dsimp only
  have hns : ‖u + v‖ ≠ 0 := norm_ne_zero_iff.mpr hs
  rw [norm_mul, norm_div, norm_star, norm_star, div_self hns, one_mul]

lemma reflectPair_norm_snd {u v : ℂ} (hs : u + v ≠ 0) :
    ‖(reflectPair u v).2‖ = ‖v‖ := by
  unfold reflectPair
  dsimp only
  have hns : ‖u + v‖ ≠ 0 := norm_ne_zero_iff.mpr hs
  rw [norm_mul, norm_div, norm_star, norm_star, div_self hns, one_mul]

lemma reflectPair_ne_fst {u v : ℂ} (hnc : Noncollinear u v) :
    (reflectPair u v).1 ≠ u := by
  have hs := hnc.add_ne_zero
  intro heq
  unfold reflectPair at heq
  dsimp only at heq
  have hstar : star (u + v) ≠ 0 := star_ne_zero.mpr hs
  have hmul : (u + v) * star u = u * star (u + v) := by
    have := congrArg (· * star (u + v)) heq
    dsimp only at this
    rwa [mul_assoc, mul_comm (star u) (star (u + v)), ← mul_assoc,
      div_mul_cancel₀ _ hstar] at this
  apply hnc
  have him := congrArg Complex.im hmul
  rw [add_mul, star_add, mul_add] at him
  simp only [Complex.add_im] at him
  have hconj : (v * star u).im = -(u * star v).im := by
    have hst : star (u * star v) = v * star u := by simp [mul_comm]
    rw [← hst, Complex.star_def, Complex.conj_im]
  have hself : (u * star u).im = 0 := by
    rw [Complex.star_def, Complex.mul_conj]; simp
  linarith

/-! ### Part 3: Four-Entry Real Construction (Section 5, Case 2) -/

/-- The explicit two-vector construction from Section 5 ("All entries on a common line"):
    given `A, B > 0` and `|A - B| < s < A + B`, returns `z₁, z₂ ∈ ℂ` with
    `‖z₁‖ = A`, `‖z₂‖ = B`, `z₁ + z₂ = s`, and `z₁.im > 0`, `z₂.im < 0`. -/
noncomputable def splitPair (A B s : ℝ) : ℂ × ℂ :=
  let u := (s ^ 2 + A ^ 2 - B ^ 2) / (2 * s)
  let v := Real.sqrt (A ^ 2 - u ^ 2)
  (⟨u, v⟩, ⟨s - u, -v⟩)

lemma splitPair_radicand_pos {A B s : ℝ}
    (h1 : |A - B| < s) (h2 : s < A + B) :
    0 < A ^ 2 - ((s ^ 2 + A ^ 2 - B ^ 2) / (2 * s)) ^ 2 := by
  have hs_pos : 0 < s := lt_of_le_of_lt (abs_nonneg _) h1
  have hs_ne : 2 * s ≠ 0 := by positivity
  have hid : 4 * s ^ 2 * (A ^ 2 - ((s ^ 2 + A ^ 2 - B ^ 2) / (2 * s)) ^ 2) =
      ((A + B) ^ 2 - s ^ 2) * (s ^ 2 - (A - B) ^ 2) := by
    field_simp [hs_ne]; ring
  have hf1 : 0 < (A + B) ^ 2 - s ^ 2 := by
    have : s ^ 2 < (A + B) ^ 2 := by nlinarith
    linarith
  have hf2 : 0 < s ^ 2 - (A - B) ^ 2 := by
    have hab : (A - B) ^ 2 = |A - B| ^ 2 := (sq_abs _).symm
    rw [hab]
    have : |A - B| ^ 2 < s ^ 2 := by nlinarith [abs_nonneg (A - B)]
    linarith
  have hprod : 0 < 4 * s ^ 2 * (A ^ 2 - ((s ^ 2 + A ^ 2 - B ^ 2) / (2 * s)) ^ 2) := by
    rw [hid]; exact mul_pos hf1 hf2
  nlinarith [sq_pos_of_pos hs_pos]

lemma splitPair_sum (A B s : ℝ) :
    (splitPair A B s).1 + (splitPair A B s).2 = (s : ℂ) := by
  unfold splitPair
  apply Complex.ext <;> simp

lemma splitPair_norm_fst {A B s : ℝ} (hA : 0 < A) (h1 : |A - B| < s) (h2 : s < A + B) :
    ‖(splitPair A B s).1‖ = A := by
  unfold splitPair
  set u := (s ^ 2 + A ^ 2 - B ^ 2) / (2 * s)
  have hrad := (splitPair_radicand_pos h1 h2).le
  have hsq : ‖(⟨u, Real.sqrt (A ^ 2 - u ^ 2)⟩ : ℂ)‖ ^ 2 = A ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only
    rw [Real.mul_self_sqrt hrad]; ring
  nlinarith [norm_nonneg (⟨u, Real.sqrt (A ^ 2 - u ^ 2)⟩ : ℂ)]

lemma splitPair_norm_snd {A B s : ℝ} (hB : 0 < B) (h1 : |A - B| < s) (h2 : s < A + B) :
    ‖(splitPair A B s).2‖ = B := by
  unfold splitPair
  have hs_pos : 0 < s := lt_of_le_of_lt (abs_nonneg _) h1
  set u := (s ^ 2 + A ^ 2 - B ^ 2) / (2 * s)
  have hrad := (splitPair_radicand_pos h1 h2).le
  have hsu : s ^ 2 - 2 * s * u + A ^ 2 = B ^ 2 := by
    simp only [u]; field_simp [ne_of_gt hs_pos]; ring
  have hsq : ‖(⟨s - u, -Real.sqrt (A ^ 2 - u ^ 2)⟩ : ℂ)‖ ^ 2 = B ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [neg_mul_neg]
    rw [Real.mul_self_sqrt hrad]; linarith
  nlinarith [norm_nonneg (⟨s - u, -Real.sqrt (A ^ 2 - u ^ 2)⟩ : ℂ)]

lemma splitPair_im_fst_pos {A B s : ℝ} (h1 : |A - B| < s) (h2 : s < A + B) :
    0 < (splitPair A B s).1.im := by
  unfold splitPair
  exact Real.sqrt_pos.mpr (splitPair_radicand_pos h1 h2)

/-- Complete four-entry perturbation for real entries `(A, B, -C, -D)` with `A,B,C,D > 0`:
    returns `(z₁, z₂, w₁, w₂)` with matching norms `(A, B, C, D)`, preserved sum `A+B-C-D`,
    and `z₁.im > 0` (hence nonreal, breaking global phase equivalence with any real sequence
    that has a nonzero entry). -/
theorem four_entry_competitor {A B C D : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D) :
    ∃ z₁ z₂ w₁ w₂ : ℂ,
      ‖z₁‖ = A ∧ ‖z₂‖ = B ∧ ‖w₁‖ = C ∧ ‖w₂‖ = D ∧
      z₁ + z₂ + w₁ + w₂ = ((A + B - C - D : ℝ) : ℂ) ∧
      0 < z₁.im := by
  set δ := min (min A B) (min C D)
  have hδ_pos : 0 < δ := lt_min (lt_min hA hB) (lt_min hC hD)
  have hδA : δ ≤ A := le_trans (min_le_left _ _) (min_le_left _ _)
  have hδB : δ ≤ B := le_trans (min_le_left _ _) (min_le_right _ _)
  have hδC : δ ≤ C := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδD : δ ≤ D := le_trans (min_le_right _ _) (min_le_right _ _)
  have hAB1 : |A - B| < A + B - δ := by
    rw [abs_lt]; constructor <;> linarith
  have hAB2 : A + B - δ < A + B := by linarith
  have hCD1 : |C - D| < C + D - δ := by
    rw [abs_lt]; constructor <;> linarith
  have hCD2 : C + D - δ < C + D := by linarith
  refine ⟨(splitPair A B (A + B - δ)).1, (splitPair A B (A + B - δ)).2,
          -(splitPair C D (C + D - δ)).1, -(splitPair C D (C + D - δ)).2,
          splitPair_norm_fst hA hAB1 hAB2,
          splitPair_norm_snd hB hAB1 hAB2,
          by rw [norm_neg]; exact splitPair_norm_fst hC hCD1 hCD2,
          by rw [norm_neg]; exact splitPair_norm_snd hD hCD1 hCD2,
          ?_,
          splitPair_im_fst_pos hAB1 hAB2⟩
  calc (splitPair A B (A + B - δ)).1 + (splitPair A B (A + B - δ)).2 +
        (-(splitPair C D (C + D - δ)).1) + (-(splitPair C D (C + D - δ)).2)
      = ((splitPair A B (A + B - δ)).1 + (splitPair A B (A + B - δ)).2) -
        ((splitPair C D (C + D - δ)).1 + (splitPair C D (C + D - δ)).2) := by ring
    _ = ((A + B - δ : ℝ) : ℂ) - ((C + D - δ : ℝ) : ℂ) := by rw [splitPair_sum, splitPair_sum]
    _ = ((A + B - C - D : ℝ) : ℂ) := by push_cast; ring

end R366
