import Mathlib
import R369.Basic

/-!
# R369: Section 2 — The Cost of Balancing Two Families

Formalizes Section 2 of Peng–Tang–Zheng:
- Balancing identity: for `P, Q > 0`,
  `inf_{s > 0} max(s * P, Q / s) = inf_{s > 0} (s * P + Q / s) / 2 = √(P * Q)`,
  attained at `s = √(Q / P)`.
- Completion-of-square identity for each index:
  `(1/2) * (t * u + r² * v / t) - r * √(u * v) = (1/2) * (√(t * u) - r * √(v / t))²`.
- Pointwise infimum over `t > 0` equals `r * √(u * v)` in all four zero/nonzero cases.
- Finite-sum infimum interchange over the positive orthant `ι → (0, ∞)`.
- Box bound (2.1): if `P(t) ≤ M` and `Q(t) ≤ M`, then
  `r_n² * ‖ψ_n‖² / M ≤ t_n ≤ M / ‖φ_n‖²`.
- Weak duality `∑ n, r_n * √(u_n * v_n) ≤ B` (unconditional).
- Lemma 2.1 (`dual`): `B = max_{u ∈ U, v ∈ V} ∑ n, r_n * √(u_n * v_n)` given a
  `SionMinimax` hypothesis encoding Sion's minimax theorem [S].
-/

noncomputable section

namespace R369

open scoped BigOperators RealInnerProductSpace

/-! ### Scalar Balancing Identity -/

/-- For any `s > 0` and `P, Q ≥ 0`, `√(P * Q) ≤ (s * P + Q / s) / 2`. -/
lemma sqrt_mul_le_balanced_am {s P Q : ℝ} (hs : 0 < s) (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    Real.sqrt (P * Q) ≤ (s * P + Q / s) / 2 := by
  have h1 : 0 ≤ s * P := mul_nonneg hs.le hP
  have h2 : 0 ≤ Q / s := div_nonneg hQ hs.le
  have hsq : (Real.sqrt (s * P) - Real.sqrt (Q / s)) ^ 2 ≥ 0 := sq_nonneg _
  have hprod : Real.sqrt (s * P) * Real.sqrt (Q / s) = Real.sqrt (P * Q) := by
    rw [← Real.sqrt_mul h1]
    congr 1
    field_simp
    ring
  nlinarith [Real.sq_sqrt h1, Real.sq_sqrt h2]

/-- For any `s > 0` and `P, Q ≥ 0`, `(s * P + Q / s) / 2 ≤ max (s * P) (Q / s)`. -/
lemma balanced_am_le_max {s P Q : ℝ} :
    (s * P + Q / s) / 2 ≤ max (s * P) (Q / s) := by
  linarith [le_max_left (s * P) (Q / s), le_max_right (s * P) (Q / s)]

/-- For `P, Q > 0`, at `s* = √(Q / P) > 0`, both `max (s* * P) (Q / s*)` and
`(s* * P + Q / s*) / 2` equal `√(P * Q)`. -/
theorem balanced_attained_at_sqrt_ratio {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    let s := Real.sqrt (Q / P)
    0 < s ∧ s * P = Real.sqrt (P * Q) ∧ Q / s = Real.sqrt (P * Q) ∧
      max (s * P) (Q / s) = Real.sqrt (P * Q) ∧
      (s * P + Q / s) / 2 = Real.sqrt (P * Q) := by
  set s := Real.sqrt (Q / P) with hs_def
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos hQ hP)
  have h1 : s * P = Real.sqrt (P * Q) := by
    rw [hs_def]
    calc
      Real.sqrt (Q / P) * P = Real.sqrt (Q / P) * Real.sqrt (P ^ 2) := by
        rw [Real.sqrt_sq hP.le]
      _ = Real.sqrt (Q / P * P ^ 2) := (Real.sqrt_mul (div_pos hQ hP).le _).symm
      _ = Real.sqrt (P * Q) := by
        congr 1
        field_simp
        ring
  have h2 : Q / s = Real.sqrt (P * Q) := by
    rw [div_eq_iff hs_pos.ne', hs_def, ← Real.sqrt_mul (mul_pos hP hQ).le]
    have : P * Q * (Q / P) = Q ^ 2 := by field_simp; ring
    rw [this, Real.sqrt_sq hQ.le]
  refine ⟨hs_pos, h1, h2, ?_, ?_⟩
  · rw [h1, h2, max_self]
  · rw [h1, h2]; ring

/-- Section 2 balancing identity:
`inf_{s > 0} max(s * P, Q / s) = √(P * Q)` for `P, Q > 0`. -/
theorem sInf_max_balanced {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    sInf {y : ℝ | ∃ s : ℝ, 0 < s ∧ y = max (s * P) (Q / s)} = Real.sqrt (P * Q) := by
  have hatt := balanced_attained_at_sqrt_ratio hP hQ
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨Real.sqrt (P * Q), fun _ ⟨s, hs, hy⟩ => by
      rw [hy]
      exact le_trans (sqrt_mul_le_balanced_am hs hP.le hQ.le) balanced_am_le_max⟩
      ⟨Real.sqrt (Q / P), hatt.1, hatt.2.2.2.1.symm⟩
  · refine le_csInf ⟨_, Real.sqrt (Q / P), hatt.1, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    exact le_trans (sqrt_mul_le_balanced_am hs hP.le hQ.le) balanced_am_le_max

/-- Section 2 arithmetic-mean balancing identity:
`inf_{s > 0} (s * P + Q / s) / 2 = √(P * Q)` for `P, Q > 0`. -/
theorem sInf_am_balanced {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) :
    sInf {y : ℝ | ∃ s : ℝ, 0 < s ∧ y = (s * P + Q / s) / 2} = Real.sqrt (P * Q) := by
  have hatt := balanced_attained_at_sqrt_ratio hP hQ
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨Real.sqrt (P * Q), fun _ ⟨s, hs, hy⟩ => by
      rw [hy]
      exact sqrt_mul_le_balanced_am hs hP.le hQ.le⟩
      ⟨Real.sqrt (Q / P), hatt.1, hatt.2.2.2.2.symm⟩
  · refine le_csInf ⟨_, Real.sqrt (Q / P), hatt.1, rfl⟩ ?_
    rintro _ ⟨s, hs, rfl⟩
    exact sqrt_mul_le_balanced_am hs hP.le hQ.le

/-! ### Completion of Squares & Pointwise Infimum -/

/-- Exact completion-of-square identity from the proof of Lemma 2.1:
`(1/2) * (t * u + r² * v / t) - r * √(u * v) = (1/2) * (√(t * u) - r * √(v / t))²`. -/
theorem am_completion_of_square {t u v r : ℝ}
    (ht : 0 < t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (t * u + r ^ 2 * v / t) / 2 - r * Real.sqrt (u * v) =
      (Real.sqrt (t * u) - r * Real.sqrt (v / t)) ^ 2 / 2 := by
  have h1 : Real.sqrt (t * u) ^ 2 = t * u := Real.sq_sqrt (mul_nonneg ht.le hu)
  have h2 : Real.sqrt (v / t) ^ 2 = v / t := Real.sq_sqrt (div_nonneg hv ht.le)
  have h3 : Real.sqrt (t * u) * Real.sqrt (v / t) = Real.sqrt (u * v) := by
    rw [← Real.sqrt_mul (mul_nonneg ht.le hu)]
    congr 1
    field_simp
    ring
  have hsq : (Real.sqrt (t * u) - r * Real.sqrt (v / t)) ^ 2 =
      Real.sqrt (t * u) ^ 2 - 2 * r * (Real.sqrt (t * u) * Real.sqrt (v / t)) +
      r ^ 2 * Real.sqrt (v / t) ^ 2 := by ring
  rw [hsq, h1, h2, h3]
  field_simp
  ring

/-- Lower bound: `r * √(u * v) ≤ (t * u + r² * v / t) / 2` for `t > 0`, `u, v ≥ 0`. -/
lemma r_sqrt_uv_le_am {t u v r : ℝ} (ht : 0 < t) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    r * Real.sqrt (u * v) ≤ (t * u + r ^ 2 * v / t) / 2 := by
  have h := am_completion_of_square ht hu hv (r := r)
  have hsq : 0 ≤ (Real.sqrt (t * u) - r * Real.sqrt (v / t)) ^ 2 / 2 := by positivity
  linarith

/-- Pointwise infimum over `t > 0` in all four cases (`u, v` zero or positive, `r ≥ 0`):
for every `ε > 0`, there exists `t > 0` with `(t * u + r² * v / t) / 2 < r * √(u * v) + ε`. -/
theorem exists_pos_t_am_lt {u v r ε : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r) (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ (t * u + r ^ 2 * v / t) / 2 < r * Real.sqrt (u * v) + ε := by
  by_cases hu0 : u = 0
  · subst hu0
    by_cases hrv : r ^ 2 * v = 0
    · refine ⟨1, zero_lt_one, ?_⟩
      simp [hrv, hε]
    · refine ⟨r ^ 2 * v / ε, by
        have hpos : 0 < r ^ 2 * v := lt_of_le_of_ne (mul_nonneg (sq_nonneg r) hv) (Ne.symm hrv)
        exact div_pos hpos hε, ?_⟩
      have hpos : 0 < r ^ 2 * v := lt_of_le_of_ne (mul_nonneg (sq_nonneg r) hv) (Ne.symm hrv)
      have heq : (r ^ 2 * v / ε * 0 + r ^ 2 * v / (r ^ 2 * v / ε)) / 2 = ε / 2 := by
        field_simp [hpos.ne', hε.ne']
      simp only [zero_mul, Real.sqrt_zero, mul_zero, zero_add]
      linarith
  · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    by_cases hv0 : v = 0
    · subst hv0
      refine ⟨ε / u, div_pos hε hu_pos, ?_⟩
      have heq : (ε / u * u + r ^ 2 * 0 / (ε / u)) / 2 = ε / 2 := by
        field_simp [hu_pos.ne']
      simp only [mul_zero, Real.sqrt_zero, zero_div, add_zero] at heq ⊢
      linarith
    · have hv_pos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
      by_cases hr0 : r = 0
      · subst hr0
        refine ⟨ε / u, div_pos hε hu_pos, ?_⟩
        have heq : (ε / u * u + (0 : ℝ) ^ 2 * v / (ε / u)) / 2 = ε / 2 := by
          field_simp [hu_pos.ne']
        simp only [zero_mul, zero_pow two_ne_zero, zero_div, add_zero] at heq ⊢
        linarith
      · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
        refine ⟨r * Real.sqrt (v / u), mul_pos hr_pos (Real.sqrt_pos.mpr (div_pos hv_pos hu_pos)), ?_⟩
        set t := r * Real.sqrt (v / u)
        have ht_pos : 0 < t := mul_pos hr_pos (Real.sqrt_pos.mpr (div_pos hv_pos hu_pos))
        have hcomp := am_completion_of_square ht_pos hu hv (r := r)
        have hzero : Real.sqrt (t * u) - r * Real.sqrt (v / t) = 0 := by
          have htu : t * u = r * Real.sqrt (u * v) := by
            show r * Real.sqrt (v / u) * u = r * Real.sqrt (u * v)
            rw [mul_assoc]
            congr 1
            have : Real.sqrt (v / u) * u = Real.sqrt (v / u) * Real.sqrt (u ^ 2) := by
              rw [Real.sqrt_sq hu_pos.le]
            rw [this, ← Real.sqrt_mul (div_pos hv_pos hu_pos).le]
            congr 1
            field_simp
            ring
          have hvt : r ^ 2 * (v / t) = r * Real.sqrt (u * v) := by
            rw [show r ^ 2 * (v / t) = r ^ 2 * v / t by ring]
            rw [div_eq_iff ht_pos.ne']
            have h1 : r * Real.sqrt (u * v) * t = r ^ 2 * (Real.sqrt (u * v) * Real.sqrt (v / u)) := by
              simp only [t]; ring
            rw [h1]
            congr 1
            rw [← Real.sqrt_mul (mul_nonneg hu hv)]
            have : u * v * (v / u) = v ^ 2 := by field_simp; ring
            rw [this, Real.sqrt_sq hv_pos.le]
          have hsq_eq : Real.sqrt (t * u) ^ 2 = (r * Real.sqrt (v / t)) ^ 2 := by
            rw [Real.sq_sqrt (mul_nonneg ht_pos.le hu), mul_pow, Real.sq_sqrt (div_nonneg hv ht_pos.le)]
            linarith
          have ha : 0 ≤ Real.sqrt (t * u) := Real.sqrt_nonneg _
          have hb : 0 ≤ r * Real.sqrt (v / t) := mul_nonneg hr_pos.le (Real.sqrt_nonneg _)
          nlinarith
        rw [hzero] at hcomp
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at hcomp
        linarith

/-- Pointwise infimum formula: `inf_{t > 0} (t * u + r² * v / t) / 2 = r * √(u * v)`. -/
theorem sInf_am_pointwise {u v r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : 0 ≤ r) :
    sInf {y : ℝ | ∃ t : ℝ, 0 < t ∧ y = (t * u + r ^ 2 * v / t) / 2} = r * Real.sqrt (u * v) := by
  have hlb : ∀ y ∈ {y : ℝ | ∃ t : ℝ, 0 < t ∧ y = (t * u + r ^ 2 * v / t) / 2},
      r * Real.sqrt (u * v) ≤ y := by
    rintro _ ⟨t, ht, rfl⟩
    exact r_sqrt_uv_le_am ht hu hv
  have hbdd : BddBelow {y : ℝ | ∃ t : ℝ, 0 < t ∧ y = (t * u + r ^ 2 * v / t) / 2} :=
    ⟨r * Real.sqrt (u * v), hlb⟩
  have hne : {y : ℝ | ∃ t : ℝ, 0 < t ∧ y = (t * u + r ^ 2 * v / t) / 2}.Nonempty :=
    ⟨_, 1, zero_lt_one, rfl⟩
  refine le_antisymm ?_ (le_csInf hne hlb)
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  rcases exists_pos_t_am_lt hu hv hr hε with ⟨t, ht, hlt⟩
  exact le_trans (csInf_le hbdd ⟨t, ht, rfl⟩) hlt.le

/-! ### Finite Sum Infimum over Positive Orthant -/

section FiniteSum

variable {ι : Type*} [Fintype ι]

/-- Finite-sum lower bound:
`∑ n, r_n * √(u_n * v_n) ≤ (1/2) * (∑ n, t_n * u_n + ∑ n, r_n² * v_n / t_n)`. -/
theorem sum_r_sqrt_uv_le_am
    (r u v t : ι → ℝ)
    (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n) (ht : ∀ n, 0 < t n) :
    ∑ n : ι, r n * Real.sqrt (u n * v n) ≤
      (∑ n : ι, t n * u n + ∑ n : ι, r n ^ 2 * v n / t n) / 2 := by
  rw [← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_le_sum (fun n _ => ?_)
  exact r_sqrt_uv_le_am (ht n) (hu n) (hv n)

/-- Finite-sum infimum over `t : ι → (0, ∞)` equals `∑ n, r_n * √(u_n * v_n)`. -/
theorem sInf_sum_am
    (r u v : ι → ℝ)
    (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n) (hr : ∀ n, 0 ≤ r n) :
    sInf {y : ℝ | ∃ t : ι → ℝ, (∀ n, 0 < t n) ∧
      y = (∑ n : ι, t n * u n + ∑ n : ι, r n ^ 2 * v n / t n) / 2} =
      ∑ n : ι, r n * Real.sqrt (u n * v n) := by
  set S := {y : ℝ | ∃ t : ι → ℝ, (∀ n, 0 < t n) ∧
    y = (∑ n : ι, t n * u n + ∑ n : ι, r n ^ 2 * v n / t n) / 2}
  have hlb : ∀ y ∈ S, ∑ n : ι, r n * Real.sqrt (u n * v n) ≤ y := by
    rintro _ ⟨t, ht, rfl⟩
    exact sum_r_sqrt_uv_le_am r u v t hu hv ht
  have hbdd : BddBelow S := ⟨_, hlb⟩
  have hne : S.Nonempty := ⟨_, fun _ => 1, fun _ => zero_lt_one, rfl⟩
  refine le_antisymm ?_ (le_csInf hne hlb)
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  by_cases hcard : Fintype.card ι = 0
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
    have hmem : (0 : ℝ) ∈ S := ⟨fun _ => 1, fun _ => zero_lt_one, by simp⟩
    have hzero : ∑ n : ι, r n * Real.sqrt (u n * v n) = 0 := by simp
    linarith [csInf_le hbdd hmem]
  · have hpos_card : 0 < (Fintype.card ι : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hcard
    have hδ : 0 < ε / (Fintype.card ι : ℝ) := div_pos hε hpos_card
    have hchoose : ∀ n : ι, ∃ tn : ℝ, 0 < tn ∧
        (tn * u n + r n ^ 2 * v n / tn) / 2 < r n * Real.sqrt (u n * v n) + ε / (Fintype.card ι : ℝ) :=
      fun n => exists_pos_t_am_lt (hu n) (hv n) (hr n) hδ
    choose t ht_pos ht_lt using hchoose
    have hsum_le : (∑ n : ι, t n * u n + ∑ n : ι, r n ^ 2 * v n / t n) / 2 ≤
        ∑ n : ι, (r n * Real.sqrt (u n * v n) + ε / (Fintype.card ι : ℝ)) := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_le_sum (fun n _ => (ht_lt n).le)
    have hsum_rhs : ∑ n : ι, (r n * Real.sqrt (u n * v n) + ε / (Fintype.card ι : ℝ)) =
        ∑ n : ι, r n * Real.sqrt (u n * v n) + ε := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp [hpos_card.ne']
    rw [hsum_rhs] at hsum_le
    exact le_trans (csInf_le hbdd ⟨t, ht_pos, rfl⟩) hsum_le

/-! ### Box Bound (Equation (2.1)) -/

/-- Equation (2.1) (`box`): If the two weighted Bessel costs satisfy `P(t) ≤ M` and `Q(t) ≤ M`
for positive weights `t_n > 0` and active indices (`r_n > 0`, `‖φ_n‖ > 0`, `‖ψ_n‖ > 0`),
then testing on the unit vectors `φ_n / ‖φ_n‖` and `ψ_n / ‖ψ_n‖` yields the compact positive box
`r_n² * ‖ψ_n‖² / M ≤ t_n ≤ M / ‖φ_n‖²`. -/
theorem weight_box_bound
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (r t : ι → ℝ) (ψ : ι → H₁) (φ : ι → H₂) (M : ℝ)
    (ht : ∀ n, 0 < t n)
    (hM : 0 < M)
    (hP : ∀ y : H₂, ‖y‖ = 1 → ∑ n : ι, t n * (⟪y, φ n⟫) ^ 2 ≤ M)
    (hQ : ∀ x : H₁, ‖x‖ = 1 → ∑ n : ι, r n ^ 2 * (⟪x, ψ n⟫) ^ 2 / t n ≤ M)
    (n : ι) (hφ : 0 < ‖φ n‖) (hψ : 0 < ‖ψ n‖) :
    r n ^ 2 * ‖ψ n‖ ^ 2 / M ≤ t n ∧ t n ≤ M / ‖φ n‖ ^ 2 := by
  constructor
  · -- Test Q(t) ≤ M on x = ψ n / ‖ψ n‖
    set x := (‖ψ n‖⁻¹) • ψ n
    have hx : ‖x‖ = 1 := by
      simp [x, norm_smul, hψ.ne']
    have hterm_le : r n ^ 2 * (⟪x, ψ n⟫) ^ 2 / t n ≤ M := by
      refine le_trans ?_ (hQ x hx)
      exact Finset.single_le_sum
        (f := fun k => r k ^ 2 * (⟪x, ψ k⟫) ^ 2 / t k)
        (fun k _ => div_nonneg (mul_nonneg (sq_nonneg (r k)) (sq_nonneg _)) (ht k).le)
        (Finset.mem_univ n)
    have hinner : ⟪x, ψ n⟫ = ‖ψ n‖ := by
      simp only [x, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hψ.ne']
      ring
    rw [hinner] at hterm_le
    rw [div_le_iff₀ hM]
    have := (div_le_iff₀ (ht n)).mp hterm_le
    linarith
  · -- Test P(t) ≤ M on y = φ n / ‖φ n‖
    set y := (‖φ n‖⁻¹) • φ n
    have hy : ‖y‖ = 1 := by
      simp [y, norm_smul, hφ.ne']
    have hterm_le : t n * (⟪y, φ n⟫) ^ 2 ≤ M := by
      refine le_trans ?_ (hP y hy)
      exact Finset.single_le_sum
        (f := fun k => t k * (⟪y, φ k⟫) ^ 2)
        (fun k _ => mul_nonneg (ht k).le (sq_nonneg _))
        (Finset.mem_univ n)
    have hinner : ⟪y, φ n⟫ = ‖φ n‖ := by
      simp only [y, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [hφ.ne']
      ring
    rw [hinner] at hterm_le
    exact (le_div_iff₀ (by positivity : 0 < ‖φ n‖ ^ 2)).mpr hterm_le

/-! ### Weak Duality & Lemma 2.1 (`dual`) -/

/-- Weak duality (unconditional, no Sion minimax needed):
for any `u ∈ U` and `v ∈ V` (meaning `u n = ∑ i, w_i * ⟨y_i, φ_n⟩²` and
`v n = ∑ j, z_j * ⟨x_j, ψ_n⟩²` for convex weights on unit vectors) and any admissible
factorization `(α, β)` with `α_n * β_n = m_n`,
`∑ n, |m_n| * √(u_n * v_n) ≤ max (besselBound (α • φ)) (besselBound (β • ψ))`. -/
theorem dual_weak_bound
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (m α β : ι → ℝ) (hfac : IsAdmissibleReal m α β)
    (ψ : ι → H₁) (φ : ι → H₂)
    (u v : ι → ℝ)
    (hu_nn : ∀ n, 0 ≤ u n) (hv_nn : ∀ n, 0 ≤ v n)
    (hu_le : ∀ t : ι → ℝ, (∀ n, 0 ≤ t n) →
      ∑ n : ι, t n * u n ≤ besselBound (fun n => Real.sqrt (t n) • φ n))
    (hv_le : ∀ s : ι → ℝ, (∀ n, 0 ≤ s n) →
      ∑ n : ι, s n * v n ≤ besselBound (fun n => Real.sqrt (s n) • ψ n)) :
    ∑ n : ι, |m n| * Real.sqrt (u n * v n) ≤
      max (besselBound (fun n => α n • φ n)) (besselBound (fun n => β n • ψ n)) := by
  have hb_alpha : besselBound (fun n => Real.sqrt (α n ^ 2) • φ n) =
      besselBound (fun n => α n • φ n) := by
    unfold besselBound besselSum
    congr 1; ext s; constructor <;> rintro ⟨y, hy, rfl⟩ <;> refine ⟨y, hy, ?_⟩ <;>
      refine Finset.sum_congr rfl (fun n _ => ?_) <;>
      simp [inner_smul_right, mul_pow, Real.sq_sqrt (sq_nonneg (α n))]
  have hb_beta : besselBound (fun n => Real.sqrt (β n ^ 2) • ψ n) =
      besselBound (fun n => β n • ψ n) := by
    unfold besselBound besselSum
    congr 1; ext s; constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩ <;>
      refine Finset.sum_congr rfl (fun n _ => ?_) <;>
      simp [inner_smul_right, mul_pow, Real.sq_sqrt (sq_nonneg (β n))]
  have h1 : ∑ n : ι, α n ^ 2 * u n ≤ besselBound (fun n => α n • φ n) := by
    rw [← hb_alpha]; exact hu_le (fun n => α n ^ 2) (fun n => sq_nonneg _)
  have h2 : ∑ n : ι, β n ^ 2 * v n ≤ besselBound (fun n => β n • ψ n) := by
    rw [← hb_beta]; exact hv_le (fun n => β n ^ 2) (fun n => sq_nonneg _)
  have hsum : ∑ n : ι, |m n| * Real.sqrt (u n * v n) ≤
      (∑ n : ι, α n ^ 2 * u n + ∑ n : ι, β n ^ 2 * v n) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_le_sum (fun n _ => ?_)
    have hprod : α n ^ 2 * u n * (β n ^ 2 * v n) = (|m n| * Real.sqrt (u n * v n)) ^ 2 := by
      rw [mul_pow, sq_abs, Real.sq_sqrt (mul_nonneg (hu_nn n) (hv_nn n)), ← hfac n]
      ring
    have hnn1 : 0 ≤ α n ^ 2 * u n := mul_nonneg (sq_nonneg _) (hu_nn n)
    have hnn2 : 0 ≤ β n ^ 2 * v n := mul_nonneg (sq_nonneg _) (hv_nn n)
    have hnn3 : 0 ≤ |m n| * Real.sqrt (u n * v n) := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
    have hsqrt_prod : Real.sqrt (α n ^ 2 * u n) * Real.sqrt (β n ^ 2 * v n) =
        |m n| * Real.sqrt (u n * v n) := by
      rw [← Real.sqrt_mul hnn1, hprod, Real.sqrt_sq hnn3]
    nlinarith [sq_nonneg (Real.sqrt (α n ^ 2 * u n) - Real.sqrt (β n ^ 2 * v n)),
               Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]
  linarith [le_max_left (besselBound (fun n => α n • φ n)) (besselBound (fun n => β n • ψ n)),
            le_max_right (besselBound (fun n => α n • φ n)) (besselBound (fun n => β n • ψ n))]

/-- External literature hypothesis encoding Sion's minimax theorem (Sion 1958, [S])
specialized to the Lemma 2.1 Lagrangian on `U × V` and positive weights `t : ι → (0, ∞)`. -/
structure SionMinimaxDual
    (r : ι → ℝ) (U V : Set (ι → ℝ)) where
  minimax_eq :
    sInf {y : ℝ | ∃ t : ι → ℝ, (∀ n, 0 < t n) ∧
      y = sSup {w : ℝ | ∃ u ∈ U, ∃ v ∈ V,
        w = (∑ n : ι, t n * u n + ∑ n : ι, r n ^ 2 * v n / t n) / 2}} =
    sSup {w : ℝ | ∃ u ∈ U, ∃ v ∈ V,
      w = sInf {y : ℝ | ∃ t : ι → ℝ, (∀ n, 0 < t n) ∧
        y = (∑ n : ι, t n * u n + ∑ n : ι, r n ^ 2 * v n / t n) / 2}}

/-- **Lemma 2.1 (`dual`)**: Combining `SionMinimaxDual` with the exact finite-sum infimum
`sInf_sum_am` yields the dual variational formula
`inf_{t > 0} sup_{u ∈ U, v ∈ V} (1/2) (∑ t_n u_n + ∑ r_n² v_n / t_n)
  = sup_{u ∈ U, v ∈ V} ∑ r_n √(u_n v_n)`. -/
theorem lemma_dual
    (r : ι → ℝ) (U V : Set (ι → ℝ))
    (hr : ∀ n, 0 ≤ r n)
    (hU : ∀ u ∈ U, ∀ n, 0 ≤ u n)
    (hV : ∀ v ∈ V, ∀ n, 0 ≤ v n)
    (hSion : SionMinimaxDual r U V) :
    sInf {y : ℝ | ∃ t : ι → ℝ, (∀ n, 0 < t n) ∧
      y = sSup {w : ℝ | ∃ u ∈ U, ∃ v ∈ V,
        w = (∑ n : ι, t n * u n + ∑ n : ι, r n ^ 2 * v n / t n) / 2}} =
    sSup {w : ℝ | ∃ u ∈ U, ∃ v ∈ V, w = ∑ n : ι, r n * Real.sqrt (u n * v n)} := by
  rw [hSion.minimax_eq]
  congr 1
  ext w
  constructor <;> rintro ⟨u, hu, v, hv, rfl⟩ <;> refine ⟨u, hu, v, hv, ?_⟩
  · exact sInf_sum_am r u v (hU u hu) (hV v hv) hr
  · exact (sInf_sum_am r u v (hU u hu) (hV v hv) hr).symm

end FiniteSum

end R369
