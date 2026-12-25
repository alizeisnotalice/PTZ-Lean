import R356.Constants
open Real MeasureTheory
namespace R356
noncomputable section
theorem radial_Lp_integral {d : ℕ} (hd : 1 ≤ d) {p R : ℝ} (hp : 1 < p) (hR : 0 < R) :
    ∫ r in Set.Ioi R, r ^ ((d : ℝ) - 1 - (d : ℝ) * p) =
      R ^ (-(d : ℝ) * (p - 1)) / ((d : ℝ) * (p - 1)) := by
  have hexp : (d : ℝ) - 1 - (d : ℝ) * p < -1 := by
    have hd_pos : (0 : ℝ) < d := by positivity
    nlinarith
  rw [integral_Ioi_rpow_of_lt hexp hR]
  have heq1 : (d : ℝ) - 1 - (d : ℝ) * p + 1 = -(d : ℝ) * (p - 1) := by ring
  rw [heq1]
  have hd_pos : (0 : ℝ) < d := by positivity
  have hu_pos : 0 < p - 1 := by linarith
  field_simp [hd_pos.ne', hu_pos.ne']


theorem mul_log_ge_neg_exp_neg_one {u : ℝ} (hu : 0 < u) :
    -Real.exp (-1) ≤ u * Real.log u := by
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have h := Real.log_le_sub_one_of_pos (show 0 < (Real.exp 1 * u)⁻¹ by positivity)
  rw [Real.log_inv, Real.log_mul he.ne' hu.ne', Real.log_exp] at h
  have h1 : -Real.log u ≤ (Real.exp 1 * u)⁻¹ := by linarith
  have h2 : -u * Real.log u ≤ (Real.exp 1)⁻¹ := by
    calc -u * Real.log u = u * (-Real.log u) := by ring
      _ ≤ u * (Real.exp 1 * u)⁻¹ := mul_le_mul_of_nonneg_left h1 hu.le
      _ = (Real.exp 1)⁻¹ := by field_simp [hu.ne', he.ne']; ring
  rw [Real.exp_neg]
  linarith

/-- Uniform lower bound on $u^{u/(1+u)}$ for $0 < u \le 1$:
$e^{-1/e} \le u^{u/(1+u)}$. -/
theorem rpow_u_div_one_add_u_lower {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) :
    Real.exp (-Real.exp (-1)) ≤ u ^ (u / (1 + u)) := by
  rw [Real.rpow_def_of_pos hu]
  apply Real.exp_le_exp.mpr
  have hlog_nonpos : Real.log u ≤ 0 := Real.log_nonpos hu.le hu1
  have hfrac : u / (1 + u) ≤ u := by
    have h1 : 1 ≤ 1 + u := by linarith
    exact div_le_self hu.le h1
  calc -Real.exp (-1) ≤ u * Real.log u := mul_log_ge_neg_exp_neg_one hu
    _ ≤ (u / (1 + u)) * Real.log u := mul_le_mul_of_nonpos_right hfrac hlog_nonpos
    _ = Real.log u * (u / (1 + u)) := by ring

/-- **Proposition 5.1** (Strong $L^p$ lower bound as $p \downarrow 1$):
Fix $k \ge 1$ and $R_k > 2$. Suppose that for every $d \ge \max(2, k)$ and $p > 1$,
$\|T_d\|_{p \to p} \ge \frac{1}{2} D_{d,k} (p-1)^{-1/p} R_k^{-d(p-1)/p}$.
Then there exists $c_k > 0$ (independent of $p$) such that for every
$1 < p \le 1 + 1 / \max(2, k)$, there exists $d \ge \max(2, k)$ with
$$\|T_d\|_{p \to p} \ge c_k (p - 1)^{-k/2}.$$ -/
theorem strong_scalar_dimension_choice (k : ℕ) (hk : 1 ≤ k) {Rk : ℝ} (hRk : 2 < Rk) :
    ∃ ck > 0, ∀ (p : ℝ), 1 < p → p ≤ 1 + 1 / (max 2 k : ℝ) →
      ∃ d : ℕ, max 2 k ≤ d ∧ 3 ≤ d ∧
        ck * (p - 1) ^ (-(k : ℝ) / 2) ≤
          (1 / 2) * weakLowerBound d k * (p - 1) ^ (-(1 / p)) * Rk ^ (-(d : ℝ) * (p - 1) / p) := by
  obtain ⟨α, hα_pos, hα⟩ := weakLowerBound_ge_const_mul_rpow k hk
  let β : ℝ := min 1 ((3 : ℝ) ^ ((k : ℝ) / 2 - 1))
  have hβ_pos : 0 < β := by
    apply lt_min one_pos
    exact rpow_pos_of_pos (by norm_num) _
  let ck : ℝ := (1 / 2) * α * β * Real.exp (-Real.exp (-1)) * Rk^(-2:ℝ)
  have hRk_pos : 0 < Rk := by linarith
  have hck_pos : 0 < ck := by
    simp only [ck]
    positivity
  refine ⟨ck, hck_pos, fun p hp hp_le => ?_⟩
  let u : ℝ := p - 1
  have hu_pos : 0 < u := by simp [u]; linarith
  have hmax_pos : (0 : ℝ) < (max 2 k : ℝ) := by positivity
  have hmax_ge2 : (2 : ℝ) ≤ (max 2 k : ℝ) := by exact_mod_cast le_max_left 2 k
  have hu_le : u ≤ 1 / (max 2 k : ℝ) := by
    have : p - 1 ≤ 1 / (max 2 k : ℝ) := by linarith
    exact this
  have hu_le_half : u ≤ 1 / 2 := le_trans hu_le (one_div_le_one_div_of_le (by norm_num) hmax_ge2)
  have hu_le1 : u ≤ 1 := le_trans hu_le_half (by norm_num)
  let d : ℕ := Nat.ceil (1 / u)+1
  have hd_ge_inv : 1 / u ≤ (d : ℝ) := (Nat.le_ceil _).trans (by unfold d;push_cast;linarith)
  have hd_lt_inv1 : (d : ℝ) < 1 / u + 2 := by unfold d;push_cast;linarith [Nat.ceil_lt_add_one (show 0≤1/u by positivity)]
  have hd_ge_max : max 2 k ≤ d := by
    have h1 : (max 2 k : ℝ) ≤ 1 / u := by
      rw [le_div_iff₀ hu_pos]
      have := mul_le_mul_of_nonneg_right hu_le hmax_pos.le
      rw [one_div_mul_cancel hmax_pos.ne'] at this
      linarith
    have h2 : (max 2 k : ℝ) ≤ (d : ℝ) := le_trans h1 hd_ge_inv
    exact_mod_cast h2
  have hd3:3≤d:=by
    unfold d
    have h2:(2:ℝ)≤1/u:=(le_div_iff₀ hu_pos).mpr (by have H:=mul_le_mul_of_nonneg_left hu_le_half (show (0:ℝ)≤2 by norm_num);norm_num at H;exact H)
    have h3:2≤Nat.ceil (1/u):=by exact_mod_cast (h2.trans (Nat.le_ceil _))
    omega
  refine ⟨d, hd_ge_max,hd3, ?_⟩
  have hd_ge2 : 2 ≤ d := le_trans (le_max_left 2 k) hd_ge_max
  have hdu_ge1 : 1 ≤ (d : ℝ) * u := by
    have := mul_le_mul_of_nonneg_right hd_ge_inv hu_pos.le
    rw [one_div_mul_cancel hu_pos.ne'] at this
    exact this
  have hdu_le_p : (d : ℝ) * u ≤ 2*p := by
    have h1 : (d : ℝ) * u < (1 / u + 2) * u := by gcongr
    have h2 : (1 / u + 2) * u = 1 + 2*u := by field_simp [hu_pos.ne']
    simp only [u] at h1 h2 ⊢
    linarith
  have hd_le_2inv : (d : ℝ) ≤ 3 * u⁻¹ := by
    have : (1 : ℝ) ≤ 1 / u := (one_le_div hu_pos).mpr hu_le1
    rw [one_div] at hd_lt_inv1 this
    linarith
  -- Step 1: Rk^{-du/p} ≥ Rk^{-1}
  have hR_bound : Rk^(-2:ℝ) ≤ Rk ^ (-(d : ℝ) * u / p) := by
    have hp_pos : 0 < p := by linarith
    have hexp : -2 ≤ -(d : ℝ) * u / p := by
      rw [le_div_iff₀ hp_pos]; linarith
    calc Rk^(-2:ℝ) = Rk ^ (-2 : ℝ) := rfl
      _ ≤ Rk ^ (-(d : ℝ) * u / p) := rpow_le_rpow_of_exponent_le (by linarith) hexp
  -- Step 2: u^{-1/p} = u^{-1} * u^{u/(1+u)} ≥ e^{-1/e} * u^{-1}
  have hu_pow_bound : Real.exp (-Real.exp (-1)) * u⁻¹ ≤ u ^ (-(1 / p)) := by
    have heq : u ^ (-(1 / p)) = u ^ (u / (1 + u)) * u⁻¹ := by
      rw [← rpow_neg_one u, ← rpow_add hu_pos]
      congr 1
      have hp_eq : p = 1 + u := by simp [u]
      rw [hp_eq]
      field_simp [show (1 : ℝ) + u ≠ 0 by linarith]
    rw [heq]
    exact mul_le_mul_of_nonneg_right (rpow_u_div_one_add_u_lower hu_pos hu_le1) (by positivity)
  -- Step 3: d^{k/2 - 1} ≥ β * u^{1 - k/2}
  have hd_pow_bound : β * u ^ (1 - (k : ℝ) / 2) ≤ (d : ℝ) ^ ((k : ℝ) / 2 - 1) := by
    by_cases hexp : 0 ≤ (k : ℝ) / 2 - 1
    · have h1 : β ≤ 1 := min_le_left _ _
      have h2 : (u⁻¹) ^ ((k : ℝ) / 2 - 1) ≤ (d : ℝ) ^ ((k : ℝ) / 2 - 1) := by
        apply rpow_le_rpow (by positivity) (by rwa [← one_div]) hexp
      have h3 : (u⁻¹) ^ ((k : ℝ) / 2 - 1) = u ^ (1 - (k : ℝ) / 2) := by
        rw [inv_rpow hu_pos.le, ← rpow_neg hu_pos.le]
        congr 1; ring
      rw [h3] at h2
      calc β * u ^ (1 - (k : ℝ) / 2) ≤ 1 * u ^ (1 - (k : ℝ) / 2) := by gcongr
        _ = u ^ (1 - (k : ℝ) / 2) := one_mul _
        _ ≤ (d : ℝ) ^ ((k : ℝ) / 2 - 1) := h2
    · push_neg at hexp
      have h1 : β ≤ (3 : ℝ) ^ ((k : ℝ) / 2 - 1) := min_le_right _ _
      have h2 : (3 * u⁻¹) ^ ((k : ℝ) / 2 - 1) ≤ (d : ℝ) ^ ((k : ℝ) / 2 - 1) :=
        rpow_le_rpow_of_nonpos (by positivity) hd_le_2inv hexp.le
      have h3 : (3 * u⁻¹) ^ ((k : ℝ) / 2 - 1) =
          (3 : ℝ) ^ ((k : ℝ) / 2 - 1) * u ^ (1 - (k : ℝ) / 2) := by
        rw [mul_rpow (by norm_num) (by positivity), inv_rpow hu_pos.le, ← rpow_neg hu_pos.le]
        congr 2; ring
      rw [h3] at h2
      calc β * u ^ (1 - (k : ℝ) / 2)
          ≤ (3 : ℝ) ^ ((k : ℝ) / 2 - 1) * u ^ (1 - (k : ℝ) / 2) := by gcongr
        _ ≤ (d : ℝ) ^ ((k : ℝ) / 2 - 1) := h2
  -- Step 4: D_{d,k} ≥ α * d^{k/2 - 1} ≥ α * β * u^{1 - k/2}
  have hD_bound : α * β * u ^ (1 - (k : ℝ) / 2) ≤ weakLowerBound d k := by
    calc α * β * u ^ (1 - (k : ℝ) / 2)
        = α * (β * u ^ (1 - (k : ℝ) / 2)) := by ring
      _ ≤ α * (d : ℝ) ^ ((k : ℝ) / 2 - 1) := by gcongr
      _ ≤ weakLowerBound d k := hα d hd_ge2
  -- Combine all factors
  have hu_comb : u ^ (-(k : ℝ) / 2) = u ^ (1 - (k : ℝ) / 2) * u⁻¹ := by
    rw [← rpow_neg_one u, ← rpow_add hu_pos]
    congr 1; ring
  have hD_nonneg : 0 ≤ weakLowerBound d k := (weakLowerBound_pos (by omega) hk).le
  have hup_nonneg : 0 ≤ u ^ (-(1 / p)) := (rpow_pos_of_pos hu_pos _).le
  calc ck * u ^ (-(k : ℝ) / 2)
      = (1 / 2) * (α * β * u ^ (1 - (k : ℝ) / 2)) *
          (Real.exp (-Real.exp (-1)) * u⁻¹) * Rk^(-2:ℝ) := by
        simp only [ck, hu_comb]; ring
    _ ≤ (1 / 2) * weakLowerBound d k * u ^ (-(1 / p)) * Rk ^ (-(d : ℝ) * u / p) := by
        apply mul_le_mul _ hR_bound (by positivity) (by positivity)
        apply mul_le_mul _ hu_pow_bound (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hD_bound (by norm_num)


end
end R356
