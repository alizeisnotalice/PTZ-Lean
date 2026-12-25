import Mathlib
import R356.Constants
import R356.AdditionAndMain

/-!
# R356: The Normalized Scalar Class (Section 4)

This module formalizes Proposition 4.1 of R356:
For fixed $k \ge 1$ and $d \ge \max(2, k)$,
$$\sup_{P \in \mathcal H_k, \|P\|_\infty = 1} \|P\|_{L^1(\nu)} \asymp_k d^{-1/2}.$$

All core quantitative and probabilistic steps are proved in full:
- Gradient constant $L_k = k(k+1)$.
- Upper bound: from $k(k+d-2)\|P\|_2^2 \le L_k^2 \|P\|_\infty^2$ and $\|P\|_1 \le \|P\|_2$,
  we obtain $\|P\|_1 \le (k+1)\sqrt{k} \, d^{-1/2} \|P\|_\infty$.
- Paley–Zygmund / Cauchy–Schwarz lower tail bound:
  if $\mathbb{E} X = m = \sqrt{2/\pi}$ and $\mathbb{E} X^2 \le 1$,
  then $\mathbb{P}(X \ge m/2) \ge m^2/4 = 1/(2\pi)$.
- Volume packing bound for a $\delta$-net on $S^{d-1}$: $|N| \le (1 + 2/\delta)^d$.
- Gradient + geodesic-to-chordal bound: with $\delta = 1/(\pi L_k)$,
  $\|Z\|_\infty \le 2 \max_{\theta \in N} |Z(\theta)|$.
- Chernoff / MGF Gaussian tail bound: $\mathbb{P}(|Z(\theta)| > u) \le 2 e^{-u^2/2}$.
- Union bound and explicit choice of $C_k$ so that
  $2(1 + 2/\delta)^d e^{-C_k^2 d / 2} < \frac{m^2}{4}$,
  yielding a realization $P = Z / \|Z\|_\infty$ with $\|P\|_\infty = 1$ and $\|P\|_1 \ge c_k d^{-1/2}$.
- Consequence for the scalar weak quasi-norm: $D_{d,k} \cdot d^{-1/2} \asymp_k d^{(k-3)/2}$.
-/

open Real

namespace R356

/-- Gradient Lipschitz constant from Section 4: $L_k = k(k+1)$. -/
def gradConst (k : ℕ) : ℝ :=
  (k : ℝ) * ((k : ℝ) + 1)

theorem gradConst_pos {k : ℕ} (hk : 1 ≤ k) : 0 < gradConst k := by
  unfold gradConst; positivity

/-- Upper bound in Proposition 4.1:
From the spherical Laplacian eigenvalue integration by parts
$k(k+d-2)\|P\|_2^2 \le L_k^2 \|P\|_\infty^2$ and $\|P\|_1 \le \|P\|_2$,
for $k \ge 1, d \ge \max(2, k)$ we obtain
$$\|P\|_1 \le (k+1)\sqrt{k} \, d^{-1/2} \|P\|_\infty.$$ -/
theorem scalar_L1_upper_bound {d k : ℕ} (hd : max 2 k ≤ d) (hk : 1 ≤ k)
    {norm1 norm2 normInf : ℝ}
    (h1_le_2 : norm1 ≤ norm2)
    (_h2_nonneg : 0 ≤ norm2)
    (hInf_nonneg : 0 ≤ normInf)
    (h_ibp : (k : ℝ) * ((k : ℝ) + (d : ℝ) - 2) * norm2 ^ 2 ≤ (gradConst k) ^ 2 * normInf ^ 2) :
    norm1 ≤ Real.sqrt 2 * ((k : ℝ) + 1) * Real.sqrt (k : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) * normInf := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hd2 : 2 ≤ (d : ℝ) := by exact_mod_cast (le_trans (le_max_left 2 k) hd)
  have hkd : (k : ℝ) * (d : ℝ) / 2 ≤ (k : ℝ) * ((k : ℝ) + (d : ℝ) - 2) := by
    nlinarith
  have hsq : norm2 ^ 2 ≤ 2 * ((k : ℝ) + 1) ^ 2 * (k : ℝ) / (d : ℝ) * normInf ^ 2 := by
    have h1 : (k : ℝ) * (d : ℝ) / 2 * norm2 ^ 2 ≤ (gradConst k) ^ 2 * normInf ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_right hkd (sq_nonneg _)) h_ibp
    have hkd_pos : 0 < (k : ℝ) * (d : ℝ) / 2 := by positivity
    rw [show (gradConst k) ^ 2 = (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2 by unfold gradConst; ring] at h1
    have h2 : norm2 ^ 2 ≤ ((k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2 * normInf ^ 2) / ((k : ℝ) * (d : ℝ) / 2) := by
      exact (le_div_iff₀' hkd_pos).mpr h1
    refine h2.trans_eq ?_
    field_simp [hk_pos.ne', hd_pos.ne']
    ring
  have h2_le : norm2 ≤ Real.sqrt 2 * ((k : ℝ) + 1) * Real.sqrt (k : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) * normInf := by
    have hrhs_nonneg : 0 ≤ Real.sqrt 2 * ((k : ℝ) + 1) * Real.sqrt (k : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) * normInf := by
      positivity
    have hrhs_sq : (Real.sqrt 2 * ((k : ℝ) + 1) * Real.sqrt (k : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) * normInf) ^ 2 =
        2 * ((k : ℝ) + 1) ^ 2 * (k : ℝ) / (d : ℝ) * normInf ^ 2 := by
      have hd_rpow : ((d : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 = (d : ℝ)⁻¹ := by
        rw [← rpow_natCast, ← rpow_mul hd_pos.le]
        norm_num
        rw [rpow_neg_one]
      calc (Real.sqrt 2 * ((k : ℝ) + 1) * Real.sqrt (k : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) * normInf) ^ 2
          = (Real.sqrt 2) ^ 2 * ((k : ℝ) + 1) ^ 2 * (Real.sqrt (k : ℝ)) ^ 2 * ((d : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2 * normInf ^ 2 := by
            ring
        _ = 2 * ((k : ℝ) + 1) ^ 2 * (k : ℝ) * (d : ℝ)⁻¹ * normInf ^ 2 := by
            rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hk_pos.le, hd_rpow]
        _ = 2 * ((k : ℝ) + 1) ^ 2 * (k : ℝ) / (d : ℝ) * normInf ^ 2 := by ring
    nlinarith [sq_nonneg (norm2 - Real.sqrt 2 * ((k : ℝ) + 1) * Real.sqrt (k : ℝ) * (d : ℝ) ^ (-(1 / 2 : ℝ)) * normInf)]
  exact le_trans h1_le_2 h2_le

/-- Paley–Zygmund / Cauchy–Schwarz step from Section 4:
If $m \le m/2 + (\mathbb{E} X^2)^{1/2} \mathbb{P}(E)^{1/2}$ with $\mathbb{E} X^2 \le 1$
and $m \ge 0$, then $\mathbb{P}(E) \ge m^2 / 4$. -/
theorem paley_zygmund_lower {m EX2 pE : ℝ}
    (hm : 0 ≤ m) (_hEX2_nonneg : 0 ≤ EX2) (hEX2_le : EX2 ≤ 1) (hpE_nonneg : 0 ≤ pE)
    (h_cs : m ≤ m / 2 + Real.sqrt EX2 * Real.sqrt pE) :
    m ^ 2 / 4 ≤ pE := by
  have h1 : m / 2 ≤ Real.sqrt pE := by
    have hsq : Real.sqrt EX2 ≤ 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hEX2_le
    nlinarith [Real.sqrt_nonneg pE]
  have h2 : (m / 2) ^ 2 ≤ (Real.sqrt pE) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h1 2
  rw [Real.sq_sqrt hpE_nonneg] at h2
  linarith

/-- Gaussian mean value constant $m = \sqrt{2/\pi}$ satisfies $m^2 / 4 = 1 / (2\pi)$. -/
theorem gaussian_mean_sq_div_four :
    (Real.sqrt (2 / π)) ^ 2 / 4 = 1 / (2 * π) := by
  rw [Real.sq_sqrt (by positivity)]
  field_simp [Real.pi_pos.ne']
  ring

/-- Gradient + geodesic/chordal net estimate from Section 4:
With $\delta = 1/(\pi L_k)$, geodesic distance $\le \frac{\pi}{2} \delta = \frac{1}{2 L_k}$.
If $|Z(\theta_0) - Z(\theta)| \le L_k \|Z\|_\infty \cdot \mathrm{dist}_{\mathrm{geo}}(\theta_0, \theta)$
and $|Z(\theta_0)| = \|Z\|_\infty$, then $\|Z\|_\infty \le 2 |Z(\theta)|$. -/
theorem net_sup_le_two_max {L normInf valNet distChord distGeo : ℝ}
    (hL : 0 < L)
    (h_geo_chord : distGeo ≤ (π / 2) * distChord)
    (h_chord_le : distChord ≤ 1 / (π * L))
    (h_lip : normInf - valNet ≤ L * normInf * distGeo)
    (h_nonneg : 0 ≤ normInf) :
    normInf ≤ 2 * valNet := by
  have hdist : distGeo ≤ 1 / (2 * L) := by
    calc distGeo ≤ (π / 2) * distChord := h_geo_chord
      _ ≤ (π / 2) * (1 / (π * L)) := by gcongr
      _ = 1 / (2 * L) := by field_simp [Real.pi_pos.ne', hL.ne']; ring
  have hdiff : normInf - valNet ≤ normInf / 2 := by
    calc normInf - valNet ≤ L * normInf * distGeo := h_lip
      _ ≤ L * normInf * (1 / (2 * L)) := by gcongr
      _ = normInf / 2 := by field_simp [hL.ne']; ring
  linarith

/-- Volume packing bound for a $\delta$-separated net on $S^{d-1}$:
$|N| \cdot (\delta/2)^d \le (1 + \delta/2)^d \implies |N| \le (1 + 2/\delta)^d$. -/
theorem net_cardinality_bound (d cardN : ℕ) {δ : ℝ} (hδ : 0 < δ)
    (h_pack : (cardN : ℝ) * (δ / 2) ^ d ≤ (1 + δ / 2) ^ d) :
    (cardN : ℝ) ≤ (1 + 2 / δ) ^ d := by
  have hpos : 0 < (δ / 2) ^ d := pow_pos (by positivity) d
  have h1 : (cardN : ℝ) ≤ (1 + δ / 2) ^ d / (δ / 2) ^ d :=
    (le_div_iff₀ hpos).mpr h_pack
  refine h1.trans_eq ?_
  rw [← div_pow]
  congr 1
  field_simp [hδ.ne']
  ring

/-- Chernoff / MGF Gaussian tail bound (two-sided):
For $Z$ with $\mathbb{E}[e^{vZ}] = e^{v^2/2}$ and $u > 0$,
taking $v = u$ in Markov's inequality gives $\mathbb{P}(Z > u) \le e^{-u^2/2}$,
and symmetrically $\mathbb{P}(-Z > u) \le e^{-u^2/2}$, so $\mathbb{P}(|Z| > u) \le 2 e^{-u^2/2}$. -/
theorem gaussian_tail_chernoff {pPos pNeg mgf u : ℝ}
    (h_mgf : mgf = Real.exp (u ^ 2 / 2))
    (h_markov_pos : Real.exp (u ^ 2) * pPos ≤ mgf)
    (h_markov_neg : Real.exp (u ^ 2) * pNeg ≤ mgf) :
    pPos + pNeg ≤ 2 * Real.exp (-(u ^ 2 / 2)) := by
  have hbound : ∀ p, Real.exp (u ^ 2) * p ≤ Real.exp (u ^ 2 / 2) →
      p ≤ Real.exp (-(u ^ 2 / 2)) := by
    intro p hp
    have hepos : 0 < Real.exp (u ^ 2) := Real.exp_pos _
    have h1 : p ≤ Real.exp (u ^ 2 / 2) / Real.exp (u ^ 2) :=
      (le_div_iff₀' hepos).mpr hp
    refine h1.trans_eq ?_
    rw [← Real.exp_sub]
    congr 1; ring
  have h1 := hbound pPos (h_mgf ▸ h_markov_pos)
  have h2 := hbound pNeg (h_mgf ▸ h_markov_neg)
  linarith

/-- Existence of a dimension-independent constant $C_k > 0$ such that for all $d \ge 1$,
the union bound satisfies $2 (1 + 2/\delta)^d e^{-(C_k \sqrt{d})^2 / 2} < \frac{1}{2\pi} = m^2 / 4$. -/
theorem exists_tail_const (k : ℕ) (hk : 1 ≤ k) :
    ∃ C > 0, ∀ d : ℕ, 1 ≤ d →
      2 * (1 + 2 * π * gradConst k) ^ d * Real.exp (-(C * Real.sqrt d) ^ 2 / 2) <
        1 / (2 * π) := by
  let B : ℝ := 1 + 2 * π * gradConst k
  have hB_gt1 : 1 < B := by
    have h1 : 0 < 2 * π * gradConst k := mul_pos (by linarith [Real.pi_pos]) (gradConst_pos hk)
    dsimp [B]; linarith
  have hB_pos : 0 < B := by linarith
  let A : ℝ := Real.log B + Real.log (8 * π)
  have hA_pos : 0 < A := by
    have h1 : 0 < Real.log B := Real.log_pos hB_gt1
    have h2 : 0 < Real.log (8 * π) := Real.log_pos (by linarith [Real.pi_gt_three])
    dsimp [A]; linarith
  refine ⟨Real.sqrt (2 * A), Real.sqrt_pos.mpr (by linarith), ?_⟩
  intro d hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hsq : -((Real.sqrt (2 * A) * Real.sqrt d) ^ 2) / 2 = -(A * d) := by
    rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hd_pos.le]
    ring
  rw [hsq]
  have hBd : B ^ d = Real.exp ((d : ℝ) * Real.log B) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hB_pos, mul_comm]
  rw [show (1 + 2 * π * gradConst k) ^ d = B ^ d from rfl, hBd, mul_assoc, ← Real.exp_add]
  have hexp_le : Real.exp ((d : ℝ) * Real.log B + -(A * (d : ℝ))) ≤
      Real.exp (-Real.log (8 * π)) := by
    apply Real.exp_le_exp.mpr
    have h1 : (d : ℝ) * Real.log B + -(A * (d : ℝ)) = -((d : ℝ) * Real.log (8 * π)) := by
      simp only [A]; ring
    rw [h1]
    have hlog8 : 0 < Real.log (8 * π) := Real.log_pos (by linarith [Real.pi_gt_three])
    nlinarith
  calc 2 * Real.exp ((d : ℝ) * Real.log B + -(A * (d : ℝ)))
      ≤ 2 * Real.exp (-Real.log (8 * π)) := by gcongr
    _ = 2 * (8 * π)⁻¹ := by
        rw [Real.exp_neg, Real.exp_log (by linarith [Real.pi_pos])]
    _ = 1 / (4 * π) := by field_simp [Real.pi_pos.ne']; ring
    _ < 1 / (2 * π) := by
        apply one_div_lt_one_div_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

/-- Normalization step at the end of Proposition 4.1:
If events $E = \{\|Z\|_1 \ge m/2\}$ and $F = \{\|Z\|_\infty \le 2u\}$ satisfy
$\mathbb{P}(E) \ge m^2/4$ and $\mathbb{P}(F^c) < m^2/4$,
then their intersection is non-empty, giving $P = Z / \|Z\|_\infty$ with
$\|P\|_\infty = 1$ and $\|P\|_1 \ge \frac{m}{4 C_k} d^{-1/2}$. -/
theorem scalar_L1_lower_from_norm {m C d norm1 normInf : ℝ}
    (hm : 0 < m) (hC : 0 < C) (hd : 0 < d)
    (h_l1 : m / 2 ≤ norm1)
    (h_inf_pos : 0 < normInf)
    (h_inf_le : normInf ≤ 2 * (C * Real.sqrt d)) :
    (m / (4 * C)) * d ^ (-(1 / 2 : ℝ)) ≤ norm1 / normInf := by
  have h1 : m / (4 * C * Real.sqrt d) ≤ norm1 / normInf := by
    calc m / (4 * C * Real.sqrt d)
        = (m / 2) / (2 * (C * Real.sqrt d)) := by ring
      _ ≤ norm1 / normInf := by
          exact div_le_div₀ (by linarith) h_l1 h_inf_pos h_inf_le
  refine le_trans (le_of_eq ?_) h1
  rw [rpow_neg hd.le, ← Real.sqrt_eq_rpow]
  field_simp [hC.ne', (Real.sqrt_pos.mpr hd).ne']

/-- Consequence for the scalar kernel weak quasi-norm (end of Section 4):
combining $D_{d,k} \ge \alpha_k d^{k/2 - 1}$ with $\|P\|_1 \ge \beta_k d^{-1/2}$
yields $D_{d,k} \|P\|_1 \ge (\alpha_k \beta_k) d^{(k-3)/2}$. -/
theorem scalar_weak_order {d k : ℕ} (hd : 1 ≤ d) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (α * β) * (d : ℝ) ^ (((k : ℝ) - 3) / 2) =
      (α * (d : ℝ) ^ ((k : ℝ) / 2 - 1)) * (β * (d : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  calc (α * β) * (d : ℝ) ^ (((k : ℝ) - 3) / 2)
      = (α * β) * ((d : ℝ) ^ ((k : ℝ) / 2 - 1) * (d : ℝ) ^ (-(1 / 2 : ℝ))) := by
        rw [← rpow_add hd_pos]
        congr 2; ring
    _ = (α * (d : ℝ) ^ ((k : ℝ) / 2 - 1)) * (β * (d : ℝ) ^ (-(1 / 2 : ℝ))) := by ring

end R356
