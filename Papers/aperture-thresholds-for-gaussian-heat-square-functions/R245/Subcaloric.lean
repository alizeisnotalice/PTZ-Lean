import Mathlib

/-!
# R245: Subcaloric Energy, Critical Aperture, and Maximal Step

This module formalizes Sections 2, 3, and 4 of *Aperture Thresholds for Gaussian Heat Square
Functions* (Peng, Tang, Zheng):
- The critical aperture `lambdaStar p = (p - 1) / (2 - p)` and energy coefficient
  `eta p lam = p * ((p - 1) - lam * (2 - p))`.
- Equivalence of `0 < eta p lam`, `1 + lam / (1 + lam) < p`, and `lam < lambdaStar p`
  for `1 < p < 2` and `lam ≥ 0`.
- The subcaloric differential inequality Eq. (5).
- The concavity inequality `(x + eps)^q - eps^q ≤ x^q` for `0 < q ≤ 1`.
- The reversible Doob `L^r` maximal step (Section 3).
- Pointwise supremum extraction and Hölder combination yielding the explicit constant
  `(r / (r - 1)) ^ ((1 - q) / p₀) * eta^(-1/2)` (Section 4).
-/

namespace R245

open Real

/-- Critical aperture `λ_*(p) = (p - 1) / (2 - p)` (Eq. (2)). -/
noncomputable def lambdaStar (p : ℝ) : ℝ := (p - 1) / (2 - p)

/-- Energy coefficient `η(p, λ) = p[(p - 1) - λ(2 - p)]` (Eq. (5)). -/
def eta (p lam : ℝ) : ℝ := p * ((p - 1) - lam * (2 - p))

lemma lambdaStar_pos {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) : 0 < lambdaStar p := by
  unfold lambdaStar
  exact div_pos (by linarith) (by linarith)

/-- `η(p, λ) > 0 ↔ λ < λ_*(p)` for `1 < p < 2`. -/
lemma eta_pos_iff {p lam : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    0 < eta p lam ↔ lam < lambdaStar p := by
  unfold eta lambdaStar
  have hp : 0 < p := by linarith
  have h2p : 0 < 2 - p := by linarith
  rw [mul_pos_iff_of_pos_left hp, sub_pos, lt_div_iff₀ h2p]

/-- The hypercontractivity threshold `1 + λ/(1+λ) < p` holds iff `λ < λ_*(p)`
for `1 < p < 2` and `λ ≥ 0`. -/
lemma hypercontractivity_threshold_iff {p lam : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hlam : 0 ≤ lam) :
    1 + lam / (1 + lam) < p ↔ lam < lambdaStar p := by
  unfold lambdaStar
  have h1lam : 0 < 1 + lam := by linarith
  have h2p : 0 < 2 - p := by linarith
  constructor
  · intro h
    have h1 : lam / (1 + lam) < p - 1 := by linarith
    have h2 : lam < (p - 1) * (1 + lam) := (div_lt_iff₀ h1lam).mp h1
    rw [lt_div_iff₀ h2p]
    linarith
  · intro h
    have h1 : lam * (2 - p) < p - 1 := (lt_div_iff₀ h2p).mp h
    have h2 : lam < (p - 1) * (1 + lam) := by linarith
    have h3 : lam / (1 + lam) < p - 1 := (div_lt_iff₀ h1lam).mpr h2
    linarith

/-- Subcaloric differential inequality Eq. (5):
for `1 < p < 2`, `q = p / 2`, `A = 1 + lam`, `F_eps > 0`, `Q ≥ 0`, and
`gradF_sq ≤ 4 * F_eps * Q`:
`η(p, λ) * F_eps^(q - 1) * Q ≤ 2q F_eps^(q - 1) Q + A q (q - 1) F_eps^(q - 2) gradF_sq`. -/
theorem subcaloric_ineq {p lam F_eps Q gradF_sq : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) (hlam : 0 ≤ lam)
    (hF : 0 < F_eps) (hQ : 0 ≤ Q) (hgrad : gradF_sq ≤ 4 * F_eps * Q) :
    let q := p / 2
    let A := 1 + lam
    eta p lam * F_eps ^ (q - 1) * Q ≤
      2 * q * F_eps ^ (q - 1) * Q + A * q * (q - 1) * F_eps ^ (q - 2) * gradF_sq := by
  intro q A
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hq_lt1 : q < 1 := by dsimp [q]; linarith
  have hA_pos : 0 < A := by dsimp [A]; linarith
  have hcoeff_neg : A * q * (q - 1) * F_eps ^ (q - 2) ≤ 0 := by
    have h1 : 0 < A * q := mul_pos hA_pos hq_pos
    have h2 : q - 1 < 0 := by linarith
    have h3 : A * q * (q - 1) < 0 := mul_neg_of_pos_of_neg h1 h2
    have h4 : 0 < F_eps ^ (q - 2) := rpow_pos_of_pos hF (q - 2)
    exact le_of_lt (mul_neg_of_neg_of_pos h3 h4)
  have hmul :
      A * q * (q - 1) * F_eps ^ (q - 2) * (4 * F_eps * Q) ≤
        A * q * (q - 1) * F_eps ^ (q - 2) * gradF_sq :=
    mul_le_mul_of_nonpos_left hgrad hcoeff_neg
  have hpow : F_eps ^ (q - 2) * F_eps = F_eps ^ (q - 1) := by
    calc F_eps ^ (q - 2) * F_eps
        = F_eps ^ (q - 2) * F_eps ^ (1 : ℝ) := by rw [rpow_one]
      _ = F_eps ^ ((q - 2) + 1) := (rpow_add hF (q - 2) 1).symm
      _ = F_eps ^ (q - 1) := by ring_nf
  have hsimp :
      A * q * (q - 1) * F_eps ^ (q - 2) * (4 * F_eps * Q) =
        4 * A * q * (q - 1) * F_eps ^ (q - 1) * Q := by
    calc A * q * (q - 1) * F_eps ^ (q - 2) * (4 * F_eps * Q)
        = 4 * A * q * (q - 1) * (F_eps ^ (q - 2) * F_eps) * Q := by ring
      _ = 4 * A * q * (q - 1) * F_eps ^ (q - 1) * Q := by rw [hpow]
  have hcoeff : eta p lam = 2 * q + 4 * A * q * (q - 1) := by
    dsimp only [eta, q, A]
    ring
  have hlhs :
      eta p lam * F_eps ^ (q - 1) * Q =
        2 * q * F_eps ^ (q - 1) * Q + A * q * (q - 1) * F_eps ^ (q - 2) * (4 * F_eps * Q) := by
    rw [hsimp, hcoeff]
    ring
  linarith

/-- Concavity inequality `(x + ε)^q - ε^q ≤ x^q` for `x ≥ 0`, `ε ≥ 0`, `0 < q ≤ 1`. -/
theorem concavity_rpow_sub {x eps q : ℝ}
    (hx : 0 ≤ x) (heps : 0 ≤ eps) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    (x + eps) ^ q - eps ^ q ≤ x ^ q := by
  have h := Real.rpow_add_le_add_rpow hx heps (le_of_lt hq0) hq1
  linarith

/-- Reversible Doob `L^r` maximal step (Section 3):
From `0 ≤ M`, `0 ≤ g`, `1 < r`, and `M^r ≤ (r / (r - 1)) * g * M^(r - 1)`,
deduce `M ≤ (r / (r - 1)) * g`. -/
theorem doob_maximal_step {M g r : ℝ}
    (hM : 0 ≤ M) (hg : 0 ≤ g) (hr : 1 < r)
    (hlayer : M ^ r ≤ (r / (r - 1)) * g * M ^ (r - 1)) :
    M ≤ (r / (r - 1)) * g := by
  rcases hM.eq_or_lt with rfl | hMpos
  · exact mul_nonneg (div_nonneg (by linarith) (by linarith)) hg
  · have hpow_pos : 0 < M ^ (r - 1) := rpow_pos_of_pos hMpos (r - 1)
    have hsplit : M ^ r = M * M ^ (r - 1) := by
      calc M ^ r
          = M ^ (1 + (r - 1)) := by ring_nf
        _ = M ^ (1 : ℝ) * M ^ (r - 1) := rpow_add hMpos 1 (r - 1)
        _ = M * M ^ (r - 1) := by rw [rpow_one]
    rw [hsplit] at hlayer
    exact le_of_mul_le_mul_right hlayer hpow_pos

/-- Exact layer integral formula used in the Doob `L^r` maximal inequality:
`∫ t in (0)..M, r * t ^ (r - 2) = (r / (r - 1)) * M ^ (r - 1)` for `r > 1`, `M ≥ 0`. -/
lemma doob_layer_integral {M r : ℝ} (hM : 0 ≤ M) (hr : 1 < r) :
    ∫ t in (0 : ℝ)..M, r * t ^ (r - 2) = (r / (r - 1)) * M ^ (r - 1) := by
  have hr2 : -1 < r - 2 := by linarith
  have h1 : (r - 2) + 1 = r - 1 := by ring
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hr2)]
  rw [h1, Real.zero_rpow (by linarith)]
  ring

/-- Pointwise supremum extraction step (Section 4):
Given `F^* ≥ 0`, `q ∈ (0, 1)`, and `S_sq = I_Q ≤ (F^*)^{1-q} * I_FQ`, raising to the
`q`-th power gives `S_sq ^ q ≤ (F^*) ^ (q * (1 - q)) * I_FQ ^ q`. -/
theorem pointwise_sup_extraction {Fstar I_Q I_FQ q : ℝ}
    (hFstar : 0 ≤ Fstar) (hIQ : 0 ≤ I_Q) (hIFQ : 0 ≤ I_FQ)
    (hq0 : 0 < q) (hq1 : q < 1)
    (hle : I_Q ≤ Fstar ^ (1 - q) * I_FQ) :
    I_Q ^ q ≤ Fstar ^ (q * (1 - q)) * I_FQ ^ q := by
  calc I_Q ^ q
      ≤ (Fstar ^ (1 - q) * I_FQ) ^ q := rpow_le_rpow hIQ hle (le_of_lt hq0)
    _ = (Fstar ^ (1 - q)) ^ q * I_FQ ^ q :=
        mul_rpow (rpow_nonneg hFstar (1 - q)) hIFQ
    _ = Fstar ^ ((1 - q) * q) * I_FQ ^ q := by rw [← rpow_mul hFstar]
    _ = Fstar ^ (q * (1 - q)) * I_FQ ^ q := by ring_nf

/-- Explicit upper bound constant assembly (Section 4):
From `∫ (F^*)^q ≤ (r/(r-1))^r ‖f‖_p^p`, `∫∫ F^{q-1} Q ≤ η^{-1} ‖f‖_p^p`, and
`‖S_λ f‖_p^p ≤ (∫ (F^*)^q)^{1-q} (∫∫ F^{q-1} Q)^q`, derive
`‖S_λ f‖_p ≤ (r / (r - 1))^((1 - q) / p₀) * η^(-1/2) * ‖f‖_p`. -/
theorem upper_bound_constant {p p0 lam normS normF FstarQ energy : ℝ}
    (hp1 : 1 < p) (hp2 : p < 2) (hlam : 0 ≤ lam)
    (hp0_lo : 1 + lam / (1 + lam) < p0) (hp0_hi : p0 < p)
    (hnormS : 0 ≤ normS) (hnormF : 0 ≤ normF)
    (hFstarQ : 0 ≤ FstarQ) (henergy : 0 ≤ energy)
    (hmax : FstarQ ≤ ((p / p0) / (p / p0 - 1)) ^ (p / p0) * normF ^ p)
    (hsub : energy ≤ (eta p lam)⁻¹ * normF ^ p)
    (hholder : normS ^ p ≤ FstarQ ^ (1 - p / 2) * energy ^ (p / 2)) :
    let r := p / p0
    let q := p / 2
    normS ≤ (r / (r - 1)) ^ ((1 - q) / p0) * (eta p lam) ^ (-(1 / 2 : ℝ)) * normF := by
  intro r q
  have hp_pos : 0 < p := by linarith
  have hp0_pos : 0 < p0 := by
    have : 0 ≤ lam / (1 + lam) := div_nonneg hlam (by linarith)
    linarith
  have hr_gt1 : 1 < r := (one_lt_div hp0_pos).mpr hp0_hi
  have hrc_pos : 0 < r / (r - 1) := div_pos (by linarith) (by linarith)
  have hq_pos : 0 < q := by dsimp [q]; linarith
  have hq_lt1 : q < 1 := by dsimp [q]; linarith
  have h1q_pos : 0 < 1 - q := by linarith
  have hlam_lt : lam < lambdaStar p :=
    (hypercontractivity_threshold_iff hp1 hp2 hlam).mp (lt_trans hp0_lo hp0_hi)
  have heta_pos : 0 < eta p lam := (eta_pos_iff hp1 hp2).mpr hlam_lt
  have hFp_nonneg : 0 ≤ normF ^ p := rpow_nonneg hnormF p
  have hstep1 : FstarQ ^ (1 - q) ≤ ((r / (r - 1)) ^ r * normF ^ p) ^ (1 - q) :=
    rpow_le_rpow hFstarQ hmax (le_of_lt h1q_pos)
  have hstep2 : energy ^ q ≤ ((eta p lam)⁻¹ * normF ^ p) ^ q :=
    rpow_le_rpow henergy hsub (le_of_lt hq_pos)
  have hprod :
      normS ^ p ≤
        (r / (r - 1)) ^ (r * (1 - q)) * (eta p lam) ^ (-q) * normF ^ p := by
    calc normS ^ p
        ≤ FstarQ ^ (1 - q) * energy ^ q := hholder
      _ ≤ ((r / (r - 1)) ^ r * normF ^ p) ^ (1 - q) * ((eta p lam)⁻¹ * normF ^ p) ^ q :=
          mul_le_mul hstep1 hstep2 (rpow_nonneg henergy q)
            (rpow_nonneg (mul_nonneg (rpow_nonneg (le_of_lt hrc_pos) r) hFp_nonneg) (1 - q))
      _ = ((r / (r - 1)) ^ r) ^ (1 - q) * (normF ^ p) ^ (1 - q) *
            (((eta p lam)⁻¹) ^ q * (normF ^ p) ^ q) := by
          rw [mul_rpow (rpow_nonneg (le_of_lt hrc_pos) r) hFp_nonneg,
              mul_rpow (inv_nonneg.mpr (le_of_lt heta_pos)) hFp_nonneg]
      _ = (r / (r - 1)) ^ (r * (1 - q)) * (eta p lam) ^ (-q) *
            ((normF ^ p) ^ (1 - q) * (normF ^ p) ^ q) := by
          rw [← rpow_mul (le_of_lt hrc_pos), inv_rpow (le_of_lt heta_pos),
              ← rpow_neg (le_of_lt heta_pos)]
          ring
      _ = (r / (r - 1)) ^ (r * (1 - q)) * (eta p lam) ^ (-q) * normF ^ p := by
          have hadd : (normF ^ p) ^ (1 - q) * (normF ^ p) ^ q = normF ^ p := by
            rcases hFp_nonneg.eq_or_lt with h0 | hpos
            · rw [← h0, zero_rpow (by linarith), zero_mul]
            · rw [← rpow_add hpos, show (1 - q) + q = 1 by ring, rpow_one]
          rw [hadd]
  have hpow_inv : (normS ^ p) ^ (1 / p) ≤
      ((r / (r - 1)) ^ (r * (1 - q)) * (eta p lam) ^ (-q) * normF ^ p) ^ (1 / p) :=
    rpow_le_rpow (rpow_nonneg hnormS p) hprod (by positivity)
  have hlhs : (normS ^ p) ^ (1 / p) = normS := by
    rw [← rpow_mul hnormS, mul_one_div_cancel (ne_of_gt hp_pos), rpow_one]
  have hrhs :
      ((r / (r - 1)) ^ (r * (1 - q)) * (eta p lam) ^ (-q) * normF ^ p) ^ (1 / p) =
        (r / (r - 1)) ^ ((1 - q) / p0) * (eta p lam) ^ (-(1 / 2 : ℝ)) * normF := by
    rw [mul_rpow (mul_nonneg (rpow_nonneg (le_of_lt hrc_pos) (r * (1 - q)))
          (rpow_nonneg (le_of_lt heta_pos) (-q))) hFp_nonneg,
        mul_rpow (rpow_nonneg (le_of_lt hrc_pos) (r * (1 - q)))
          (rpow_nonneg (le_of_lt heta_pos) (-q)),
        ← rpow_mul (le_of_lt hrc_pos),
        ← rpow_mul (le_of_lt heta_pos),
        ← rpow_mul hnormF]
    have hexp1 : r * (1 - q) * (1 / p) = (1 - q) / p0 := by
      dsimp [r]
      field_simp [ne_of_gt hp_pos, ne_of_gt hp0_pos]
      ring
    have hexp2 : -q * (1 / p) = -(1 / 2 : ℝ) := by
      dsimp [q]
      field_simp [ne_of_gt hp_pos]
      ring
    have hexp3 : p * (1 / p) = 1 := mul_one_div_cancel (ne_of_gt hp_pos)
    rw [hexp1, hexp2, hexp3, rpow_one]
  rw [hlhs, hrhs] at hpow_inv
  exact hpow_inv

end R245
