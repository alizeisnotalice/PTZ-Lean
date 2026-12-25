import R506.Wigner
import R506.Geometry
open MeasureTheory Complex
open scoped InnerProductSpace
noncomputable section
namespace PTZ.R506
variable {d : ℕ}
local notation "V" => Spatial d
local notation "π" => Real.pi

/-- Cross-Wigner amplitude factor for the height-one packet. -/
def peak (d : ℕ) : ℝ := 2 ^ ((d:ℝ)/2)
theorem peak_pos (d : ℕ) : 0 < peak d := Real.rpow_pos_of_pos (by norm_num) _

theorem wigner_packets_re (a b c e x ξ : V) :
  (wigner (packet a b) (packet c e) x ξ).re =
    peak d * Real.exp (-2*π*(‖x-(1/2:ℝ) • (a+c)‖^2 + ‖ξ-(1/2:ℝ) • (b+e)‖^2)) *
     Real.cos (2*π*packetPhase a b c e x ξ) := by
  rw [wigner_packets]
  have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have sc : (π:ℂ)/((π:ℂ)/2) = 2 := by field_simp
  have dimc : (2:ℂ) ^ (Module.finrank ℝ V / 2 : ℂ) = (peak d : ℂ) := by
    unfold peak
    rw [Complex.ofReal_cpow (by norm_num)]
    simp [Spatial,finrank_euclideanSpace]
  have ga (t:ℝ) : -(π:ℂ)^2 * (t:ℂ)^2 / ((π:ℂ)/2) =
      (-2*π*t^2:ℝ) := by push_cast; field_simp; ring
  have ga' (t:ℝ) : -2*(π:ℂ)*(t:ℂ)^2 = ((-2*π*t^2:ℝ):ℂ) := by push_cast; ring
  rw [sc,dimc,ga,←Complex.ofReal_exp,envelope,ga',Complex.exp_add,←Complex.ofReal_exp]
  rw [show (-2*π*(‖x-(1/2:ℝ) • (a+c)‖^2 + ‖ξ-(1/2:ℝ) • (b+e)‖^2)) =
       (-2*π*‖x-(1/2:ℝ) • (a+c)‖^2) + (-2*π*‖ξ-(1/2:ℝ) • (b+e)‖^2) by ring,
       Real.exp_add]
  simp only [← Complex.ofReal_exp, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, Complex.exp_ofReal_mul_I_re]; ring

theorem wigner_diag_nonneg (a b x ξ : V) :
    0 ≤ (wigner (packet a b) (packet a b) x ξ).re := by
  have hz : packetPhase a b a b x ξ = 0 := by simp [packetPhase] <;> ring
  rw [wigner_packets_re,hz]; simp only [mul_zero,Real.cos_zero,mul_one]; exact mul_nonneg (peak_pos d).le (Real.exp_pos _).le

theorem central_phase (a b x ξ : V) :
    packetPhase (0:V) 0 a b x ξ = ⟪a,ξ⟫_ℝ - ⟪b,x⟫_ℝ := by
  simp [packetPhase]; ring

/-- A uniform signed strictly negative pointwise bound on the true transform,
not on its modulus, in the selected halves of the interference fringe. -/
theorem central_fringe (a b x ξ : V) (n : ℤ)
    (near : ‖x-(1/2:ℝ) • a‖^2 + ‖ξ-(1/2:ℝ) • b‖^2 ≤ 1)
    (hph : |(⟪a,ξ⟫_ℝ - ⟪b,x⟫_ℝ) - ((n:ℝ)+1/2)| ≤ 1/6) :
    (wigner (packet 0 0) (packet a b) x ξ).re ≤ -(peak d * Real.exp (-2*π) / 2) := by
  rw [wigner_packets_re,central_phase]; simp only [zero_add]
  have hc := negative_fringe _ n hph
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left near (by linarith [Real.pi_pos] : -2*π ≤ 0))
  rw [mul_one] at he
  have hpk := peak_pos d
  have pos := Real.exp_pos (-2*π*(‖x-(1/2:ℝ) • a‖^2 + ‖ξ-(1/2:ℝ) • b‖^2))
  calc
    _ ≤ peak d * Real.exp _ * (-(1/2:ℝ)) := mul_le_mul_of_nonneg_left hc (mul_nonneg hpk.le pos.le)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left he hpk.le]

theorem packet_mass (a b : V) :
    ∫ t : V, ‖packet a b t‖ ^ 2 = (1/2:ℝ)^((d:ℝ)/2) := by
  have ht (t:V) : ‖packet a b t‖^2 = Real.exp (-(2*π)*‖t-a‖^2) := by
    simp [packet,Complex.norm_exp,Complex.add_re,Complex.mul_re,← Complex.ofReal_pow] <;>
      rw [sq,← Real.exp_add] <;> congr 1 <;> ring
  simp_rw [ht]
  rw [MeasureTheory.integral_sub_right_eq_self (fun t : V => Real.exp (-(2*π)*‖t‖^2)) a]
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
  rw [show π / (2*π) = (1/2:ℝ) by field_simp [Real.pi_ne_zero]; ring]
  simp [Spatial,finrank_euclideanSpace]

end PTZ.R506
