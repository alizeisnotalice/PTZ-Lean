import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace AcuteSets

/-- Exact rational minorant for the first secant excess in the paper. -/
theorem sqrt_excess_minorant {z : ℝ} (hz : 0≤z) :
    2*z/(4+z)≤Real.sqrt (1+z)-1 := by
  have hden : 0<4+z := by positivity
  have h : 0≤1+2*z/(4+z) := by positivity
  have he : (1+z)-(1+2*z/(4+z))^2=z^3/(4+z)^2 := by
    field_simp [hden.ne'] <;> ring
  have hsq : (1+2*z/(4+z))^2 ≤ 1+z := by
    have hpos : 0≤z^3/(4+z)^2 := by positivity
    linarith
  have hroot : (1+2*z/(4+z))≤Real.sqrt (1+z) := by
    apply (sq_le_sq₀ h (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity : 0≤1+z)]
    exact hsq
  linarith

/-- Exact quadratic minorant for the second secant excess. The residual
is a sum of nonnegative monomials, not a numerical approximation. -/
theorem reciprocal_sqrt_minorant {v : ℝ} (hv : 0≤v) (hv1 : v<1) :
    1+v/2+3*v^2/8≤(Real.sqrt (1-v))⁻¹ := by
  let p := 1+v/2+3*v^2/8
  have hp : 0≤p := by dsimp [p]; positivity
  have hr : 0<Real.sqrt (1-v) := Real.sqrt_pos.2 (by linarith)
  have he : 1-p^2*(1-v)=5*v^3/8+15*v^4/64+9*v^5/64 := by dsimp [p]; ring
  have hs : p^2*(1-v)≤1 := by
    have h : 0≤5*v^3/8+15*v^4/64+9*v^5/64 := by positivity
    exact sub_nonneg.mp (he.symm ▸ h)
  have h1 : p*Real.sqrt (1-v)≤1 := by
    apply (sq_le_sq₀ (mul_nonneg hp hr.le) (by norm_num : (0:ℝ)≤1)).mp
    rw [mul_pow,Real.sq_sqrt (by linarith : 0≤1-v),one_pow]
    exact hs
  change p≤(Real.sqrt (1-v))⁻¹
  rw [←one_div]
  exact (le_div_iff₀ hr).mpr h1

/-- The paper's strict second-moment denominator at the exact density
threshold 1999/2000, for all admissible densities. -/
theorem variance_denominator {ρ : ℝ} (hρ : (1999/2000:ℝ)≤ρ) :
    8*(4/ρ-ρ)<2403/100 := by
  have hpos : 0<ρ := by linarith
  have hInv : 4/ρ≤4/(1999/2000:ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hρ
  linarith

end AcuteSets
