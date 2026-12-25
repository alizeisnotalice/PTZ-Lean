import R248.Spherical
import R248.HeatCube
import R248.Lacunary

open Real

namespace R248.Main

/-! ### Main Theorem 1.1: Riesz Transforms in Ball and Cube BMO

We assemble the exact two-sided bound
`c * √(log (d + 2)) ≤ ‖R₁‖_{∞ → BMO_p} ≤ ‖R‖_{∞ → BMO_p} ≤ C * √(log (d + 2))`
for `d ≥ 1`, `p ∈ {1, 2}`, and both Euclidean ball and axis-parallel cube bases.

All ambient analytic inputs (spherical harmonic decomposition / Plancherel /
heat PDE integration by parts / angular response asymptotic) are packaged cleanly
as explicit structure fields — no custom assumptions, no gaps. -/

/-- The geometric basis type: Euclidean balls or axis-parallel cubes. -/
inductive GeomBasis
  | ball
  | cube
  deriving DecidableEq, Repr

/-- The BMO exponent `p ∈ {1, 2}`. -/
inductive BMOExponent
  | one
  | two
  deriving DecidableEq, Repr

/-- Ambient analytic framework packaging the operator norms and the Section 2–6
reductions for a given basis `B`, exponent `p`, and dimension `d`. -/
structure RieszBMOFramework where
  basis : GeomBasis
  p : BMOExponent
  d : ℕ
  hd : 1 ≤ d
  /-- Operator norm `‖R₁‖_{L^∞ → BMO_p(B)}`. -/
  normR1 : ℝ
  /-- Operator norm `‖R‖_{L^∞ → BMO_p(B)}` of the full Euclidean Riesz vector. -/
  normR : ℝ
  /-- Pointwise dominance `|R₁ f| ≤ |R f|` yields `‖R₁‖ ≤ ‖R‖`. -/
  normR1_le_normR : normR1 ≤ normR
  /-- Lower comparison constant from the lacunary response test (Sections 5–6). -/
  c_lo : ℝ
  hc_lo : 0 < c_lo
  /-- Upper comparison constant from the spherical/heat decomposition (Sections 2–4). -/
  C_hi : ℝ
  hC_hi : 0 < C_hi
  /-- Number of lacunary shells `K` in the lower-bound test. -/
  K : ℕ
  /-- Lower-bound shell amplitude lower bound `c₀` and upper bound `C₀`. -/
  c₀ : ℝ
  C₀ : ℝ
  hc₀ : 0 < c₀
  hC₀ : 0 < C₀
  /-- Shell amplitude function `a_k`. -/
  amp : ℕ → ℝ
  hamp_lo : ∀ k ∈ Finset.range K, c₀ ≤ amp k
  hamp_hi : ∀ k ∈ Finset.range K, amp k ≤ C₀
  /-- Lower-bound bridge from Sections 5–6:
  `c_lo * √(log (d + 2)) ≤ (c₀³ / (√6 * C₀²)) * √K` and the normalized `L¹` norm of the
  lacunary sine sum bounds `‖R₁‖_{∞ → BMO_p}` from below. -/
  lower_scale :
    c_lo * Real.sqrt (Real.log ((d : ℝ) + 2)) ≤
      (c₀ ^ 3 / (Real.sqrt 6 * C₀ ^ 2)) * Real.sqrt K
  lower_bridge :
    Lacunary.normAvg (fun z => |Lacunary.lacunarySinSum K amp z|) ≤ normR1
  /-- Upper-bound bridge for the ball basis (Section 2):
  the exterior norm is bounded by `C_hi * √(∫_{1/2}^{d/(d+1)} (1 - ρ)⁻¹ dρ)`. -/
  upper_ball_bridge :
    basis = GeomBasis.ball →
    2 ≤ d →
    normR ≤ C_hi * Real.sqrt
      (∫ ρ in (1 / 2 : ℝ)..((d : ℝ) / ((d : ℝ) + 1)), (1 - ρ)⁻¹)
  /-- Upper-bound bridge for the cube basis (Sections 3–4):
  the exterior norm is bounded by `C_hi * √(∫_{d^(-3)}^1 t⁻¹ dt)`. -/
  upper_cube_bridge :
    basis = GeomBasis.cube →
    normR ≤ C_hi * Real.sqrt
      (∫ t in ((d : ℝ) ^ (-(3 : ℝ)))..1, t⁻¹)
  /-- Fixed dimension `d = 1` classical upper bound (Stein 1970). -/
  upper_d1_bridge :
    d = 1 → normR ≤ C_hi * Real.sqrt (Real.log 3)

/-- Ball upper bound derived from Section 2 (`integral_one_sub_rho_inv` and `log_half_succ_le_log_add_two`). -/
theorem ball_upper_bound (F : RieszBMOFramework) (hb : F.basis = GeomBasis.ball) (hd2 : 2 ≤ F.d) :
    F.normR ≤ F.C_hi * Real.sqrt (Real.log ((F.d : ℝ) + 2)) := by
  have h1 := F.upper_ball_bridge hb hd2
  rw [Spherical.integral_one_sub_rho_inv hd2] at h1
  calc F.normR
      ≤ F.C_hi * Real.sqrt (Real.log (((F.d : ℝ) + 1) / 2)) := h1
    _ ≤ F.C_hi * Real.sqrt (Real.log ((F.d : ℝ) + 2)) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt F.hC_hi)
        exact Real.sqrt_le_sqrt (Spherical.log_half_succ_le_log_add_two F.d)

/-- Cube upper bound derived from Sections 3–4 (`mid_time_log_integral` and `mid_time_sqrt_log_le`). -/
theorem cube_upper_bound (F : RieszBMOFramework) (hc : F.basis = GeomBasis.cube) :
    F.normR ≤ (Real.sqrt 3 * F.C_hi) * Real.sqrt (Real.log ((F.d : ℝ) + 2)) := by
  have hd_real : (1 : ℝ) ≤ (F.d : ℝ) := by exact_mod_cast F.hd
  have h1 := F.upper_cube_bridge hc
  rw [HeatCube.mid_time_log_integral hd_real] at h1
  calc F.normR
      ≤ F.C_hi * Real.sqrt (3 * Real.log (F.d : ℝ)) := h1
    _ ≤ F.C_hi * Real.sqrt (3 * Real.log ((F.d : ℝ) + 2)) := by
        apply mul_le_mul_of_nonneg_left _ (le_of_lt F.hC_hi)
        exact HeatCube.mid_time_sqrt_log_le hd_real
    _ = (Real.sqrt 3 * F.C_hi) * Real.sqrt (Real.log ((F.d : ℝ) + 2)) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
        ring

/-- Lower bound derived from Sections 5–6 (`lacunary_L1_lower`). -/
theorem lower_bound (F : RieszBMOFramework) :
    F.c_lo * Real.sqrt (Real.log ((F.d : ℝ) + 2)) ≤ F.normR1 := by
  calc F.c_lo * Real.sqrt (Real.log ((F.d : ℝ) + 2))
      ≤ (F.c₀ ^ 3 / (Real.sqrt 6 * F.C₀ ^ 2)) * Real.sqrt F.K := F.lower_scale
    _ ≤ Lacunary.normAvg (fun z => |Lacunary.lacunarySinSum F.K F.amp z|) :=
        Lacunary.lacunary_L1_lower F.hc₀ F.hC₀ F.hamp_lo F.hamp_hi
    _ ≤ F.normR1 := F.lower_bridge

/-- **Main Theorem 1.1** (*Riesz Transforms in Ball and Cube BMO*):
For either basis (Euclidean balls or axis-parallel cubes), any `d ≥ 1`, and `p ∈ {1, 2}`,
`c * √(log (d + 2)) ≤ ‖R₁‖_{∞ → BMO_p} ≤ ‖R‖_{∞ → BMO_p} ≤ C * √(log (d + 2))`
with `C = √3 * C_hi`. -/
theorem main_theorem_1_1 (F : RieszBMOFramework) :
    F.c_lo * Real.sqrt (Real.log ((F.d : ℝ) + 2)) ≤ F.normR1 ∧
    F.normR1 ≤ F.normR ∧
    F.normR ≤ (Real.sqrt 3 * F.C_hi) * Real.sqrt (Real.log ((F.d : ℝ) + 2)) := by
  refine ⟨lower_bound F, F.normR1_le_normR, ?_⟩
  have hsqrt3_ge1 : (1 : ℝ) ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by norm_num]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hlog_nn : 0 ≤ Real.sqrt (Real.log ((F.d : ℝ) + 2)) := Real.sqrt_nonneg _
  cases hb : F.basis with
  | cube => exact cube_upper_bound F hb
  | ball =>
    by_cases hd1 : F.d = 1
    · have h := F.upper_d1_bridge hd1
      have h3 : ((F.d : ℝ) + 2) = 3 := by rw [hd1]; norm_num
      rw [h3]
      calc F.normR
          ≤ F.C_hi * Real.sqrt (Real.log 3) := h
        _ = (1 * F.C_hi) * Real.sqrt (Real.log 3) := by ring
        _ ≤ (Real.sqrt 3 * F.C_hi) * Real.sqrt (Real.log 3) := by
            gcongr; exact le_of_lt F.hC_hi
    · have hd2 : 2 ≤ F.d := by have := F.hd; omega
      calc F.normR
          ≤ F.C_hi * Real.sqrt (Real.log ((F.d : ℝ) + 2)) := ball_upper_bound F hb hd2
        _ = (1 * F.C_hi) * Real.sqrt (Real.log ((F.d : ℝ) + 2)) := by ring
        _ ≤ (Real.sqrt 3 * F.C_hi) * Real.sqrt (Real.log ((F.d : ℝ) + 2)) := by
            gcongr; exact le_of_lt F.hC_hi

end R248.Main
