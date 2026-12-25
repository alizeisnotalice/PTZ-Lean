import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Distribution.SchwartzSpace
import Mathlib.Tactic
/-! The Wigner integral uses the team's 2π convention and Lebesgue measure
on a real Euclidean space. Gaussian packets here have central height 1;
the dimension-dependent normalizing multiple is handled separately. -/
open MeasureTheory Complex
open scoped InnerProductSpace ComplexConjugate FourierTransform
noncomputable section
namespace PTZ.R506
abbrev Spatial (d : ℕ) := EuclideanSpace ℝ (Fin d)
variable {d : ℕ}
local notation "V" => Spatial d
local notation "π" => Real.pi

def wigner (f g : V → ℂ) (x ξ : V) : ℂ :=
  ∫ y : V, Complex.exp (((-2*π*⟪y,ξ⟫_ℝ : ℝ) : ℂ)*Complex.I) *
     f (x+(1/2:ℝ) • y) * conj (g (x-(1/2:ℝ) • y))

/-- The standard symmetric displacement of the height-one Gaussian. -/
def packet (a b t : V) : ℂ :=
  Complex.exp ((-(π : ℂ)) * (‖t-a‖:ℂ)^2 +
    ((2*π*⟪b,t-(1/2:ℝ) • a⟫_ℝ : ℝ):ℂ) * Complex.I)

private theorem parallelogram_half (X t : V) :
    ‖X+(1/2:ℝ) • t‖^2 + ‖X-(1/2:ℝ) • t‖^2 =
      2*‖X‖^2 + ‖t‖^2/2 := by
  rw [norm_add_sq_real,norm_sub_sq_real,norm_smul]
  norm_num; ring

def packetPhase (a b c e x ξ : V) : ℝ :=
  ⟪b-e,x⟫_ℝ - ⟪a-c,ξ⟫_ℝ - (1/2:ℝ)*⟪b,c⟫_ℝ + (1/2:ℝ)*⟪e,a⟫_ℝ

private theorem quadratic_at_shift (a c x t : V) :
    ‖x+(1/2:ℝ) • (t+(a-c))-a‖^2 + ‖x-(1/2:ℝ) • (t+(a-c))-c‖^2 =
      2*‖x-(1/2:ℝ) • (a+c)‖^2 + ‖t‖^2/2 := by
  have h₁ : x+(1/2:ℝ) • (t+(a-c))-a = x-(1/2:ℝ) • (a+c)+(1/2:ℝ) • t := by module
  have h₂ : x-(1/2:ℝ) • (t+(a-c))-c = x-(1/2:ℝ) • (a+c)-(1/2:ℝ) • t := by module
  rw [h₁,h₂,parallelogram_half]

private theorem phase_at_shift (a b c e x ξ t : V) :
    -⟪t+(a-c),ξ⟫_ℝ + ⟪b,x+(1/2:ℝ) • (t+(a-c))-(1/2:ℝ) • a⟫_ℝ
       - ⟪e,x-(1/2:ℝ) • (t+(a-c))-(1/2:ℝ) • c⟫_ℝ =
    packetPhase a b c e x ξ - ⟪t, ξ-(1/2:ℝ) • (b+e)⟫_ℝ := by
  simp only [packetPhase,inner_add_left,inner_sub_left,inner_add_right,inner_sub_right,
    real_inner_smul_right,real_inner_smul_left,real_inner_comm t b,real_inner_comm t e]
  ring

def envelope (a b c e x ξ : V) : ℂ :=
  Complex.exp (-2*(π:ℂ)*(‖x-(1/2:ℝ) • (a+c)‖ : ℂ)^2 +
    ((2*π*packetPhase a b c e x ξ : ℝ):ℂ)*Complex.I)

theorem shifted_integrand (a b c e x ξ t : V) :
    Complex.exp (((-2*π*⟪t+(a-c),ξ⟫_ℝ : ℝ):ℂ)*Complex.I) *
      packet a b (x+(1/2:ℝ) • (t+(a-c))) *
      conj (packet c e (x-(1/2:ℝ) • (t+(a-c)))) =
    envelope a b c e x ξ *
      (Complex.exp (((-2*π*⟪t,ξ-(1/2:ℝ) • (b+e)⟫_ℝ : ℝ):ℂ)*Complex.I) *
       Complex.exp (-((π:ℂ)/2)*(‖t‖:ℂ)^2)) := by
  unfold packet envelope
  simp only [← Complex.exp_conj, map_add, map_mul, map_neg, map_pow, Complex.conj_ofReal, Complex.conj_I]
  simp only [← Complex.exp_add]
  congr 1
  have hr := congrArg Complex.ofReal (quadratic_at_shift a c x t)
  have hi := congrArg Complex.ofReal (phase_at_shift a b c e x ξ t)
  push_cast at hr hi ⊢
  linear_combination -(π:ℂ)*hr + (2*(π:ℂ)*Complex.I)*hi

/-- Exact closed form of the complex cross Wigner transform, including all
phases for *two arbitrary* displaced packets. -/
theorem wigner_packets (a b c e x ξ : V) :
    wigner (packet a b) (packet c e) x ξ =
     envelope a b c e x ξ *
      (((π:ℂ) / ((π:ℂ)/2)) ^ (Module.finrank ℝ V / 2 : ℂ) *
        Complex.exp (-(π:ℂ)^2 * (‖ξ-(1/2:ℝ) • (b+e)‖:ℂ)^2 / ((π:ℂ)/2))) := by
  unfold wigner
  rw [← integral_add_right_eq_self _ (a-c)]
  simp_rw [shifted_integrand]
  rw [integral_const_mul]
  congr 1
  have h := fourierIntegral_gaussian_innerProductSpace
    (b := (π:ℂ)/2) (by simpa using half_pos Real.pi_pos) (ξ-(1/2:ℝ) • (b+e))
  simpa only [Real.fourierIntegral_eq',smul_eq_mul] using h

end PTZ.R506
