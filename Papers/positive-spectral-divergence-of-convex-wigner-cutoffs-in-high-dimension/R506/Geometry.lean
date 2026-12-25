import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic
open scoped InnerProductSpace
open Set
namespace PTZ.R506
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The deleted part of the actual ambient Euclidean closed ball at a unit normal. -/
def cap (R h : ℝ) (u : V) : Set V :=
  Metric.closedBall 0 R ∩ {z | R - h < ⟪u,z⟫_ℝ}

theorem cap_sq_dist {R h : ℝ} {u z : V} (hR : 0 < R) (hu : ‖u‖ = 1)
    (hz : z ∈ cap R h u) : ‖z - R • u‖ ^ 2 < 2 * R * h := by
  obtain ⟨hz1,hz2⟩ := hz
  have hzball : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall] using hz1
  change R - h < ⟪u,z⟫_ℝ at hz2
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm u z,norm_smul,
      Real.norm_eq_abs, abs_of_pos hR,hu,mul_one]
  nlinarith [mul_lt_mul_of_pos_left hz2 hR,
    mul_self_le_mul_self (norm_nonneg z) hzball]

/-- A signed direction at a half-integer, perturbed by at most one sixth, has
cosine ≤ -1/2. No assumption is made about the absolute value of the integer. -/
theorem negative_fringe (t : ℝ) (n : ℤ) (h : |t - ((n:ℝ) + 1/2)| ≤ 1/6) :
    Real.cos (2 * Real.pi * t) ≤ -(1/2:ℝ) := by
  let q : ℝ := t - ((n:ℝ) + 1/2)
  have step : 2 * Real.pi * t = (2 * Real.pi * q + Real.pi) + (n:ℝ) * (2 * Real.pi) := by dsimp [q]; ring
  rw [step,Real.cos_add_int_mul_two_pi,Real.cos_add_pi]
  have hb : |2 * Real.pi * q| ≤ Real.pi/3 := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    calc
      _ ≤ 2 * Real.pi * (1/6) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have lo := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (2*Real.pi*q))
    (by linarith [Real.pi_pos] : Real.pi / 3 ≤ Real.pi) hb
  rw [Real.cos_pi_div_three, Real.cos_abs] at lo
  linarith

def cutBody {ι : Type*} (R h : ℝ) (u : ι → V) : Set V :=
  Metric.closedBall 0 R ∩ ⋂ i, {z | ⟪u i,z⟫_ℝ ≤ R - h}

theorem cutBody_sandwich {ι : Type*} (R h : ℝ) (hh : 0 ≤ h) (u : ι → V)
    (hu : ∀ i, ‖u i‖ = 1) :
    Metric.closedBall (0:V) (R-h) ⊆ cutBody R h u ∧
    cutBody R h u ⊆ Metric.closedBall 0 R := by
  constructor
  · intro z hz
    have hn : ‖z‖ ≤ R-h := by simpa [Metric.mem_closedBall] using hz
    refine ⟨?_,Set.mem_iInter.mpr ?_⟩
    · simp [Metric.mem_closedBall]; linarith
    · intro i
      change ⟪u i,z⟫_ℝ ≤ R-h
      calc
        _ ≤ ‖u i‖*‖z‖ := real_inner_le_norm _ _
        _ ≤ _ := by simpa [hu] using hn
  · exact Set.inter_subset_left

theorem cutBody_compact {ι : Type*} [FiniteDimensional ℝ V] (R h : ℝ) (u : ι → V) :
    IsCompact (cutBody R h u) := by
  apply (isCompact_closedBall (0:V) R).inter_right
  apply isClosed_iInter; intro i
  exact isClosed_le (continuous_const.inner continuous_id) continuous_const

theorem cutBody_convex {ι : Type*} (R h : ℝ) (u : ι → V) : Convex ℝ (cutBody R h u) := by
  apply (convex_closedBall (0:V) R).inter
  apply convex_iInter; intro i
  intro x hx y hy a b ha hb hab
  change ⟪u i,a • x + b • y⟫_ℝ ≤ R-h
  change ⟪u i,x⟫_ℝ ≤ R-h at hx
  change ⟪u i,y⟫_ℝ ≤ R-h at hy
  rw [inner_add_right,real_inner_smul_right,real_inner_smul_right]
  calc
    _ ≤ a*(R-h)+b*(R-h) := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = _ := by rw [← add_mul,hab,one_mul]

end PTZ.R506
