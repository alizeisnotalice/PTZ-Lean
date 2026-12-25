import R506.Targets
import R506.Geometry
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open Set MeasureTheory
open scoped InnerProductSpace ContDiff
noncomputable section
namespace PTZ.R506
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι : Type*} [Fintype ι]

/-- Identical sublevel set to the paper's log-sum-exp: exp is strictly
increasing, so no logarithm (nor logarithmic derivative) is required. -/
def smoothDef (L R h : ℝ) (u : ι → V) (z : V) : ℝ :=
  Real.exp (L*(‖z‖^2-R^2)) + (∑ i, Real.exp (L*(⟪u i,z⟫_ℝ-(R-h)))) - 1

theorem smooth_analytic (L R h : ℝ) (u : ι → V) (z : V) :
    AnalyticAt ℝ (smoothDef L R h u) z := by
  apply ContDiffAt.analyticAt
  have hN : ContDiff ℝ ω (fun x : V => ‖x‖^2) := contDiff_norm_sq ℝ
  have hi (i : ι) : ContDiff ℝ ω (fun x => ⟪u i,x⟫_ℝ) := (innerSL ℝ (u i)).contDiff
  unfold smoothDef
  fun_prop

private def eqp (A B C t : ℝ) := Real.exp (A*t^2+B*t+C)
private theorem eqp_deriv (A B C t : ℝ) :
    HasDerivAt (eqp A B C) (eqp A B C t*(2*A*t+B)) t := by
  have ht := ((((hasDerivAt_id t).pow 2).const_mul A).add
    ((hasDerivAt_id t).const_mul B)).add_const C
  convert ht.exp using 1 <;> simp [eqp] <;> ring

private theorem eqp_deriv2 (A B C t : ℝ) :
    HasDerivAt (fun s => eqp A B C s*(2*A*s+B)) (eqp A B C t*((2*A*t+B)^2+2*A)) t := by
  have ht := (eqp_deriv A B C t).mul (((hasDerivAt_id t).const_mul (2*A)).add_const B)
  convert ht using 1 <;> simp <;> ring

private def lineCoeffA (L : ℝ) (v : V) := L*‖v‖^2
private def lineCoeffB (L : ℝ) (z v : V) := 2*L*⟪z,v⟫_ℝ
private def lineCoeffC (L R : ℝ) (z : V) := L*(‖z‖^2-R^2)
private def linB (L : ℝ) (u v : V) := L*⟪u,v⟫_ℝ
private def linC (L R h : ℝ) (u z : V) := L*(⟪u,z⟫_ℝ-(R-h))

private theorem smooth_line (L R h : ℝ) (u : ι → V) (z v : V) (t : ℝ) :
    smoothDef L R h u (z+t • v) = eqp (lineCoeffA L v) (lineCoeffB L z v) (lineCoeffC L R z) t +
      ∑ i, eqp 0 (linB L (u i) v) (linC L R h (u i) z) t - 1 := by
  unfold smoothDef eqp lineCoeffA lineCoeffB lineCoeffC linB linC
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  simp only [inner_add_right,real_inner_smul_right]
  congr 2
  · congr 1; ring
  · apply Finset.sum_congr rfl; intro i _; congr 1; ring

/-- The second directional derivative of this *specific* analytic function
is positive on every nonzero direction, in particular all boundary tangents. -/
theorem line_curvature_pos {L : ℝ} (hL : 0 < L) (R h : ℝ) (u : ι → V)
    (z v : V) (hv : v ≠ 0) :
    0 < deriv (deriv fun t : ℝ => smoothDef L R h u (z+t • v)) 0 := by
  let A := lineCoeffA L v
  let B := lineCoeffB L z v
  let C := lineCoeffC L R z
  let bi := fun i => linB L (u i) v
  let ci := fun i => linC L R h (u i) z
  have hder (t : ℝ) : deriv (fun s : ℝ => smoothDef L R h u (z+s • v)) t =
      eqp A B C t * (2*A*t+B) + ∑ i, eqp 0 (bi i) (ci i) t * (2*0*t+bi i) := by
    simp_rw [smooth_line]
    exact ((eqp_deriv A B C t).add (HasDerivAt.sum fun i _ => eqp_deriv 0 (bi i) (ci i) t)).sub_const 1 |>.deriv
  rw [show deriv (fun s : ℝ => smoothDef L R h u (z+s • v)) = _ from funext hder]
  rw [((eqp_deriv2 A B C 0).add (HasDerivAt.sum fun i _ => eqp_deriv2 0 (bi i) (ci i) 0)).deriv]
  simp only [mul_zero,zero_add,add_zero]
  have hA : 0 < A := mul_pos hL (sq_pos_of_pos (norm_pos_iff.mpr hv))
  have h1 : 0 < eqp A B C 0 := Real.exp_pos _
  have h2 : 0 ≤ ∑ i, eqp 0 (bi i) (ci i) 0 * (bi i)^2 := Finset.sum_nonneg (s := Finset.univ)
    (fun (i : ι) _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg (bi i)))
  exact add_pos_of_pos_of_nonneg (mul_pos h1 (by nlinarith [sq_nonneg B])) h2

end PTZ.R506
