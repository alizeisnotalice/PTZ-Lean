import R506.CapVolume
import Mathlib.Algebra.Order.Floor.Semiring
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace PTZ.R506
abbrev Coordinates (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- Chart over the last k coordinates on the actual Euclidean sphere. -/
def sphereChart {k : ℕ} (R : ℝ) (v : Coordinates k) : Coordinates (k+1) :=
  (WithLp.equiv 2 _).symm (Fin.cons (Real.sqrt (R^2-‖v‖^2)) (fun i => v i))
@[simp] theorem chart_zero {k : ℕ} (R : ℝ) (v : Coordinates k) :
    sphereChart R v 0 = Real.sqrt (R^2-‖v‖^2) := rfl
@[simp] theorem chart_succ {k : ℕ} (R : ℝ) (v : Coordinates k) (i : Fin k) :
    sphereChart R v i.succ = v i := rfl

theorem chart_on_sphere {k : ℕ} {R : ℝ} (v : Coordinates k) (hv : ‖v‖ ≤ R) :
    ‖sphereChart R v‖ = R := by
  have hR := (norm_nonneg _).trans hv
  have he : ‖sphereChart R v‖^2 = R^2 := by
    rw [PiLp.norm_sq_eq_of_L2,Fin.sum_univ_succ,chart_zero, Real.norm_eq_abs,sq_abs,
      Real.sq_sqrt (by nlinarith [mul_self_le_mul_self (norm_nonneg v) hv])]
    simp_rw [chart_succ]
    rw [← PiLp.norm_sq_eq_of_L2]; ring
  nlinarith [norm_nonneg (sphereChart R v)]

theorem chart_sep {k : ℕ} (R : ℝ) (v w : Coordinates k) (i : Fin k) :
   |v i - w i| ≤ ‖sphereChart R v - sphereChart R w‖ := by
  simpa using PiLp.norm_apply_le (sphereChart R v - sphereChart R w) i.succ

def grid {k N : ℕ} (step : ℝ) (offset : Fin k → ℝ) (a : Fin k → Fin N) :
    Coordinates k := (WithLp.equiv 2 _).symm (fun i => step*((a i : ℕ) + offset i : ℝ))
@[simp] theorem grid_apply {k N : ℕ} (step : ℝ) (offset : Fin k → ℝ)
    (a : Fin k → Fin N) (i : Fin k) : (grid step offset a) i = step*((a i : ℕ)+offset i:ℝ) := rfl

theorem grid_on_sphere_sep {k N : ℕ} {step : ℝ} (hp : 0 ≤ step) (offset : Fin k → ℝ)
    {a b : Fin k → Fin N} (hab : a ≠ b) (R : ℝ) :
    step ≤ ‖sphereChart R (grid step offset a) - sphereChart R (grid step offset b)‖ := by
  obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := by by_contra! hn; exact hab (funext hn)
  have hz : 1 ≤ |((a i : ℕ) : ℝ) - ((b i : ℕ) : ℝ)| := by
    have hil : (a i : ℕ) ≠ (b i : ℕ) := by simpa [Fin.ext_iff] using hi
    rcases lt_or_gt_of_ne hil with hlt|hgt
    · have hle : (a i : ℕ)+1 ≤ (b i : ℕ) := hlt
      have hh : ((a i : ℕ):ℝ)+1 ≤ ((b i : ℕ):ℝ) := by exact_mod_cast hle
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hle : (b i : ℕ)+1 ≤ (a i : ℕ) := hgt
      have hh : ((b i : ℕ):ℝ)+1 ≤ ((a i : ℕ):ℝ) := by exact_mod_cast hle
      rw [abs_of_nonneg (by linarith)]; linarith
  apply le_trans _ (chart_sep R _ _ i)
  rw [grid_apply,grid_apply,← mul_sub,add_sub_add_right_eq_sub,abs_mul,abs_of_nonneg hp]
  simpa using mul_le_mul_of_nonneg_left hz hp

theorem grid_norm_sq {k N : ℕ} {s : ℝ} (hs : 0 ≤ s) (off : Fin k → ℝ)
    (hoff : ∀ i, 0 ≤ off i ∧ off i ≤ 1) (a : Fin k → Fin N) :
    ‖grid s off a‖^2 ≤ (k:ℝ)*(s*N)^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  have hi (i : Fin k) : ‖grid s off a i‖^2 ≤ (s*N)^2 := by
    rw [grid_apply,Real.norm_eq_abs,sq_abs]
    have h1 : ((a i : ℕ):ℝ)+1 ≤ N := by exact_mod_cast (a i).isLt
    have h2 : ((a i : ℕ):ℝ) + off i ≤ N := by linarith [(hoff i).2]
    have h3 := mul_le_mul_of_nonneg_left h2 hs
    have h4 : 0 ≤ s * (((a i : ℕ):ℝ) + off i) := by have := (hoff i).1; positivity
    simpa [pow_two] using mul_self_le_mul_self h4 h3
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)

theorem grid_count_lower (k : ℕ) {t : ℝ} (ht : 2 ≤ t) :
    (t/2)^k ≤ (Fintype.card (Fin k → Fin ⌊t⌋₊) : ℝ) := by
  simp only [Fintype.card_fun, Fintype.card_fin,Nat.cast_pow]
  apply pow_le_pow_left₀ (by linarith)
  linarith [Nat.lt_floor_add_one t]

end PTZ.R506
