import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Finite sign algebra behind deleting the portion of a convex cutoff attached to
each positive sign. The sample space here is the *entire* Boolean cube. -/
open scoped BigOperators
namespace PTZ.R506
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Signs (ι : Type*) := ι → Bool

def sign (s : Signs ι) (j : ι) : ℝ := if s j then 1 else -1
def del (s : Signs ι) (j : ι) : ℝ := if s j then 1 else 0
def flip (j : ι) (s : Signs ι) : Signs ι :=
  fun i => if i = j then !(s i) else s i

private theorem flip_invol (j : ι) : Function.Involutive (flip j) := by
  intro s; funext i; by_cases h : i=j <;> simp [flip,h]
def flipEquiv (j : ι) : Signs ι ≃ Signs ι :=
  ⟨flip j, flip j, flip_invol j, flip_invol j⟩

@[simp] theorem sign_flip_self (s : Signs ι) (j : ι) :
    sign (flip j s) j = -sign s j := by cases h : s j <;> simp [flip,sign,h]
@[simp] theorem sign_flip_other (s : Signs ι) {i j : ι} (h : i ≠ j) :
    sign (flip j s) i = sign s i := by simp [flip,sign,h]
@[simp] theorem del_flip_other (s : Signs ι) {i j : ι} (h : i ≠ j) :
    del (flip j s) i = del s i := by simp [flip,del,h]

theorem sum_zero_flip (F : Signs ι → ℝ) (j : ι)
    (h : ∀ s, F (flip j s) = - F s) : ∑ s, F s = 0 := by
  have e := (flipEquiv j).sum_comp F
  change (∑ s, F (flip j s)) = ∑ s, F s at e
  simp_rw [h] at e
  rw [Finset.sum_neg_distrib] at e
  linarith

theorem sum_sign (j : ι) : ∑ s : Signs ι, sign s j = 0 :=
  sum_zero_flip _ j (fun s => sign_flip_self s j)

theorem sum_sign_del_of_ne (j i : ι) (h : i ≠ j) :
    ∑ s : Signs ι, sign s j * del s i = 0 := by
  apply sum_zero_flip _ j
  intro s; simp [h]

theorem twice_sum_sign_del_self (j : ι) :
    2 * (∑ s : Signs ι, sign s j * del s j) = Fintype.card (Signs ι) := by
  have eqn (s : Signs ι) : 2 * (sign s j * del s j) = 1 + sign s j := by
    cases h : s j <;> simp [sign,del,h] <;> norm_num
  rw [Finset.mul_sum]
  simp_rw [eqn]
  simp [Finset.sum_add_distrib,sum_sign]

theorem sum_sign_pair_of_ne (j k : ι) (h : j ≠ k) :
    ∑ s : Signs ι, sign s j * sign s k = 0 := by
  apply sum_zero_flip _ j
  intro s; simp [Ne.symm h]

theorem sum_sign_pair_del (j k i : ι) (h : j ≠ k) :
    ∑ s : Signs ι, sign s j * sign s k * del s i = 0 := by
  by_cases hij : i=j
  · subst i; apply sum_zero_flip _ k
    intro s; simp [h]
  · apply sum_zero_flip _ j
    intro s; simp [Ne.symm h,hij]

/-- A finite expectation comparison selects an actual positive-norm sample.
Zero denominators must have zero numerator; no pointwise Gram bound is required. -/
theorem select_quotient {Ω : Type*} [Fintype Ω] (Y Z : Ω → ℝ) (a : ℝ)
    (hz : ∀ s, 0 ≤ Z s) (h0 : ∀ s, Z s = 0 → Y s = 0)
    (hex : ∃ s, 0 < Z s) (h : a * (∑ s, Z s) ≤ ∑ s, Y s) :
    ∃ s, 0 < Z s ∧ a ≤ Y s / Z s := by
  classical
  by_contra! hc
  have hn (s : Ω) : Y s ≤ a * Z s := by
    by_cases hs : 0 < Z s
    · exact le_of_lt ((div_lt_iff₀ hs).mp (hc s hs))
    · have he := le_antisymm (le_of_not_gt hs) (hz s); simp [he,h0 s he]
  obtain ⟨s,hs⟩ := hex
  have hh := Finset.sum_lt_sum (s := Finset.univ) (fun t _ => hn t)
    ⟨s, Finset.mem_univ _, (div_lt_iff₀ hs).mp (hc s hs)⟩
  rw [← Finset.mul_sum] at hh
  exact (not_lt_of_ge h) hh

end PTZ.R506
