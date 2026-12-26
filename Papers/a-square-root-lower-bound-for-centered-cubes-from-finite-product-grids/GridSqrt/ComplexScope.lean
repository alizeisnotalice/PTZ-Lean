import GridSqrt.Defs
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.Complex.Norm

/-! Literal real/complex L¹ scalar correspondence for the centered
maximal weak constant. No restriction to real test functions changes
the original best constant. Draft only, awaiting pinned compiler. -/
noncomputable section
namespace GridSqrt
open MeasureTheory Set
open scoped ENNReal

def complexFunctionAverage {n : ℕ} (f : Point n→ℂ) (b : ℝ) (x : Point n) : ℝ≥0∞ :=
  ENNReal.ofReal ((∫ y in cube b x, ‖f y‖ ∂volume)/b^n)

def complexMaximal {n : ℕ} (f : Point n→ℂ) (x : Point n) : ℝ≥0∞ :=
  ⨆ (b : ℝ) (_ : 0<b),complexFunctionAverage f b x

def complexWeakAdmissible (n : ℕ) (C : ℝ≥0∞) : Prop :=
  ∀ f : Point n→ℂ, Integrable f volume →
    ∀ lam : ℝ,0<lam →
      ENNReal.ofReal lam*volume {x | ENNReal.ofReal lam<complexMaximal f x}
      ≤ C*ENNReal.ofReal (∫ x,‖f x‖ ∂volume)

theorem complexMaximal_norm {n : ℕ} (f : Point n→ℂ) (x : Point n) :
    complexMaximal f x=maximal (fun y=>‖f y‖) x := by
  simp only [complexMaximal,maximal,complexFunctionAverage,functionAverage,
    abs_of_nonneg (norm_nonneg _)]

theorem complexMaximal_ofReal {n : ℕ} (f : Point n→ℝ) (x : Point n) :
    complexMaximal (fun y=>(f y:ℂ)) x=maximal f x := by
  simp only [complexMaximal,maximal,complexFunctionAverage,functionAverage,
    Complex.norm_real,Real.norm_eq_abs]

theorem complexWeakAdmissible_iff {n : ℕ} {C : ℝ≥0∞} :
    complexWeakAdmissible n C↔weakAdmissible n C := by
  constructor
  · intro h f hf lam hl
    have he := h (fun x=>(f x:ℂ)) hf.ofReal lam hl
    simpa only [complexMaximal_ofReal,Complex.norm_real,Real.norm_eq_abs] using he
  · intro h f hf lam hl
    have he := h (fun x=>‖f x‖) hf.norm lam hl
    simpa only [←complexMaximal_norm,abs_of_nonneg (norm_nonneg _)] using he

def complexBest (n : ℕ) : ℝ≥0∞ :=
  ⨅ C : ℝ≥0∞,⨅ (_ : complexWeakAdmissible n C),C

theorem complexBest_eq_best (n : ℕ) : complexBest n=best n := by
  unfold complexBest best
  simp only [complexWeakAdmissible_iff]

end GridSqrt
