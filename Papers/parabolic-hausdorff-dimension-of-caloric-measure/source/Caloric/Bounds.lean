module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic

/-! Exact scalar steps in the caloric-measure paper, not the analytic first-exit results. -/

@[expose] public section

namespace Caloric

open Set

theorem deficit_of_basic_entropy (δ : ℝ) (h : (2 - δ) / 2 ≤ δ) :
    2 / 3 ≤ δ := by linarith

/-- The strict excess in Theorem 2(1) once the renewal construction supplies its exponent. -/
theorem fixedPole_excess : (1 : ℝ) / 4170 <
    -Real.log (1 - (68171701 : ℝ) / 10^15) /
      (43 * (5 : ℝ) / 2^19 * Real.log 2) := by
  have hl := Real.log_two_lt_d9
  have hp : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hb := Real.log_lt_sub_one_of_pos
    (show 0 < 1 - (68171701 : ℝ) / 10^15 by norm_num)
    (show 1 - (68171701 : ℝ) / 10^15 ≠ 1 by norm_num)
  apply (lt_div_iff₀ (mul_pos (by norm_num) hp)).2
  norm_num at hl hb ⊢
  linarith

/-- The distinct bounded-domain excess in Theorem 2(2). -/
theorem regularDomain_excess : (1 : ℝ) / 26000 <
    -Real.log (1 - ((2 : ℝ)⁻¹ ^ 21) / 560) /
      (66 * ((2 : ℝ)⁻¹ ^ 21) * Real.log 2) := by
  have hl := Real.log_two_lt_d9
  have hp : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hb := Real.log_lt_sub_one_of_pos
    (show 0 < 1 - ((2 : ℝ)⁻¹ ^ 21) / 560 by norm_num)
    (show 1 - ((2 : ℝ)⁻¹ ^ 21) / 560 ≠ 1 by norm_num)
  apply (lt_div_iff₀ (mul_pos (by norm_num) hp)).2
  norm_num at hl hb ⊢
  linarith

noncomputable def openingEquation (u : ℝ) : ℝ := (2 - u) * Real.exp (-u)

/-- There is exactly one usable tangent parameter in (0,1). -/
theorem existsUnique_opening : ∃! u : ℝ, u ∈ Ioo 0 1 ∧ openingEquation u = 1 := by
  have hfn : Continuous openingEquation := by unfold openingEquation; fun_prop
  have h1 : openingEquation 1 < 1 := by
    norm_num [openingEquation, Real.exp_lt_one_iff]
  have h0 : 1 < openingEquation 0 := by norm_num [openingEquation]
  have hm := intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) hfn.continuousOn
    (show (1 : ℝ) ∈ Icc (openingEquation 1) (openingEquation 0) from ⟨h1.le, h0.le⟩)
  obtain ⟨u, hu, heu⟩ := hm
  have hu0 : 0 < u := by
    rcases eq_or_lt_of_le hu.1 with rfl | h
    · exact False.elim ((ne_of_gt h0) heu)
    · exact h
  have hu1 : u < 1 := by
    rcases eq_or_lt_of_le hu.2 with rfl | h
    · exact False.elim ((ne_of_lt h1) heu)
    · exact h
  have hd : StrictAntiOn openingEquation (Ioo 0 1) := by
    intro x hx y hy hxy
    unfold openingEquation
    have hh : Real.exp (-y) < Real.exp (-x) := Real.exp_lt_exp.mpr (by linarith)
    exact lt_trans (mul_lt_mul_of_pos_left hh (by linarith [hy.2]))
      (mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _))
  refine ⟨u, ⟨⟨hu0, hu1⟩, heu⟩, ?_⟩
  intro y hy
  exact hd.injOn hy.1 ⟨hu0, hu1⟩ (hy.2.trans heu.symm)

/-- The change of variable from the tangent parameter to the positive Lambert root. -/
theorem lambert_root_of_opening (u : ℝ) (hu : openingEquation u = 1) :
    (2 - u) * Real.exp (2 - u) = Real.exp 2 := by
  rw [show 2 - u = 2 + -u by ring, Real.exp_add]
  unfold openingEquation at hu
  calc
    (2 + -u) * (Real.exp 2 * Real.exp (-u)) =
        ((2 - u) * Real.exp (-u)) * Real.exp 2 := by ring
    _ = Real.exp 2 := by rw [hu, one_mul]

/-- Scalar endpoint of the time-regular proof (the localized entropy and curvature
inequality is a hypothesis, not a formalized measure-theoretic conclusion here). -/
theorem deficit_of_tangent_entropy (δ u : ℝ) (hu : u ∈ Ioo 0 1)
    (heq : openingEquation u = 1)
    (hent : (Real.exp u - 1) * (1 - δ) +
        (1 - u) * Real.exp u * (2 - δ) / 2 ≤ δ) :
    2 - 2 / (2 - u) ≤ δ := by
  have ht : 0 < 2 - u := by linarith [hu.2]
  have hE : Real.exp u = 2 - u := by
    unfold openingEquation at heq
    calc
      Real.exp u = ((2 - u) * Real.exp (-u)) * Real.exp u := by rw [heq, one_mul]
      _ = 2 - u := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hE] at hent
  have hcoef : 0 < (3 - u) / 2 := by linarith [hu.2]
  have hprod : 0 ≤ ((3 - u) / 2) *
      ((δ - (2 - 2 / (2 - u))) * (2 - u)) := by
    have hh : ((3 - u) / 2) * ((δ - (2 - 2 / (2 - u))) * (2 - u)) =
        δ - ((2 - u - 1) * (1 - δ) + (1 - u) * (2 - u) * (2 - δ) / 2) := by
      field_simp [ht.ne']; ring
    rw [hh]
    linarith
  by_contra! hh
  exact (not_lt_of_ge hprod) (mul_neg_of_pos_of_neg hcoef
    (mul_neg_of_neg_of_pos (sub_neg.mpr hh) ht))

end Caloric

#print axioms Caloric.deficit_of_basic_entropy
#print axioms Caloric.fixedPole_excess
#print axioms Caloric.regularDomain_excess
#print axioms Caloric.existsUnique_opening
#print axioms Caloric.lambert_root_of_opening
#print axioms Caloric.deficit_of_tangent_entropy
