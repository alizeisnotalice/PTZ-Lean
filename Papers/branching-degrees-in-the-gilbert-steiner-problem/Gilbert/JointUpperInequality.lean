import Gilbert.JointUpperAverage
import Mathlib.MeasureTheory.Integral.MeanInequalities
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators RealInnerProductSpace ENNReal
noncomputable section
namespace GS.JointUpper
set_option maxHeartbeats 2000000
namespace Family
variable {d:ℕ} {ι:Type*} (F:Family d ι)
def A (t:ℝ) (g:Space d) := Real.sqrt (F.X t g*‖g‖^2)
def B (t:ℝ) (g:Space d) := Real.sqrt (F.Q t g)
lemma A_nonneg (t:ℝ) (g:Space d) : 0 ≤ F.A t g := Real.sqrt_nonneg _
lemma B_nonneg (t:ℝ) (g:Space d) : 0 ≤ F.B t g := Real.sqrt_nonneg _
lemma A_sq (t:ℝ) (g:Space d) : (F.A t g)^2=F.X t g*‖g‖^2 :=
  Real.sq_sqrt (mul_nonneg (F.X_nonneg _ _) (sq_nonneg _))
lemma B_sq (t:ℝ) (g:Space d) : (F.B t g)^2=F.Q t g := Real.sq_sqrt (F.Q_nonneg _ _)
lemma A_lp (t:ℝ) : MemLp (F.A t) 2 (gaussianSpace d) := by
  have hm : Measurable (F.A t) :=
    Real.continuous_sqrt.measurable.comp ((F.X_meas _).mul (by fun_prop))
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (F.A_nonneg t _),F.A_sq]
  exact F.X_normsq_int t
lemma B_lp (t:ℝ) : MemLp (F.B t) 2 (gaussianSpace d) := by
  have hm : Measurable (F.B t) := Real.continuous_sqrt.measurable.comp (F.Q_meas _)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  simp_rw [Real.norm_eq_abs,abs_of_nonneg (F.B_nonneg t _),F.B_sq]
  exact F.Q_int t
lemma proj_le_AB (t:ℝ) (g:Space d) : inner ℝ g (F.Z t g) ≤ F.A t g*F.B t g := by
  have H := real_inner_le_norm g (F.Z t g)
  by_cases hx:F.X t g=0
  · have hz:‖F.Z t g‖=0 := le_antisymm (by simpa [hx] using F.Z_norm t g) (norm_nonneg _)
    exact H.trans (by rw [hz,mul_zero]; exact mul_nonneg (F.A_nonneg _ _) (F.B_nonneg _ _))
  · have hxp:0<F.X t g := lt_of_le_of_ne (F.X_nonneg _ _) (Ne.symm hx)
    apply H.trans
    apply (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (F.A_nonneg _ _) (F.B_nonneg _ _))).mp
    rw [mul_pow,mul_pow,F.A_sq,F.B_sq,F.Q_eq]
    calc
      _ = (F.X t g*‖g‖^2)*(‖F.Z t g‖^2/F.X t g) := by field_simp [hx]; ring
      _ ≤ _ := le_rfl

lemma proj_cauchy (t:ℝ) :
    (∫ g,inner ℝ g (F.Z t g) ∂gaussianSpace d) ≤
      Real.sqrt (∫ g,F.X t g*‖g‖^2 ∂gaussianSpace d) *
      Real.sqrt (∫ g,F.Q t g ∂gaussianSpace d) := by
  have h := integral_mono (F.proj_int t) ((F.A_lp t).integrable_mul (F.B_lp t)) (F.proj_le_AB t)
  have hA : MemLp (F.A t) (ENNReal.ofReal 2) (gaussianSpace d) := by simpa using F.A_lp t
  have hB : MemLp (F.B t) (ENNReal.ofReal 2) (gaussianSpace d) := by simpa using F.B_lp t
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall (F.A_nonneg t)) (Eventually.of_forall (F.B_nonneg t)) hA hB
  simp_rw [Real.rpow_two,F.A_sq,F.B_sq,←Real.sqrt_eq_rpow] at H
  exact h.trans H

theorem cap_bound (hd:0<d) {t:ℝ} (ht:0<t) :
    F.U^2/(F.U+2*F.a) ≤ (((d:ℝ)-1)+capSecond t/capMass t)*((capMass t)^(-2*F.a)-1)/t^2 := by
  let τ := capMass t
  let H := ((d:ℝ)-1)*τ+capSecond t
  let K := F.b^2*(τ^(2*F.p-1)-τ)
  have hτ : 0<τ := capMass_pos t
  have hτ1 : τ ≤ 1 := capMass_le_one t
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hH : 0 ≤ H := add_nonneg (mul_nonneg (sub_nonneg.mpr hd1) hτ.le) (capSecond_nonneg _)
  have hQ : (∫ g,F.Q t g ∂gaussianSpace d) ≤ K := F.Q_mean_upper hd t
  have hK : 0 ≤ K := (integral_nonneg (F.Q_nonneg t)).trans hQ
  have hmain : t*τ*F.L ≤ Real.sqrt H * Real.sqrt K := calc
    _ ≤ ∫ g,inner ℝ g (F.Z t g) ∂gaussianSpace d := F.proj_mean_lower hd t
    _ ≤ Real.sqrt (∫ g,F.X t g*‖g‖^2 ∂gaussianSpace d)*Real.sqrt (∫ g,F.Q t g ∂gaussianSpace d) := F.proj_cauchy t
    _ ≤ _ := by rw [F.X_normsq_mean hd t]; exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hQ) (Real.sqrt_nonneg _)
  have hLo : t*τ*((1-F.b^2)/Real.sqrt F.C) ≤ Real.sqrt H*Real.sqrt K :=
    (mul_le_mul_of_nonneg_left F.L_lower (mul_nonneg ht.le hτ.le)).trans hmain
  have hb2 : 0 ≤ 1-F.b^2 := by nlinarith [F.b_pos,F.b_lt_one]
  have hh := pow_le_pow_left₀ (mul_nonneg (mul_nonneg ht.le hτ.le)
    (div_nonneg hb2 (Real.sqrt_nonneg _))) hLo 2
  rw [mul_pow,mul_pow,div_pow,Real.sq_sqrt F.C_pos.le,mul_pow,Real.sq_sqrt hH,Real.sq_sqrt hK] at hh
  have hU : 0<F.U+2*F.a := by linarith [F.U_nonneg,F.a_pos]
  have hτpow : τ^(2*F.p-1)-τ=τ*(τ^(-2*F.a)-1) := by
    have he : 2*F.p-1=1+(-2*F.a) := by dsimp [Family.a]; ring
    rw [he,Real.rpow_add hτ,Real.rpow_one,mul_sub,mul_one]
  have hbc : 1-F.b^2=F.b^2*F.U := by nlinarith [F.bU]
  dsimp only [H,K] at hh
  rw [hτpow,hbc,F.C_formula] at hh
  have hc : 0<F.b^2*(F.U+2*F.a) := mul_pos (sq_pos_of_pos F.b_pos) hU
  apply (div_le_div_iff₀ hU (sq_pos_of_pos ht)).mpr
  apply (mul_le_mul_left (show 0<F.b^4*τ^2 from mul_pos (pow_pos F.b_pos _) (sq_pos_of_pos hτ))).mp
  have h' := (div_le_iff₀ hc).mp (show (t^2*τ^2*(F.b^2*F.U)^2)/(F.b^2*(F.U+2*F.a)) ≤
      (((d:ℝ)-1)*τ+capSecond t)*(F.b^2*(τ*(τ^(-2*F.a)-1))) from by
        simpa [mul_div_assoc] using hh)
  change F.b^4*τ^2*(F.U^2*t^2) ≤ F.b^4*τ^2*(((d:ℝ)-1+capSecond t/τ)*(τ^(-2*F.a)-1)*(F.U+2*F.a))
  calc
    _ = t^2*τ^2*(F.b^2*F.U)^2 := by ring
    _ ≤ _ := h'
    _ = _ := by field_simp [hτ.ne']; ring
end Family
end GS.JointUpper
