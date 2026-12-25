import Mathlib
open Set MeasureTheory Filter
open scoped Interval
noncomputable section
namespace R493.LS
set_option maxHeartbeats 1500000
def energy (S:Set ℝ) (f:ℝ→ℂ) : ℝ := ∫ x in S, ‖f x‖^2
lemma energy_nonneg (S:Set ℝ) (f:ℝ→ℂ) : 0≤energy S f :=
  integral_nonneg fun _=>sq_nonneg _
lemma energy_integrableOn {S:Set ℝ} {a b:ℝ} {f:ℝ→ℂ} (hf:Continuous f) (hS:S⊆Icc a b) :
    IntegrableOn (fun x=>‖f x‖^2) S := (hf.norm.pow 2).integrableOn_Icc.mono_set hS

theorem square_integral_norm {a b:ℝ} (hab:a<b) {g:ℝ→ℂ} (hg:Continuous g) :
    (∫ x in Icc a b,‖g x‖)^2 ≤ (b-a)*energy (Icc a b) g := by
  let I := Icc a b
  let μ : Measure ℝ := volume.restrict I
  have hba : 0<b-a := sub_pos.mpr hab
  have h1 : MemLp (fun x:ℝ=>‖g x‖) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm hg.norm.aestronglyMeasurable).mpr
    simpa only [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] using
      (hg.norm.pow 2).integrableOn_Icc (a:=a) (b:=b)
  have h2 : MemLp (fun _ : ℝ=> (1:ℝ)) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm continuous_const.aestronglyMeasurable).mpr
    simpa using (continuous_const.integrableOn_Icc (a:=a) (b:=b) (f:=fun _ : ℝ => (1:ℝ)))
  have hconj : (2:ℝ).HolderConjugate 2 := by constructor <;> norm_num
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) hconj
    (f:=fun x:ℝ=>‖g x‖) (g:=fun _=>1)
    (Eventually.of_forall fun _=>norm_nonneg _) (Eventually.of_forall fun _=>zero_le_one)
    (by simpa using h1) (by simpa using h2)
  have hpow : ∀ x:ℝ, x^(2:ℝ)=x^2 := fun x=>by simpa using Real.rpow_natCast x 2
  simp only [mul_one,Real.one_rpow,hpow,←Real.sqrt_eq_rpow] at H
  rw [integral_const,measureReal_restrict_apply_univ,smul_eq_mul,one_pow,mul_one,
    Real.volume_real_Icc,max_eq_left hba.le] at H
  change (∫ x in I,‖g x‖) ≤ Real.sqrt (energy I g)*Real.sqrt (b-a) at H
  have H' := pow_le_pow_left₀ (integral_nonneg fun _=>norm_nonneg _) H 2
  rw [mul_pow,Real.sq_sqrt (energy_nonneg _ _),Real.sq_sqrt hba.le,mul_comm] at H'
  exact H'

theorem inc_bound {a b : ℝ} {f : ℝ→ℂ} (hf : Differentiable ℝ f)
    (hder:Continuous (deriv f)) {x y:ℝ} (hx:x∈Icc a b) (hy:y∈Icc a b) :
    ‖f x-f y‖ ≤ ∫ t in Icc a b, ‖deriv f t‖ := by
  suffices aux : ∀ u v:ℝ, u∈Icc a b→v∈Icc a b→u≤v→
    ‖f v-f u‖ ≤ ∫ t in Icc a b,‖deriv f t‖ by
      by_cases h : y≤x
      · exact aux y x hy hx h
      · rw [norm_sub_rev]; exact aux x y hx hy (le_of_lt (lt_of_not_ge h))
  intro u v hu hv huv
  rw [←intervalIntegral.integral_deriv_eq_sub (fun _ _=>hf _) (hder.intervalIntegrable u v)]
  apply (intervalIntegral.norm_integral_le_integral_norm huv).trans
  rw [intervalIntegral.integral_of_le huv]
  apply integral_mono_measure (Measure.restrict_mono (show Ioc u v ⊆ Icc a b from
    fun _ hz=>⟨hu.1.trans hz.1.le,hz.2.trans hv.2⟩) le_rfl)
  · exact Eventually.of_forall fun x=>norm_nonneg _
  · exact hder.norm.integrableOn_Icc

/-- Explicit local Sobolev bound, using FTC and a variance proof of Cauchy–Schwarz. -/
theorem local_sup_sq {a b:ℝ} (hab:a<b) {f:ℝ→ℂ} (hf:Differentiable ℝ f)
    (hd:Continuous (deriv f)) (x:ℝ) (hx:x∈Icc a b) :
    ‖f x‖^2 ≤ 2/(b-a)*energy (Icc a b) f+2*(b-a)*energy (Icc a b) (deriv f) := by
  have hba : 0<b-a := by linarith
  let I := Icc a b
  let A := ∫ t in I, ‖deriv f t‖
  have hA : 0≤A := integral_nonneg fun _=>norm_nonneg _
  have hF : ∀ y∈I,‖f x‖^2≤2*‖f y‖^2+2*A^2 := by
    intro y hy
    have htri : ‖f x‖ ≤ ‖f x-f y‖+‖f y‖ := calc
      _ = ‖(f x-f y)+f y‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
    have ht := htri.trans (add_le_add_right (inc_bound hf hd hx hy) ‖f y‖)
    have hs := pow_le_pow_left₀ (norm_nonneg (f x)) ht 2
    nlinarith [sq_nonneg (‖f y‖-A)]
  have hM : (∫ y in I,‖f x‖^2) ≤ ∫ y in I, 2*‖f y‖^2+2*A^2 :=
    setIntegral_mono_on continuous_const.integrableOn_Icc
      (((continuous_const.mul (hf.continuous.norm.pow 2)).add continuous_const).integrableOn_Icc)
      measurableSet_Icc hF
  have hV : volume.real I=b-a := by simp [I,Real.volume_real_Icc,max_eq_left hba.le]
  rw [setIntegral_const,hV,smul_eq_mul,integral_add ((hf.continuous.norm.pow 2).integrableOn_Icc.const_mul 2)
    continuous_const.integrableOn_Icc,integral_const_mul,setIntegral_const,hV,smul_eq_mul] at hM
  have hS := square_integral_norm hab hd
  change A^2≤(b-a)*energy I (deriv f) at hS
  calc
    _ ≤ (2*energy I f+2*(b-a)^2*energy I (deriv f))/(b-a) := by
      apply (le_div_iff₀ hba).mpr
      have M := mul_le_mul_of_nonneg_left hS (show 0≤(b-a)*2 by positivity)
      change (b-a)*‖f x‖^2≤2*energy I f+(b-a)*(2*A^2) at hM
      nlinarith only [hM,M]
    _ = _ := by field_simp; ring
end R493.LS
