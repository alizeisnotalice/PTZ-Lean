import Directional.SurvivalBounds
import Mathlib.Analysis.SpecialFunctions.Integrals

namespace Directional
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1600000

def continuousSurvival (e : ℝ) : ℕ→ℝ→ℝ
  | 0,_=>1
  | n+1,x=>(1-4*e)*continuousSurvival e n x-max 0 (x-2*e)*(continuousSurvival e n x)^2

lemma continuousSurvival_continuous (e:ℝ) (n:ℕ):Continuous (continuousSurvival e n):=by
  induction n with
  | zero=>exact continuous_const
  | succ n ih=>
    exact (continuous_const.mul ih).sub ((continuous_const.max (continuous_id.sub continuous_const)).mul (ih.pow 2))

lemma continuousSurvival_eq_actual {e x:ℝ} (he:0≤e) (he1:e<1/4) (hx:0<x) (hx1:x<1/2)
    (n:ℕ):continuousSurvival e n x=survivalProb e x n:=by
  induction n with
  | zero=>rw [actual_survival_zero];rfl
  | succ n ih=>
    rw [continuousSurvival,actual_survival_rec he he1,actual_edgeOverlap_exact he hx hx1,ih]

theorem survival_integrableOn {e a b:ℝ} (he:0≤e) (he1:e<1/4) (ha:0≤a) (hb:b≤1/2) (n:ℕ):
    IntegrableOn (fun x=>survivalProb e x n) (Ioo a b) volume:=by
  have hC:IntegrableOn (continuousSurvival e n) (Icc a b) volume :=
    (continuousSurvival_continuous e n).integrableOn_Icc
  exact (hC.mono_set Ioo_subset_Icc_self).congr_fun (fun x hx=>
    continuousSurvival_eq_actual he he1 (ha.trans_lt hx.1) (hx.2.trans_le hb) n) measurableSet_Ioo

def lateMass (n:ℕ):ℝ:=∫ x in Ioo (1/4:ℝ) (3/8),survivalProb 0 x n
def earlyMass (n:ℕ):ℝ:=∫ x in Ioo (0:ℝ) (1/16),survivalProb (arcMargin n) x n

theorem actual_late_mass (n:ℕ):0<lateMass n ∧ lateMass n≤1/(2*((n:ℝ)+4)):=by
  let J:=Ioo (1/4:ℝ) (3/8)
  have hI:IntegrableOn (fun x=>survivalProb 0 x n) J volume:=
    survival_integrableOn (by norm_num) (by norm_num) (by norm_num) (by norm_num) n
  have hnon:0≤ᵐ[volume.restrict J] fun x=>survivalProb 0 x n:=
    ae_of_all _ fun x=>(actual_survival_bounds 0 x n).1
  refine ⟨?_,?_⟩
  · change 0<∫ x in J,survivalProb 0 x n
    apply (setIntegral_pos_iff_support_of_nonneg_ae hnon hI).mpr
    have hpos:J⊆Function.support (fun x=>survivalProb 0 x n)∩J:=by
      intro x hx
      exact ⟨(survival_positive (by norm_num) (by norm_num) (by linarith [hx.1])
        (by linarith [hx.2]) n).ne',hx⟩
    apply lt_of_lt_of_le ?_ (measure_mono hpos)
    dsimp [J];rw [Real.volume_Ioo];norm_num
  · have H:=setIntegral_mono_on hI
      (show IntegrableOn (fun _ : ℝ=>4/((n:ℝ)+4)) J volume from integrableOn_const
        (by dsimp [J];rw [Real.volume_Ioo];exact ENNReal.ofReal_ne_top))
      measurableSet_Ioo (fun x hx=>late_actual_probability_bound hx.1.le (by linarith [hx.2]) n)
    change lateMass n≤∫ _ in J,4/((n:ℝ)+4) at H
    apply H.trans_eq
    rw [setIntegral_const]
    simp [J,measureReal_def,Real.volume_Ioo]
    have hn:0<(n:ℝ)+4:=by positivity
    field_simp [hn.ne'] <;> ring

lemma early_comparison_integrable {n:ℕ} (hn:2≤n):
    IntegrableOn (fun x:ℝ=>1/(2+8*(n:ℝ)*x)) (Ioo 0 (1/16)) volume:=by
  have hC:ContinuousOn (fun x:ℝ=>1/(2+8*(n:ℝ)*x)) (Icc 0 (1/16)) :=
    continuousOn_const.div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) (fun x hx=>by
        exact ne_of_gt (add_pos_of_pos_of_nonneg (by norm_num)
          (mul_nonneg (by positivity) hx.1)))
  exact hC.integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma early_comparison_integral {n:ℕ} (hn:2≤n):
    (∫ x in Ioo (0:ℝ) (1/16),1/(2+8*(n:ℝ)*x))=Real.log (1+(n:ℝ)/4)/(8*(n:ℝ)):=by
  have hn':0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  rw [←integral_Ioc_eq_integral_Ioo,←intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/16)]
  simp only [one_div]
  rw [intervalIntegral.integral_comp_add_mul (f:=fun u:ℝ=>u⁻¹) (c:=8*(n:ℝ))
    (by positivity : 8*(n:ℝ)≠0) 2]
  simp only [mul_zero,add_zero,smul_eq_mul]
  rw [integral_inv_of_pos (by norm_num) (by positivity)]
  rw [show (2+8*(n:ℝ)*(16:ℝ)⁻¹)/2=1+(n:ℝ)/4 by ring]
  ring

theorem actual_early_mass {n:ℕ} (hn:2≤n):
    earlyMass n≥Real.log (1+(n:ℝ)/4)/(8*(n:ℝ)):=by
  have he:=arcMargin_nonneg n
  have hI:=survival_integrableOn he (lt_of_le_of_lt (arcMargin_small hn) (by norm_num))
    (by norm_num: (0:ℝ)≤0) (by norm_num:(1/16:ℝ)≤1/2) n
  rw [←early_comparison_integral hn]
  exact setIntegral_mono_on (early_comparison_integrable hn) hI measurableSet_Ioo
    (fun x hx=>early_actual_probability_bound hn hx.1 hx.2)

lemma log_quarter_lower (n:ℕ):
    Real.log (1+(n:ℝ))/4≤Real.log (1+(n:ℝ)/4):=by
  have hp:0<1+(n:ℝ):=by positivity
  have hq:0<1+(n:ℝ)/4:=by positivity
  have H:1+(n:ℝ)≤(1+(n:ℝ)/4)^4:=by
    nlinarith [sq_nonneg ((n:ℝ)),show 0≤(n:ℝ)^3 by positivity,
      show 0≤(n:ℝ)^4 by positivity]
  have hh:=Real.log_le_log hp H
  rw [Real.log_pow] at hh
  norm_num at hh
  linarith

/-- Exact probability gain of the actual torus model before its
equidistribution transport. The published box loss is factor 8. -/
theorem actual_survival_mass_gain {n:ℕ} (hn:2≤n):
    0<lateMass n ∧ (Real.log (n+1:ℝ))/128≤earlyMass n/(8*lateMass n):=by
  have hL:=actual_late_mass n
  have hF:=actual_early_mass hn
  have hlog:=log_quarter_lower n
  have hn':0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hlogp:0≤Real.log (1+(n:ℝ)):=Real.log_nonneg (by linarith [hn'.le])
  have hF':Real.log (1+(n:ℝ))/(32*(n:ℝ))≤earlyMass n:=by
    apply le_trans ?_ hF
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr hlog) hn'.le]
  refine ⟨hL.1,?_⟩
  apply (le_div_iff₀ (mul_pos (by norm_num) hL.1 : 0<8*lateMass n)).mpr
  apply le_trans ?_ hF'
  have hh:lateMass n≤1/(2*(n:ℝ)):=hL.2.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  have H:=mul_le_mul_of_nonneg_left hh (Real.log_nonneg (by linarith [hn'.le] : 1≤(n:ℝ)+1))
  rw [show Real.log ((n:ℝ)+1)=Real.log (1+(n:ℝ)) by rw [add_comm]] at H ⊢
  calc
    Real.log (1+(n:ℝ))/128*(8*lateMass n)
      = (1/16)*(Real.log (1+(n:ℝ))*lateMass n):=by ring
    _≤(1/16)*(Real.log (1+(n:ℝ))*(1/(2*(n:ℝ)))):=mul_le_mul_of_nonneg_left H (by norm_num)
    _=_:=by ring

end
end Directional
