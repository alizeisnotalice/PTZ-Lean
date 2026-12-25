import Mathlib
namespace R210.Actual
open MeasureTheory Set Filter
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- Weighted tail layer cake: the upper tail preserves the full fourth
moment, not a truncated or abstract probability surrogate. -/
theorem weighted_tail_moment {α:Type*} [MeasurableSpace α] (μ:Measure α)
    {f:α→ℝ} (hf:Measurable f) (hf0:∀ x,0≤f x) {B:ℝ} (hB:0≤B):
    (∫⁻ t:ℝ in Ioi 0,(μ.withDensity (fun x=>ENNReal.ofReal (f x^2))) {x|t<2*B*f x}*ENNReal.ofReal t)
      *2=ENNReal.ofReal (4*B^2)*(∫⁻ x,ENNReal.ofReal (f x^4) ∂μ):=by
  let ν:=μ.withDensity (fun x=>ENNReal.ofReal (f x^2))
  have hL:=lintegral_rpow_eq_lintegral_meas_lt_mul ν
    (f:=fun x=>2*B*f x) (Eventually.of_forall fun x=>mul_nonneg (by positivity) (hf0 x))
    (measurable_const.mul hf).aemeasurable (p:=2) (by norm_num)
  norm_num [Real.rpow_two] at hL
  have H:(∫⁻ x,ENNReal.ofReal ((2*B*f x)^2) ∂ν)=ENNReal.ofReal (4*B^2)*(∫⁻ x,ENNReal.ofReal (f x^4) ∂μ):=by
    unfold ν
    rw [lintegral_withDensity_eq_lintegral_mul μ (hf.pow_const 2).ennreal_ofReal ((measurable_const.mul hf).pow_const 2).ennreal_ofReal]
    have HE:∀ x,ENNReal.ofReal (f x^2)*ENNReal.ofReal ((2*B*f x)^2)=
        ENNReal.ofReal (4*B^2)*ENNReal.ofReal (f x^4):=by
      intro x
      rw [←ENNReal.ofReal_mul (sq_nonneg _),←ENNReal.ofReal_mul (by positivity:0≤4*B^2)]
      congr 1;ring
    change (∫⁻ x,ENNReal.ofReal (f x^2)*ENNReal.ofReal ((2*B*f x)^2) ∂μ)=_
    simp_rw [HE]
    rw [lintegral_const_mul'' _ (hf.pow_const 4).ennreal_ofReal.aemeasurable]
  rw [H] at hL
  exact (mul_comm _ 2).trans hL.symm

/-- An actual L²–L∞ receiver in the fourth power: only a concrete level-set
tail inequality is needed, and the full L⁴ estimate follows without
complex interpolation or a new axiom. -/
theorem fourth_power_from_tail {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ:Measure α) (ν:Measure β) {f:α→ℝ} {g:β→ℝ}
    (hf:Measurable f) (hg:Measurable g) (hf0:∀ x,0≤f x) (hg0:∀ x,0≤g x)
    {A B:ℝ} (hA:0≤A) (hB:0≤B)
    (htail:∀ t:ℝ,0<t→ν {y|t<g y}*ENNReal.ofReal t^2≤
      ENNReal.ofReal (4*A^2)* (μ.withDensity (fun x=>ENNReal.ofReal (f x^2))) {x|t<2*B*f x}):
    (∫⁻ y,ENNReal.ofReal (g y^4) ∂ν)≤ENNReal.ofReal (32*A^2*B^2)*(∫⁻ x,ENNReal.ofReal (f x^4) ∂μ):=by
  let J:Measure α:=μ.withDensity (fun x=>ENNReal.ofReal (f x^2))
  let R:=∫⁻ t:ℝ in Ioi 0,J {x|t<2*B*f x}*ENNReal.ofReal t
  have H:=lintegral_rpow_eq_lintegral_meas_lt_mul ν (Eventually.of_forall hg0) hg.aemeasurable (p:=4) (by norm_num)
  have hE:∀ t:ℝ,0<t→ENNReal.ofReal (t^(4-1:ℝ))=ENNReal.ofReal t^2*ENNReal.ofReal t:=by
    intro t ht
    norm_num
    rw [show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast,ENNReal.ofReal_pow ht.le,show (3:ℕ)=2+1 by norm_num,pow_add,pow_one]
  have hT:(∫⁻ t:ℝ in Ioi 0,ν {y|t<g y}*ENNReal.ofReal (t^(4-1:ℝ)))≤ENNReal.ofReal (4*A^2)*R:=by
    have hMem:Measurable (fun t:ℝ=>J {x|t<2*B*f x}*ENNReal.ofReal t):=by
      have H:Antitone (fun t:ℝ=>J {x|t<2*B*f x}):=fun a b hab=>measure_mono fun x hx=>hab.trans_lt hx
      exact H.measurable.mul measurable_id.ennreal_ofReal
    unfold R
    rw [←lintegral_const_mul'' _ hMem.aemeasurable]
    apply lintegral_mono_ae
    filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
    have ht':0<t:=ht
    rw [hE t ht',←mul_assoc]
    exact (mul_le_mul_right' (htail t ht') _).trans_eq (by ring)
  have hMoment:=weighted_tail_moment μ hf hf0 hB
  change R*2=ENNReal.ofReal (4*B^2)*(∫⁻ x,ENNReal.ofReal (f x^4) ∂μ) at hMoment
  have hL:(∫⁻ y,ENNReal.ofReal (g y^4) ∂ν)=4*(∫⁻ t:ℝ in Ioi 0,ν {y|t<g y}*ENNReal.ofReal (t^(4-1:ℝ))):=by
    simpa [←Real.rpow_natCast _ 4] using H
  rw [hL]
  calc
    _ ≤4*(ENNReal.ofReal (4*A^2)*R):=mul_le_mul_left' hT _
    _ =ENNReal.ofReal (8*A^2)*(R*2):=by
      rw [ENNReal.ofReal_mul (by norm_num:0≤(4:ℝ)),ENNReal.ofReal_mul (by norm_num:0≤(8:ℝ))]
      norm_num
      ring
    _ =_:=by
      rw [hMoment,←mul_assoc,←ENNReal.ofReal_mul (by positivity:0≤8*A^2)]
      congr 1;congr 1;ring
end
end R210.Actual
