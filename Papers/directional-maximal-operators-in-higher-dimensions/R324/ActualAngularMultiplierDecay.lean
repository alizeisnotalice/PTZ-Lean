import R324.ActualCircleAntiConcentration
import R324.ActualRadialOscillation
import R324.ActualMultiplierSquare
namespace R324
open MeasureTheory Set Filter Complex Real
open scoped ENNReal NNReal Topology Classical Interval ComplexConjugate
noncomputable section
set_option maxHeartbeats 2300000

lemma radialOscillation_measurable:Measurable radialOscillation:=by
  unfold radialOscillation
  simp_rw [intervalIntegral.integral_of_le (by norm_num:(1:ℝ)≤2)]
  have h:Measurable (fun p:ℝ×ℝ=>(p.2:ℂ)⁻¹*oscPhase p.1 p.2):=
    (Complex.continuous_ofReal.measurable.comp measurable_snd).inv.mul
      (show Measurable (fun p:ℝ×ℝ=>oscPhase p.1 p.2) by unfold oscPhase;fun_prop)
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc (1:ℝ) 2))).measurable

lemma radialOscillation_sub_zero_le (a:ℝ):‖radialOscillation a-radialOscillation 0‖≤|a|:=by
  let f:ℝ→ℂ:=fun t=>(t:ℂ)⁻¹*oscPhase a t
  let g:ℝ→ℂ:=fun t=>(t:ℂ)⁻¹*oscPhase 0 t
  have hC(b:ℝ):ContinuousOn (fun t:ℝ=>(t:ℂ)⁻¹*oscPhase b t) (Icc (1:ℝ) 2):=
    (Complex.continuous_ofReal.continuousOn.inv₀ fun t ht=>by exact_mod_cast (zero_lt_one.trans_le ht.1).ne').mul
      (oscPhase_continuous b).continuousOn
  have hf:IntervalIntegrable f volume 1 2:=(hC a).intervalIntegrable_of_Icc (by norm_num)
  have hg:IntervalIntegrable g volume 1 2:=(hC 0).intervalIntegrable_of_Icc (by norm_num)
  change ‖(∫t in (1:ℝ)..2,f t)-(∫t in (1:ℝ)..2,g t)‖≤_
  rw [←intervalIntegral.integral_sub hf hg]
  have h:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=1) (b:=2) (C:=|a|) (f:=fun t=>f t-g t)
    (fun t ht=>by
      change t∈uIoc (1:ℝ) 2 at ht
      rw [uIoc_of_le (by norm_num:(1:ℝ)≤2)] at ht
      have hp:0<t:=zero_lt_one.trans ht.1
      change ‖(t:ℂ)⁻¹*oscPhase a t-(t:ℂ)⁻¹*oscPhase 0 t‖≤|a|
      rw [←mul_sub,show oscPhase 0 t=1 by simp [oscPhase],norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
      refine (mul_le_mul_of_nonneg_left (oscPhase_sub_one_le a t) (inv_nonneg.mpr hp.le)).trans_eq ?_
      rw [abs_of_pos hp]
      field_simp)
  simpa [show (2:ℝ)-1=1 by norm_num] using h

lemma angularProjection_measurable (w:ℂ):Measurable (fun z:Circle=>((z:ℂ)*w).re):=
  Complex.continuous_re.measurable.comp (((show Continuous (fun z:Circle=>(z:ℂ)) from continuous_subtype_val).mul continuous_const).measurable)

lemma angularProjection_abs_le_one (w:ℂ)(hw:‖w‖=1)(z:Circle):|((z:ℂ)*w).re|≤1:=by
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,Circle.norm_coe,hw,one_mul])

def angularAnnulusMultiplier (K:Circle→ℂ)(s:ℝ)(w:ℂ):ℂ:=
  ∫z,K z*radialOscillation (s*((z:ℂ)*w).re) ∂circleProb

lemma angularAnnulusMultiplier_integrable {K:Circle→ℂ}(hK:Integrable K circleProb)(s:ℝ)(w:ℂ):
    Integrable (fun z=>K z*radialOscillation (s*((z:ℂ)*w).re)) circleProb:=by
  have hm:Measurable (fun z:Circle=>radialOscillation (s*((z:ℂ)*w).re)):=
    radialOscillation_measurable.comp (measurable_const.mul (angularProjection_measurable w))
  simpa only [mul_comm] using hK.bdd_mul hm.aestronglyMeasurable ⟨1,fun z=>radialOscillation_uniform _⟩

/-- Actual mean-zero low-frequency cancellation. -/
theorem angularAnnulusMultiplier_low {K:Circle→ℂ}(hK:Integrable K circleProb)
    (hZero:∫z,K z ∂circleProb=0)(s:ℝ)(w:ℂ)(hw:‖w‖=1):
    ‖angularAnnulusMultiplier K s w‖≤|s| * (∫z,‖K z‖ ∂circleProb):=by
  have hI:=angularAnnulusMultiplier_integrable hK s w
  have hB:Integrable (fun z=>K z*radialOscillation 0) circleProb:=hK.mul_const _
  have he:angularAnnulusMultiplier K s w=
      ∫z,K z*(radialOscillation (s*((z:ℂ)*w).re)-radialOscillation 0) ∂circleProb:=by
    simp_rw [mul_sub]
    rw [integral_sub hI hB,integral_mul_const,hZero,zero_mul,sub_zero]
    rfl
  rw [he]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [←integral_const_mul]
  apply integral_mono ((hI.sub hB).norm.congr (Eventually.of_forall fun z=>by simp [mul_sub]))
    (hK.norm.const_mul |s|)
  intro z
  change ‖K z*(radialOscillation (s*((z:ℂ)*w).re)-radialOscillation 0)‖≤|s| * ‖K z‖
  rw [norm_mul,mul_comm |s|]
  refine mul_le_mul_of_nonneg_left ((radialOscillation_sub_zero_le _).trans ?_) (norm_nonneg _)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (angularProjection_abs_le_one w hw z)

/-- Actual angular square bound from arc density and radial oscillation.
The split δ=s^{-2/3} reproduces the DHL exponent -1/3 without any
unproved geometric distribution estimate. -/
theorem actual_angular_radial_square {s:ℝ}(hs:1≤s)(w:ℂ)(hw:‖w‖=1):
    (∫⁻z,ENNReal.ofReal (‖radialOscillation (s*((z:ℂ)*w).re)‖^2) ∂circleProb)≤
      ENNReal.ofReal (10*s^(-2/3:ℝ)):=by
  have hs0:0<s:=zero_lt_one.trans_le hs
  let δ:=s^(-2/3:ℝ)
  have hδ:0<δ:=Real.rpow_pos_of_pos hs0 _
  let A:Set Circle:={z|abs (((z:ℂ)*w).re)≤δ}
  have hA:MeasurableSet A:=measurableSet_le (angularProjection_measurable w).abs measurable_const
  have hAM:circleProb A≤ENNReal.ofReal δ:=actual_circle_small_dot w hw hδ.le
  have hRad:∀z:Circle,z∉A→‖radialOscillation (s*((z:ℂ)*w).re)‖^2≤9*δ:=by
    intro z hz
    have hZ:δ < |((z:ℂ)*w).re|:=lt_of_not_ge hz
    have hr:=radialOscillation_decay (s*((z:ℂ)*w).re)
    rw [abs_mul,abs_of_pos hs0] at hr
    have hN:‖radialOscillation (s*((z:ℂ)*w).re)‖≤3/(s*δ):=
      (le_div_iff₀ (mul_pos hs0 hδ)).2 (by
        calc
          _=s*δ*‖radialOscillation (s*((z:ℂ)*w).re)‖:=by ring
          _≤s * |((z:ℂ)*w).re| *‖radialOscillation (s*((z:ℂ)*w).re)‖:=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ.le hs0.le) (norm_nonneg _)
          _≤3:=hr)
    have hE:(3/(s*δ))^2=9*δ:=by
      have hp:s*δ=s^(1/3:ℝ):=by unfold δ;nth_rw 1 [←Real.rpow_one s];rw [←Real.rpow_add hs0];congr 1;ring
      rw [hp,div_pow,←Real.rpow_natCast (s^(1/3:ℝ)) 2,←Real.rpow_mul hs0.le]
      -- inverse power normalization
      unfold δ
      rw [div_eq_mul_inv,←Real.rpow_neg hs0.le]
      congr 2 <;> norm_num
    exact (pow_le_pow_left₀ (norm_nonneg _) hN 2).trans_eq hE
  have hPoint:∀z:Circle,ENNReal.ofReal (‖radialOscillation (s*((z:ℂ)*w).re)‖^2)≤
      A.indicator (fun _=>1:Circle→ℝ≥0∞) z + ENNReal.ofReal (9*δ):=by
    intro z
    by_cases hz:z∈A
    · rw [Set.indicator_of_mem hz]
      apply le_trans _ le_self_add
      exact ENNReal.ofReal_le_one.mpr (by simpa using pow_le_pow_left₀ (norm_nonneg _) (radialOscillation_uniform _) 2)
    · rw [Set.indicator_of_not_mem hz,zero_add]
      exact ENNReal.ofReal_le_ofReal (hRad z hz)
  refine (lintegral_mono hPoint).trans ?_
  rw [lintegral_add_left (measurable_const.indicator hA),lintegral_indicator hA]
  have hAint:(∫⁻_z:Circle,1 ∂circleProb.restrict A)=circleProb A:=by
    simp only [lintegral_const,one_mul,Measure.restrict_apply_univ]
  rw [hAint,lintegral_const,measure_univ,mul_one]
  refine (add_le_add_right hAM _).trans_eq ?_
  rw [←ENNReal.ofReal_add hδ.le (by positivity)]
  congr 1
  change δ+9*δ=10*δ
  ring
end
end R324
