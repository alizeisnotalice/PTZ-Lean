import R248.ActualSphereBeta
namespace R248.Actual
open Set Filter MeasureTheory Real intervalIntegral
noncomputable section

lemma actualBeta_integral_gamma {a b:ℝ} (ha:0<a) (hb:0<b):
    (∫ v in Ioo (0:ℝ) 1,v^(a-1)*(1-v)^(b-1)) =
      Real.Gamma a*Real.Gamma b/Real.Gamma (a+b) := by
  have h:=Complex.Gamma_mul_Gamma_eq_betaIntegral (s:=(a:ℂ)) (t:=(b:ℂ))
    (by simpa using ha) (by simpa using hb)
  rw [←Complex.ofReal_add,Complex.Gamma_ofReal,Complex.Gamma_ofReal,Complex.Gamma_ofReal] at h
  have he:Complex.betaIntegral (a:ℂ) (b:ℂ) =
      Complex.ofReal (∫ v in Ioo (0:ℝ) 1,v^(a-1)*(1-v)^(b-1)) := by
    unfold Complex.betaIntegral
    rw [intervalIntegral.integral_of_le (by norm_num: (0:ℝ)≤1),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    calc
      _ = ∫ v in Ioo (0:ℝ) 1,Complex.ofReal (v^(a-1)*(1-v)^(b-1)) := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro v hv
        dsimp only
        rw [←Complex.ofReal_one,←Complex.ofReal_sub,←Complex.ofReal_sub,←Complex.ofReal_sub,
          ←Complex.ofReal_cpow hv.1.le,←Complex.ofReal_cpow (sub_nonneg.mpr hv.2.le),←Complex.ofReal_mul]
      _ = _ := by
        exact (_root_.integral_ofReal (𝕜:=ℂ) (f:=fun v:ℝ=>v^(a-1)*(1-v)^(b-1))
          (μ:=volume.restrict (Ioo (0:ℝ) 1)))
  rw [he,←Complex.ofReal_mul,←Complex.ofReal_mul,Complex.ofReal_inj] at h
  exact (eq_div_iff (Real.Gamma_pos_of_pos (add_pos ha hb)).ne').mpr (by linarith [h])

lemma betaSphereMass_gamma {d:ℕ} (hd:2≤d):
    betaSphereMass d=Real.Gamma (((d:ℝ)-1)/2)*Real.Gamma (1/2)/Real.Gamma ((d:ℝ)/2) := by
  have hd':(2:ℝ)≤d:=by exact_mod_cast hd
  have h:=actualBeta_integral_gamma (a:=((d:ℝ)-1)/2) (b:=1/2) (by linarith) (by norm_num)
  rw [show ((d:ℝ)-1)/2-1=((d:ℝ)-3)/2 by ring,show (1/2:ℝ)-1=-(1/2) by ring,
    show ((d:ℝ)-1)/2+1/2=(d:ℝ)/2 by ring] at h
  exact h

lemma betaSphere_first_mass {d:ℕ} (hd:2≤d):
    (∫ v in Ioo (0:ℝ) 1,v*betaSphereDensity d v)=
      (1-1/(d:ℝ))*betaSphereMass d := by
  have hd':(2:ℝ)≤d:=by exact_mod_cast hd
  have h:=actualBeta_integral_gamma (a:=((d:ℝ)-1)/2+1) (b:=1/2) (by linarith) (by norm_num)
  rw [add_sub_cancel_right,show (1/2:ℝ)-1=-(1/2) by ring,
    show ((d:ℝ)-1)/2+1+1/2=(d:ℝ)/2+1 by ring,Real.Gamma_add_one (by linarith: ((d:ℝ)-1)/2≠0),
    Real.Gamma_add_one (by linarith: (d:ℝ)/2≠0)] at h
  have he:(∫ v in Ioo (0:ℝ) 1,v*betaSphereDensity d v)=
      ∫ v in Ioo (0:ℝ) 1,v^(((d:ℝ)-1)/2)*(1-v)^(-(1/2:ℝ)) := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro v hv
    dsimp only
    unfold betaSphereDensity
    rw [←mul_assoc,show v*v^(((d:ℝ)-3)/2)=v^(1+((d:ℝ)-3)/2) from by
      rw [Real.rpow_add hv.1,Real.rpow_one]]
    rw [show (1:ℝ)+((d:ℝ)-3)/2=((d:ℝ)-1)/2 by ring]
  rw [he,h,betaSphereMass_gamma hd]
  have hp:=Real.Gamma_pos_of_pos (show 0<(d:ℝ)/2 by linarith)
  field_simp [hp.ne',show (d:ℝ)≠0 by linarith]
  ring

lemma betaSphere_first_moment {d:ℕ} (hd:2≤d):
    (∫ v in Ioo (0:ℝ) 1,v*betaSphereDensity d v)/betaSphereMass d=1-1/(d:ℝ) := by
  rw [betaSphere_first_mass hd,mul_div_cancel_right₀ _ (betaSphereMass_pos hd).ne']

#print axioms betaSphere_first_moment
end
end R248.Actual
