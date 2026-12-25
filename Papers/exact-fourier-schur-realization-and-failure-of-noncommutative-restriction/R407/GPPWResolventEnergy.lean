import R407.GPPWResolventBounds
namespace R407
open MeasureTheory intervalIntegral Set
noncomputable section

def gppwEnergy (p:ℝ) (z:ℂ) : ℝ :=
  ∫ θ in (0:ℝ)..Real.pi, ‖gppwResolvent z θ‖^p*gppwWeight θ
lemma gppwEnergy_integrand_cont {p:ℝ} (hp:0<p) {z:ℂ} (hz:‖z‖<1):
    Continuous (fun θ:ℝ=>‖gppwResolvent z θ‖^p*gppwWeight θ) := by
  have hR : Continuous (gppwResolvent z) := by
    unfold gppwResolvent
    apply continuous_const.div _ (gppwDen_ne hz)
    unfold gppwDen
    fun_prop
  exact ((Real.continuous_rpow_const hp.le).comp hR.norm).mul gppwWeight_cont
lemma gppwEnergy_nonneg {p:ℝ} {z:ℂ} : 0≤gppwEnergy p z := by
  apply intervalIntegral.integral_nonneg Real.pi_pos.le
  intro θ hθ
  exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (gppwWeight_nonneg _)
lemma gppw_real_z_norm {ε:ℝ} (he:0<ε) (he2:ε<1/2) : ‖((1-ε:ℝ):ℂ)‖<1 := by
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith)]
  linarith
lemma gppw_imag_z_norm {ε:ℝ} (he:0<ε) (he2:ε<1/2) : ‖Complex.I*((1-ε:ℝ):ℂ)‖<1 := by
  rw [norm_mul,Complex.norm_I,one_mul]
  exact gppw_real_z_norm he he2

lemma gppw_tail_integral {a b s:ℝ} (ha:0<a) (hab:a≤b) (hs: s < -1):
    (∫ t in a..b,t^s) ≤ a^(s+1)/(-(s+1)) := by
  rw [integral_rpow (Or.inr ⟨by linarith,by rw [uIcc_of_le hab]; exact fun h=>not_le.mpr ha h.1⟩)]
  have hden : 0 < -(s+1) := by linarith
  rw [show (b^(s+1)-a^(s+1))/(s+1) = (a^(s+1)-b^(s+1))/(-(s+1)) by rw [div_neg,←neg_div,neg_sub]]
  exact div_le_div_of_nonneg_right (by linarith [Real.rpow_nonneg (ha.le.trans hab) (s+1)]) hden.le

lemma gppw_real_model_power {p x:ℝ}(hx:0<x):
    (16/x^2)^p*x^2=(16:ℝ)^p*x^(2-2*p):=by
  rw [Real.div_rpow (by norm_num) (sq_nonneg x)]
  have hh:(x^2)^p=x^(2*p):=by rw [←Real.rpow_two x,←Real.rpow_mul hx.le]
  rw [hh,div_eq_mul_inv,←Real.rpow_neg hx.le,mul_assoc,←Real.rpow_two x,←Real.rpow_add hx]
  congr 1
  ring

lemma gppw_real_lower_model {p ε:ℝ}(he:0<ε):
    (ε-ε/2)*((1/(3*ε^2))^p*(ε^2/64))=(3:ℝ)^(-p)/128*ε^(3-2*p):=by
  have hh:(ε^2)^p=ε^(2*p):=by rw [←Real.rpow_two ε,←Real.rpow_mul he.le]
  rw [Real.div_rpow (by norm_num) (by positivity),Real.one_rpow,Real.mul_rpow (by norm_num) (sq_nonneg ε),hh,
    one_div,mul_inv,←Real.rpow_neg (by norm_num:0≤(3:ℝ)),←Real.rpow_neg he.le]
  calc
    _=((3:ℝ)^(-p)/128)*(ε^3*ε^(-(2*p))):=by ring
    _=_:=by rw [←Real.rpow_natCast ε 3,←Real.rpow_add he];congr 1 <;> ring

lemma gppw_imag_lower_model {p ε:ℝ}(he:0<ε):
    ε*((1/(4*ε))^p*(1/16))=(4:ℝ)^(-p)/16*ε^(1-p):=by
  rw [Real.div_rpow (by norm_num) (by positivity),Real.one_rpow,Real.mul_rpow (by norm_num) he.le,
    one_div,mul_inv,←Real.rpow_neg (by norm_num:0≤(4:ℝ)),←Real.rpow_neg he.le]
  calc
    _=((4:ℝ)^(-p)/16)*(ε*ε^(-p)):=by ring
    _=((4:ℝ)^(-p)/16)*(ε^(1:ℝ)*ε^(-p)):=by rw [Real.rpow_one]
    _=_:=by rw [←Real.rpow_add he];congr 1 <;> ring

lemma gppw_real_energy_upper {p ε:ℝ} (hp:3/2<p) (he:0<ε) (he2:ε<1/2):
    gppwEnergy p ((1-ε:ℝ):ℂ) ≤ ((16:ℝ)^p/(2*p-3))*ε^(3-2*p) := by
  have hp0 : 0<p := by linarith
  have hI := (gppwEnergy_integrand_cont hp0 (gppw_real_z_norm he he2)).intervalIntegrable (μ:=volume) 0 Real.pi
  have hG : IntervalIntegrable (fun θ:ℝ=>(16:ℝ)^p*(ε+θ)^(2-2*p)) volume 0 Real.pi := by
    apply ContinuousOn.intervalIntegrable
    apply continuousOn_const.mul
    apply ((continuous_const.add continuous_id : Continuous (fun θ:ℝ=>ε+θ)).continuousOn).rpow_const
    · intro θ hθ
      rw [uIcc_of_le Real.pi_pos.le] at hθ
      exact Or.inl (by linarith [hθ.1])
  calc
    _ ≤ ∫ θ in (0:ℝ)..Real.pi,(16:ℝ)^p*(ε+θ)^(2-2*p) := by
      apply intervalIntegral.integral_mono_on Real.pi_pos.le hI hG
      intro θ hθ
      have hnorm:=gppw_realResolvent_upper he he2 hθ
      have hx:0<ε+θ:=by linarith [hθ.1]
      have hw : gppwWeight θ ≤ (ε+θ)^2 := by
        exact (gppwWeight_le_sq θ).trans ((sq_le_sq₀ hθ.1 (by linarith [hθ.1])).mpr (by linarith))
      have hr := Real.rpow_le_rpow (norm_nonneg _) hnorm hp0.le
      calc
        _ ≤ (16/(ε+θ)^2)^p*(ε+θ)^2 := mul_le_mul hr hw (gppwWeight_nonneg _) (Real.rpow_nonneg (div_nonneg (by norm_num) (sq_nonneg (ε+θ))) _)
        _ = _ := gppw_real_model_power (by linarith [hθ.1])
    _ = (16:ℝ)^p * ∫ t in ε..(Real.pi+ε),t^(2-2*p) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      simpa [add_comm] using intervalIntegral.integral_comp_add_right (f:=fun x:ℝ=>x^(2-2*p)) (a:=0) (b:=Real.pi) ε
    _ ≤ _ := by
      have h:=gppw_tail_integral he (show ε≤Real.pi+ε by linarith [Real.pi_pos]) (show 2-2*p < -1 by linarith)
      have hh:=mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (by norm_num:0≤(16:ℝ)) p)
      rw [show 2-2*p+1=3-2*p by ring,show -(3-2*p)=2*p-3 by ring] at hh
      convert hh using 1 <;> ring

lemma gppw_real_energy_lower {p ε:ℝ} (hp:0<p) (he:0<ε) (he2:ε<1/2) :
    (3:ℝ)^(-p)/128*ε^(3-2*p) ≤ gppwEnergy p ((1-ε:ℝ):ℂ) := by
  have hI := (gppwEnergy_integrand_cont hp (gppw_real_z_norm he he2)).intervalIntegrable (μ:=volume) 0 Real.pi
  have hmono : (∫ θ in (ε/2)..ε,‖gppwResolvent ((1-ε:ℝ):ℂ) θ‖^p*gppwWeight θ) ≤
      gppwEnergy p ((1-ε:ℝ):ℂ) := by
    apply intervalIntegral.integral_mono_interval (by linarith) (by linarith) (by linarith [Real.pi_gt_three])
    · exact Filter.Eventually.of_forall (fun θ=>mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (gppwWeight_nonneg _))
    · exact hI
  apply le_trans _ hmono
  have hbound : ∀ θ∈Icc (ε/2) ε,
      (1/(3*ε^2))^p*(ε^2/64)≤‖gppwResolvent ((1-ε:ℝ):ℂ) θ‖^p*gppwWeight θ := by
    intro θ hθ
    have hnorm:=gppw_realResolvent_lower he he2 hθ
    have hw:=gppwWeight_lower_sq (show 0≤θ by linarith [hθ.1]) (show θ≤Real.pi/2 by linarith [hθ.2,Real.pi_gt_three])
    have hsq:= (sq_le_sq₀ (show 0≤ε/2 by positivity) (show 0≤θ by linarith [hθ.1])).mpr hθ.1
    exact mul_le_mul (Real.rpow_le_rpow (by positivity) hnorm hp.le)
      (by linarith : ε^2/64≤gppwWeight θ) (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
  have hM := intervalIntegral.integral_mono_on (show ε/2≤ε by linarith)
    (continuous_const.intervalIntegrable (μ:=volume) (ε/2) ε)
    ((gppwEnergy_integrand_cont hp (gppw_real_z_norm he he2)).intervalIntegrable (μ:=volume) _ _) hbound
  rw [intervalIntegral.integral_const] at hM
  apply le_trans _ hM
  rw [←gppw_real_lower_model (p:=p) he]
  simp only [smul_eq_mul]
  exact le_rfl

lemma gppw_imag_energy_upper {p ε:ℝ} (hp:1<p) (he:0<ε) (he2:ε<1/2):
    gppwEnergy p (Complex.I*((1-ε:ℝ):ℂ)) ≤ (2*(8:ℝ)^p/(p-1))*ε^(1-p) := by
  have hp0 : 0<p := by linarith
  have hI := (gppwEnergy_integrand_cont hp0 (gppw_imag_z_norm he he2)).intervalIntegrable (μ:=volume) 0 Real.pi
  have hGc : Continuous (fun θ:ℝ=>(8:ℝ)^p*(ε+|θ-Real.pi/2|)^(-p)) := by
    apply continuous_const.mul
    exact (continuous_const.add ((continuous_id.sub continuous_const).abs)).rpow_const
      (fun θ=>Or.inl (by positivity))
  calc
    _ ≤ ∫ θ in (0:ℝ)..Real.pi,(8:ℝ)^p*(ε+|θ-Real.pi/2|)^(-p) := by
      apply intervalIntegral.integral_mono_on Real.pi_pos.le hI (hGc.intervalIntegrable (μ:=volume) _ _)
      intro θ hθ
      have hn:=gppw_imagResolvent_upper he he2 hθ
      calc
        _ ≤ (8/(ε+|θ-Real.pi/2|))^p*1 := mul_le_mul
          (Real.rpow_le_rpow (norm_nonneg _) hn hp0.le) (gppwWeight_le_one _)
          (gppwWeight_nonneg _) (Real.rpow_nonneg (by positivity) _)
        _ = _ := by
          rw [mul_one,Real.div_rpow (by norm_num) (by positivity),Real.rpow_neg (by positivity),div_eq_mul_inv]
    _ = (8:ℝ)^p*(2*∫ t in ε..(ε+Real.pi/2),t^(-p)) := by
      rw [intervalIntegral.integral_const_mul]
      congr 1
      have hcont : Continuous (fun θ:ℝ=>(ε+|θ-Real.pi/2|)^(-p)) :=
        (continuous_const.add ((continuous_id.sub continuous_const).abs)).rpow_const
          (fun θ=>Or.inl (by positivity))
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ:=volume) 0 (Real.pi/2)) (hcont.intervalIntegrable (μ:=volume) (Real.pi/2) Real.pi)]
      have hleft : (∫ θ in (0:ℝ)..(Real.pi/2),(ε+|θ-Real.pi/2|)^(-p)) =
          ∫ θ in (0:ℝ)..(Real.pi/2),((ε+Real.pi/2)-θ)^(-p) := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        change (ε+|θ-Real.pi/2|)^(-p)=((ε+Real.pi/2)-θ)^(-p)
        rw [abs_of_nonpos (by linarith [hθ.2])]
        congr 1
        ring
      have hright : (∫ θ in (Real.pi/2)..Real.pi,(ε+|θ-Real.pi/2|)^(-p)) =
          ∫ θ in (Real.pi/2)..Real.pi,(θ-(Real.pi/2-ε))^(-p) := by
        apply intervalIntegral.integral_congr
        intro θ hθ
        rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
        change (ε+|θ-Real.pi/2|)^(-p)=(θ-(Real.pi/2-ε))^(-p)
        rw [abs_of_nonneg (by linarith [hθ.1])]
        congr 1
        ring
      have hL:(∫θ in (0:ℝ)..(Real.pi/2),(ε+Real.pi/2-θ)^(-p))=
          ∫t in (ε+Real.pi/2-Real.pi/2)..(ε+Real.pi/2-0),t^(-p):=
        intervalIntegral.integral_comp_sub_left (f:=fun t:ℝ=>t^(-p)) (a:=0) (b:=Real.pi/2) (ε+Real.pi/2)
      have hR:(∫θ in (Real.pi/2)..Real.pi,(θ-(Real.pi/2-ε))^(-p))=
          ∫t in (Real.pi/2-(Real.pi/2-ε))..(Real.pi-(Real.pi/2-ε)),t^(-p):=
        intervalIntegral.integral_comp_sub_right (f:=fun t:ℝ=>t^(-p)) (a:=Real.pi/2) (b:=Real.pi) (Real.pi/2-ε)
      rw [hleft,hright,hL,hR]
      rw [show ε+Real.pi/2-Real.pi/2=ε by ring,sub_zero,
        show Real.pi/2-(Real.pi/2-ε)=ε by ring,
        show Real.pi-(Real.pi/2-ε)=ε+Real.pi/2 by ring]
      ring
    _ ≤ _ := by
      have h:=gppw_tail_integral he (show ε≤ε+Real.pi/2 by linarith [Real.pi_pos]) (show -p < -1 by linarith)
      have hh := mul_le_mul_of_nonneg_left h (show 0≤2*(8:ℝ)^p by positivity)
      rw [show -p+1=1-p by ring,show -(1-p)=p-1 by ring] at hh
      convert hh using 1 <;> ring

lemma gppw_imag_energy_lower {p ε:ℝ} (hp:0<p) (he:0<ε) (he2:ε<1/2):
    (4:ℝ)^(-p)/16*ε^(1-p) ≤ gppwEnergy p (Complex.I*((1-ε:ℝ):ℂ)) := by
  have hI := (gppwEnergy_integrand_cont hp (gppw_imag_z_norm he he2)).intervalIntegrable (μ:=volume) 0 Real.pi
  have hmono : (∫ θ in (Real.pi/2)..(Real.pi/2+ε),‖gppwResolvent (Complex.I*((1-ε:ℝ):ℂ)) θ‖^p*gppwWeight θ) ≤
      gppwEnergy p (Complex.I*((1-ε:ℝ):ℂ)) := by
    apply intervalIntegral.integral_mono_interval (by linarith [Real.pi_pos]) (by linarith) (by linarith [Real.pi_gt_three])
    · exact Filter.Eventually.of_forall (fun θ=>mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (gppwWeight_nonneg _))
    · exact hI
  apply le_trans _ hmono
  have hbound : ∀ θ∈Icc (Real.pi/2) (Real.pi/2+ε),
      (1/(4*ε))^p*(1/16)≤‖gppwResolvent (Complex.I*((1-ε:ℝ):ℂ)) θ‖^p*gppwWeight θ := by
    intro θ hθ
    exact mul_le_mul (Real.rpow_le_rpow (by positivity) (gppw_imagResolvent_lower he he2 hθ) hp.le)
      (gppwWeight_center_lower he he2 hθ) (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _)
  have hM:=intervalIntegral.integral_mono_on (show Real.pi/2≤Real.pi/2+ε by linarith)
    (continuous_const.intervalIntegrable (μ:=volume) (Real.pi/2) (Real.pi/2+ε))
    ((gppwEnergy_integrand_cont hp (gppw_imag_z_norm he he2)).intervalIntegrable (μ:=volume) _ _) hbound
  rw [intervalIntegral.integral_const] at hM
  apply le_trans _ hM
  rw [←gppw_imag_lower_model (p:=p) he]
  simp only [smul_eq_mul]
  rw [show Real.pi/2+ε-Real.pi/2=ε by ring]

end
end R407
