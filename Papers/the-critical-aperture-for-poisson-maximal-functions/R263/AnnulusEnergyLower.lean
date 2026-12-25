import R263.AnnulusOutput
namespace R263
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem radial_output_energy_lower {d:ℕ} (hd:0<d) {p α A lo hi K:ℝ} (hp:0<p)
    (hlo:0<lo) (hlh:lo≤hi) (hK:0<K)
    (hlocal:∀x:Space d,radius x∈Icc lo hi→
      ENNReal.ofReal (K*radius x^(-(d:ℝ)/p))≤coneMax α (annulusInput d p A) x):
    ENNReal.ofReal (K^p)*(d:ℝ≥0∞)*ballVolume d*ENNReal.ofReal ((hi-lo)/hi) ≤
      coneEnergy p α (annulusInput d p A) := by
  let F:ℝ→ℝ≥0∞:=(Icc lo hi).indicator (fun r=>ENNReal.ofReal (K^p*r^(-(d:ℝ))))
  have hF:Measurable F:=((measurable_const.mul (measurable_id.pow_const _)).ennreal_ofReal).indicator measurableSet_Icc
  have hpwt(x:Space d):F (radius x)≤coneMax α (annulusInput d p A) x^p := by
    by_cases hx:radius x∈Icc lo hi
    · have hr0:0<radius x:=hlo.trans_le hx.1
      have H:=ENNReal.rpow_le_rpow (hlocal x hx) hp.le
      rw [ENNReal.ofReal_rpow_of_pos (mul_pos hK (Real.rpow_pos_of_pos hr0 _)),
        Real.mul_rpow hK.le (Real.rpow_nonneg hr0.le _),← Real.rpow_mul hr0.le,
        show -(d:ℝ)/p*p=-(d:ℝ) by field_simp] at H
      simpa [F,hx] using H
    · simp [F,hx]
  unfold coneEnergy
  have hInt: (∫⁻ x:Space d,F (radius x)) =
      (d:ℝ≥0∞)*ballVolume d*(∫⁻ r in Icc lo hi,ENNReal.ofReal (K^p/r)) := by
    rw [radial_integral hd F hF]
    congr 1
    have hpt(r:ℝ) (hr:0<r):
      ENNReal.ofReal (r^(d-1))*F r=
        (Icc lo hi).indicator (fun r=>ENNReal.ofReal (K^p/r)) r := by
      by_cases h:r∈Icc lo hi
      · unfold F
        rw [indicator_of_mem h,indicator_of_mem h,← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
        congr 1
        rw [show r^(d-1)*(K^p*r^(-(d:ℝ)))=K^p*(r^(d-1)*r^(-(d:ℝ))) by ring,
          ← Real.rpow_natCast,← Real.rpow_add hr,Nat.cast_sub (by omega:1≤d),Nat.cast_one,
          show (d:ℝ)-1 + -(d:ℝ)=-(1:ℝ) by ring,Real.rpow_neg hr.le,Real.rpow_one,div_eq_mul_inv]
      · simp [F,h]
    rw [setLIntegral_congr_fun measurableSet_Ioi (Eventually.of_forall fun r hr=>hpt r hr),
      lintegral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc,
      show Icc lo hi∩Ioi (0:ℝ)=Icc lo hi from inter_eq_left.mpr (fun x hx=>hlo.trans_le hx.1)]
  have hhi:0<hi:=hlo.trans_le hlh
  have hL:ENNReal.ofReal (K^p)*ENNReal.ofReal ((hi-lo)/hi)≤
      ∫⁻r in Icc lo hi,ENNReal.ofReal (K^p/r) := by
    calc
      _ = ∫⁻r in Icc lo hi,ENNReal.ofReal (K^p/hi) := by
        rw [setLIntegral_const,Real.volume_Icc,← ENNReal.ofReal_mul (Real.rpow_nonneg hK.le _),
          ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hK.le _) hhi.le)]
        congr 1;ring
      _≤_:=by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
        exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (Real.rpow_nonneg hK.le _) (hlo.trans_le hr.1) hr.2)
  calc
    _ = (d:ℝ≥0∞)*ballVolume d*(ENNReal.ofReal (K^p)*ENNReal.ofReal ((hi-lo)/hi)):=by ac_rfl
    _≤_ := (mul_le_mul_left' hL _).trans (hInt.symm.le.trans (lintegral_mono hpwt))
theorem radial_annulus_norm_lower {d:ℕ} (hd:0<d) {p α A lo hi K:ℝ} (hp:0<p)
    (hA:0<A) (hA2:A≤1/2) (hlo:0<lo) (hlh:lo<hi) (hK:0<K)
    (hlocal:∀x:Space d,radius x∈Icc lo hi→
      ENNReal.ofReal (K*radius x^(-(d:ℝ)/p))≤coneMax α (annulusInput d p A) x):
    ENNReal.ofReal (K*((hi-lo)/(4*A*hi))^(1/p))≤poissonNorm d p α := by
  let f:=annulusInput d p A
  let C:=K*((hi-lo)/(4*A*hi))^(1/p)
  have hhi:0<hi:=hlo.trans hlh
  have hratio:0<(hi-lo)/(4*A*hi):=div_pos (sub_pos.mpr hlh) (by positivity)
  have hC:0<C:=mul_pos hK (Real.rpow_pos_of_pos hratio _)
  obtain ⟨hE0,hEfin⟩:=annulus_energy_pos_finite hd hp hA hA2
  have hIn:= (annulus_energy_bounds hd hp hA hA2).2
  have hOut:=radial_output_energy_lower hd hp hlo hlh.le hK hlocal
  apply actualNorm_lower_of_test hp f (annulusInput_memLp hd hp hA hA2) hE0 hEfin
  change (ENNReal.ofReal C)^p*inputEnergy p f≤_
  have hCp:(ENNReal.ofReal C)^p=ENNReal.ofReal (K^p*((hi-lo)/(4*A*hi))) := by
    rw [ENNReal.ofReal_rpow_of_pos hC]
    unfold C
    rw [Real.mul_rpow hK.le (Real.rpow_nonneg hratio.le _),
      ← Real.rpow_mul hratio.le,show 1/p*p=1 by field_simp,Real.rpow_one]
  rw [hCp]
  calc
    _≤ENNReal.ofReal (K^p*((hi-lo)/(4*A*hi)))*
      ((d:ℝ≥0∞)*ballVolume d*ENNReal.ofReal (4*A)) := mul_le_mul_left' hIn _
    _=(d:ℝ≥0∞)*ballVolume d*
      ENNReal.ofReal (K^p*((hi-lo)/(4*A*hi))*(4*A)) := by
      rw [show ENNReal.ofReal (K^p*((hi-lo)/(4*A*hi)))*((d:ℝ≥0∞)*ballVolume d*ENNReal.ofReal (4*A))=
        (d:ℝ≥0∞)*ballVolume d*(ENNReal.ofReal (K^p*((hi-lo)/(4*A*hi)))*ENNReal.ofReal (4*A)) by ac_rfl,
        ← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg hK.le _) hratio.le)]
    _=(d:ℝ≥0∞)*ballVolume d*
      ENNReal.ofReal (K^p*((hi-lo)/hi)) := by
      congr 2
      field_simp [hA.ne',hhi.ne']
      ring
    _≤_:=by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hK.le _)]
      exact (by simpa only [mul_assoc,mul_left_comm,mul_comm] using hOut)
end
end R263
