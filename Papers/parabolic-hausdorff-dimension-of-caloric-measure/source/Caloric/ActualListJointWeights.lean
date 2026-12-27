import Caloric.ActualJointAgeExact

/-! True measurable age weights on the joint output and exact
newest-clock residual averaging coefficient. The row square-root
uses precisely the exponent 9/32 and the actual clock law dh/27. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real

def listJointAge {n k:ℕ}(B:ℕ)(γ:ℝ)(y:ListOutput n k):ℝ≥0∞:=
  jointActualAgeWeight (normalizedListLength B (n+1))
    (fun w:ClockEnvironment n=>normalizedListOnset B (n+1) (listPhaseAssembly w)) γ (y.1,y.2.1)

lemma listJointAge_measurable {n k:ℕ}(B:ℕ)(γ:ℝ):Measurable (listJointAge (n:=n) (k:=k) B γ):=
  (jointActualAgeWeight_measurable _ _ (fun j i=>((normalizedListOnset_continuous B (n+1) j i).comp
    (listPhaseAssembly_continuous n)).measurable) γ).comp (measurable_fst.prodMk measurable_snd.fst)

def listJointRowMajorant {n k:ℕ}(B:ℕ)(y:ListOutput n k):ℝ≥0∞:=
  ENNReal.ofReal (2^60*(√(normalizedListScale B (n+1):ℝ))^2)*listJointAge B (9/16) y

lemma listJointRowMajorant_measurable {n k:ℕ}(B:ℕ):Measurable (listJointRowMajorant (n:=n) (k:=k) B):=
  measurable_const.mul (listJointAge_measurable B (9/16))

lemma listJointRowMajorant_finite {n k:ℕ}(B:ℕ)(y:ListOutput n k):listJointRowMajorant B y≠⊤:=by
  unfold listJointRowMajorant listJointAge
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (jointActualAgeWeight_finite _ _ _ _)

lemma listJointAge_half {n k:ℕ}(B:ℕ)(y:ListOutput n k):
    (listJointAge B (9/16) y)^(1/2:ℝ)=listJointAge B (9/32) y := by
  unfold listJointAge jointActualAgeWeight
  split_ifs with h
  · exact ENNReal.zero_rpow_of_pos (by norm_num)
  · let r:ℝ:=(jointCappedAge (normalizedListLength B (n+1))
          (fun w:ClockEnvironment n=>normalizedListOnset B (n+1) (listPhaseAssembly w))
          (y.1,y.2.1)).toReal
    have hr:0≤r:=ENNReal.toReal_nonneg
    change (ENNReal.ofReal (r^(-(9/16:ℝ))))^(1/2:ℝ)=ENNReal.ofReal (r^(-(9/32:ℝ)))
    calc
      _=ENNReal.ofReal ((r^(-(9/16:ℝ)))^(1/2:ℝ)):=
        (ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hr (-(9/16))) (by norm_num :0≤(1/2:ℝ)))
      _=_:=by rw [←Real.rpow_mul hr];congr 1;ring

lemma listJointRowMajorant_half {n k:ℕ}(B:ℕ)(y:ListOutput n k):
    (listJointRowMajorant B y)^(1/2:ℝ)=
      ENNReal.ofReal (2^30*√(normalizedListScale B (n+1):ℝ))*listJointAge B (9/32) y := by
  let L:=√(normalizedListScale B (n+1):ℝ)
  have hL:0≤L:=sqrt_nonneg _
  change (ENNReal.ofReal (2^60*L^2)*listJointAge B (9/16) y)^(1/2:ℝ)=_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),listJointAge_half]
  have he:(ENNReal.ofReal (2^60*L^2))^(1/2:ℝ)=ENNReal.ofReal (2^30*L):=by
    calc
      _=ENNReal.ofReal ((2^60*L^2)^(1/2:ℝ)):=
        (ENNReal.ofReal_rpow_of_nonneg (by positivity :0≤(2:ℝ)^60*L^2) (by norm_num :0≤(1/2:ℝ)))
      _=_:=by
        rw [←sqrt_eq_rpow (2^60*L^2),sqrt_mul (by positivity :0≤(2:ℝ)^60),sqrt_sq hL]
        rw [show (2:ℝ)^60=((2:ℝ)^30)^2 by ring,sqrt_sq (by positivity)]
  rw [he]

lemma actual_unit_early_power_lintegral_open :
    (∫⁻r in Ioo (0:ℝ) 1,ENNReal.ofReal (r^(-1/2:ℝ)))=2 := by
  have hAE:(Ioo (0:ℝ) 1: Set ℝ)=ᵐ[(volume:Measure ℝ)] Ioc 0 1 := Ioo_ae_eq_Ioc
  rw [Measure.restrict_congr_set hAE]
  exact actual_unit_early_power_lintegral

/-- Actual independent newest-window averaging, including the
unnormalized open probability 1/27. -/
theorem actual_renewal_residual_column_average (s:ℝ):
    (∫⁻w,{w|renewalActualOpenAt s w}.indicator
      (fun w=>ENNReal.ofReal (1+(renewalResidualOpen s w)^(-1/2:ℝ))) w∂renewalClockMeasure)≤1 := by
  let F (r:ℝ):=ENNReal.ofReal (1+r^(-1/2:ℝ))
  have hF:Measurable F:=ENNReal.measurable_ofReal.comp (by fun_prop)
  rw [renewalResidualOpen_lintegral s F hF]
  have he:F=ᵐ[volume.restrict (Ioo (0:ℝ) 1)] (fun r=>1+ENNReal.ofReal (r^(-1/2:ℝ))) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with r hr
    unfold F
    rw [ENNReal.ofReal_add (by norm_num) (rpow_nonneg hr.1.le _),ENNReal.ofReal_one]
  rw [lintegral_congr_ae he,lintegral_add_left measurable_const,lintegral_const,Measure.restrict_apply_univ,
    Real.volume_Ioo,actual_unit_early_power_lintegral_open]
  norm_num
  rw [mul_comm,←div_eq_mul_inv]
  exact (ENNReal.div_le_iff (by norm_num : (27:ℝ≥0∞)≠0) (by simp : (27:ℝ≥0∞)≠⊤)).2 (by norm_num)

end Caloric.Actual
