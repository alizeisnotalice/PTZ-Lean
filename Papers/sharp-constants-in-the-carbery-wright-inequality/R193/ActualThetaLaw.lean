import R193.ActualModel
import R193.ActualAffine
namespace R193
open MeasureTheory Set Real Filter Topology
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2600000

def thetaSurv (θ w:ℝ):ℝ:=
  if w≤0 then 1 else if θ=0 then Real.exp (-w) else (max 0 (1-θ*w))^(1/θ)
def thetaPdf (θ w:ℝ):ℝ:=
  if θ=0 then Real.exp (-w) else (max 0 (1-θ*w))^(1/θ-1)
def thetaSupport (θ:ℝ):Set ℝ:=
  if θ=0 then Ioi 0 else Ioo 0 (1/θ)

lemma thetaSurv_nonneg (θ w:ℝ):0≤thetaSurv θ w:=by unfold thetaSurv;split_ifs <;> positivity
lemma thetaPdf_nonneg (θ w:ℝ):0≤thetaPdf θ w:=by unfold thetaPdf;split_ifs <;> positivity
lemma thetaPdf_measurable (θ:ℝ):Measurable (thetaPdf θ):=by
  unfold thetaPdf;split_ifs <;> fun_prop
lemma thetaSupport_measurable (θ:ℝ):MeasurableSet (thetaSupport θ):=by unfold thetaSupport;split_ifs <;> simp
lemma thetaSupport_subset_Ioi (θ:ℝ):thetaSupport θ⊆Ioi 0:=by unfold thetaSupport;split_ifs <;> simp [Ioo_subset_Ioi_self]

lemma modelClock_inverse {θ t:ℝ} (hθ:0<θ) (ht:0≤t) (htc:t<1/θ):
    modelClock θ (-Real.log (1-θ*t)/θ)=t:=by
  have hbase:0<1-θ*t:=sub_pos.mpr (by
    have h:θ*t<θ*(1/θ):=mul_lt_mul_of_pos_left htc hθ
    simpa [hθ.ne'] using h)
  rw [modelClock,if_neg hθ.ne',show -θ*(-Real.log (1-θ*t)/θ)=Real.log (1-θ*t) by field_simp,
    Real.exp_log hbase]
  field_simp [hθ.ne']

lemma modelMeasure_survival (θ:ℝ) (hθ:0≤θ) (t:ℝ):
    (modelMeasure θ).real (Ioi t)=thetaSurv θ t:=by
  by_cases ht:t≤0
  · have hAll:∀ᵐ z ∂exponentialMeasure,modelClock θ z∈Ioi t:=by
      filter_upwards [exponentialMeasure_positive] with z hz
      exact ht.trans_lt (modelClock_pos hθ hz)
    rw [measureReal_def,modelMeasure,Measure.map_apply (modelClock_continuous θ).measurable measurableSet_Ioi,
      measure_eq_measure_of_null_diff (subset_univ _) (by
        have he:univ \ modelClock θ ⁻¹' Ioi t={z:ℝ|¬modelClock θ z∈Ioi t}:=by ext z;simp
        rw [he]
        exact ae_iff.mp hAll)]
    simp [thetaSurv,ht]
  have ht0:0<t:=lt_of_not_ge ht
  by_cases h0:θ=0
  · subst θ
    have he:modelClock 0 t=t:=by simp [modelClock]
    rw [←he,measureReal_def,modelMeasure_tail_clock ht0.le,ENNReal.toReal_ofReal (Real.exp_pos _).le]
    simp [modelClock,thetaSurv,ht]
  · have hp:0<θ:=lt_of_le_of_ne hθ (Ne.symm h0)
    by_cases htc:t<1/θ
    · have hbase:0<1-θ*t:=sub_pos.mpr (by have h:=mul_lt_mul_of_pos_left htc hp;simpa [h0] using h)
      let a:ℝ:=-Real.log (1-θ*t)/θ
      have ha:0≤a:=div_nonneg (neg_nonneg.mpr (Real.log_nonpos hbase.le (by nlinarith))) hθ
      have he:modelClock θ a=t:=modelClock_inverse hp ht0.le htc
      have H:=modelMeasure_tail_clock (θ:=θ) ha
      rw [he] at H
      rw [measureReal_def,H,ENNReal.toReal_ofReal (Real.exp_pos _).le,thetaSurv,if_neg ht,if_neg h0,max_eq_right hbase.le,
        Real.rpow_def_of_pos hbase]
      congr 1
      unfold a
      ring
    · have htc0:1/θ≤t:=le_of_not_gt htc
      have hbase:1-θ*t≤0:=by
        have H:=mul_le_mul_of_nonneg_left htc0 hθ
        simpa [h0] using H
      have he:modelClock θ ⁻¹' Ioi t=∅:=by
        ext z; simp only [mem_preimage,mem_Ioi,mem_empty_iff_false,iff_false,not_lt]
        exact (modelClock_lt_inv hp z).le.trans htc0
      rw [measureReal_def,modelMeasure,Measure.map_apply (modelClock_continuous θ).measurable measurableSet_Ioi,he,measure_empty,
        ENNReal.zero_toReal,thetaSurv,if_neg ht,if_neg h0,max_eq_left hbase,Real.zero_rpow (one_div_ne_zero h0)]

lemma thetaPdf_continuousOn {θ:ℝ} (hθ:0<θ) (hθ1:θ≤1):
    Continuous (thetaPdf θ):=by
  unfold thetaPdf
  simp only [if_neg hθ.ne']
  exact (continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id))).rpow_const
    (fun _=>Or.inr (sub_nonneg.mpr ((one_le_div hθ).mpr hθ1)))

lemma thetaPdf_positive_integrable {θ:ℝ} (hθ:0<θ) (hθ1:θ≤1):
    IntegrableOn (thetaPdf θ) (Ioo 0 (1/θ)) volume:=
  (thetaPdf_continuousOn hθ hθ1).integrableOn_Icc.mono_set Ioo_subset_Icc_self

lemma thetaPdf_tail_integral {θ t:ℝ} (hθ:0<θ) (hθ1:θ≤1) (ht:0≤t) (htc:t≤1/θ):
    (∫ w in Ioo t (1/θ),thetaPdf θ w)=(1-θ*t)^(1/θ):=by
  have hF:ContinuousOn (fun w:ℝ=>-(max 0 (1-θ*w))^(1/θ)) (Icc t (1/θ)):=
    ((continuous_const.max (continuous_const.sub (continuous_const.mul continuous_id))).rpow_const (fun _=>Or.inr (one_div_nonneg.mpr hθ.le))).neg.continuousOn
  have hD : ∀ w∈Ioo t (1/θ),HasDerivAt (fun w:ℝ=>-(max 0 (1-θ*w))^(1/θ)) (thetaPdf θ w) w:=by
    intro w hw
    have hbase:0<1-θ*w:=sub_pos.mpr (by have H:=mul_lt_mul_of_pos_left hw.2 hθ;simpa [hθ.ne'] using H)
    have he:(fun y:ℝ=>-(max 0 (1-θ*y))^(1/θ))=ᶠ[𝓝 w] fun y=>-(1-θ*y)^(1/θ):=by
      have hc:Continuous (fun y:ℝ=>1-θ*y):=by fun_prop
      filter_upwards [(hc.continuousAt (x:=w)).eventually (lt_mem_nhds hbase)] with y hy
      rw [max_eq_right hy.le]
    have hlin:HasDerivAt (fun y:ℝ=>1-θ*y) (-θ) w:=by simpa using (hasDerivAt_const w (1:ℝ)).sub ((hasDerivAt_id w).const_mul θ)
    have H:=(hlin.rpow_const (p:=1/θ) (Or.inl hbase.ne')).neg
    apply (H.congr_of_eventuallyEq he).congr_deriv
    rw [thetaPdf,if_neg hθ.ne',max_eq_right hbase.le]
    field_simp [hθ.ne']
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,←intervalIntegral.integral_of_le htc,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le htc hF hD
      ((thetaPdf_continuousOn hθ hθ1).intervalIntegrable _ _)]
  rw [show θ*(1/θ)=1 by field_simp [hθ.ne'],sub_self,max_self,Real.zero_rpow (one_div_ne_zero hθ.ne'),neg_zero,zero_sub,neg_neg,
    max_eq_right (by have H:=mul_le_mul_of_nonneg_left htc hθ.le;simpa [hθ.ne'] using sub_nonneg.mpr H)]

theorem modelMeasure_eq_density {θ:ℝ} (hθ:0≤θ) (hθ1:θ≤1):
    modelMeasure θ=Actual.densityLaw (thetaSupport θ) (thetaPdf θ):=by
  by_cases h0:θ=0
  · subst θ
    have he:modelClock 0=id:=by funext x;simp [modelClock]
    simp [modelMeasure,he,thetaSupport,thetaPdf,exponentialMeasure,Actual.densityLaw]
  have hp:0<θ:=lt_of_le_of_ne hθ (Ne.symm h0)
  have hi:=thetaPdf_positive_integrable hp hθ1
  have hs:thetaSupport θ=Ioo 0 (1/θ):=by simp [thetaSupport,h0]
  rw [hs]
  let ν:=Actual.densityLaw (Ioo 0 (1/θ)) (thetaPdf θ)
  letI:IsProbabilityMeasure ν:=by
    constructor
    rw [Actual.densityLaw_apply MeasurableSet.univ hi (fun w _=>thetaPdf_nonneg θ w) measurableSet_Ioo,
      univ_inter,thetaPdf_tail_integral hp hθ1 le_rfl (one_div_pos.mpr hp).le]
    simp
  have hTail (t:ℝ):(modelMeasure θ).real (Ioi t)=ν.real (Ioi t):=by
    rw [modelMeasure_survival θ hθ t]
    change thetaSurv θ t=(Actual.densityLaw (Ioo 0 (1/θ)) (thetaPdf θ)).real (Ioi t)
    rw [measureReal_def,Actual.densityLaw_apply measurableSet_Ioi hi (fun w _=>thetaPdf_nonneg θ w) measurableSet_Ioo,
      show Ioi t∩Ioo 0 (1/θ)=Ioo (max 0 t) (1/θ) by ext w;simp only [mem_inter_iff,mem_Ioi,mem_Ioo,max_lt_iff];tauto]
    by_cases ht:t≤0
    · rw [thetaSurv,if_pos ht,max_eq_left ht,thetaPdf_tail_integral hp hθ1 le_rfl (one_div_pos.mpr hp).le]
      simp
    · have ht0:0<t:=lt_of_not_ge ht
      rw [thetaSurv,if_neg ht,if_neg h0,max_eq_right ht0.le]
      by_cases ht1:t≤1/θ
      · rw [thetaPdf_tail_integral hp hθ1 ht0.le ht1]
        have H:0≤1-θ*t:=by
          have H:=mul_le_mul_of_nonneg_left ht1 hθ
          simpa [h0] using sub_nonneg.mpr H
        rw [max_eq_right H,ENNReal.toReal_ofReal (Real.rpow_nonneg H _)]
      · have ht1':1/θ≤t:=le_of_lt (lt_of_not_ge ht1)
        have he:Ioo t (1/θ)=∅:=Ioo_eq_empty (not_lt.mpr ht1')
        rw [he,setIntegral_empty,ENNReal.ofReal_zero,ENNReal.zero_toReal]
        have H:1-θ*t≤0:=by
          have H:=mul_le_mul_of_nonneg_left ht1' hθ
          simpa [h0] using sub_nonpos.mpr H
        rw [max_eq_left H,Real.zero_rpow (one_div_ne_zero h0)]
  change modelMeasure θ=ν
  apply Measure.ext_of_Iic
  intro t
  apply (ENNReal.toReal_eq_toReal (measure_ne_top (modelMeasure θ) _) (measure_ne_top ν _)).mp
  change (modelMeasure θ).real (Iic t)=ν.real (Iic t)
  rw [Actual.measureReal_Iic_of_survival,Actual.measureReal_Iic_of_survival,hTail]

lemma modelMeasure_supported {θ:ℝ} (hθ:0≤θ):
    ∀ᵐ w ∂modelMeasure θ,0≤w:=by
  unfold modelMeasure
  rw [ae_map_iff (modelClock_continuous θ).measurable.aemeasurable (show MeasurableSet {w:ℝ|0≤w} from measurableSet_le measurable_const measurable_id)]
  filter_upwards [exponentialMeasure_positive] with z hz
  exact modelClock_nonneg hθ hz.le

lemma modelMeasure_positive_moments {θ:ℝ} (hθ:0≤θ):
    ∀ q:ℝ,0<q→Integrable (fun w=>w^q) (modelMeasure θ):=by
  intro q hq
  unfold modelMeasure
  apply (integrable_map_measure (by fun_prop : AEStronglyMeasurable (fun w:ℝ=>w^q) (Measure.map (modelClock θ) exponentialMeasure))
    (modelClock_continuous θ).measurable.aemeasurable).mpr
  exact model_moment_integrable hθ hq.le

lemma modelMeasure_stein {θ:ℝ} (hθ:0≤θ) (hθ1:θ≤1) {b r:ℝ} (hb:0<b) (hr:0<r):
    (1+r*θ)*Actual.J (modelMeasure θ) b r=1+r*(2*b+θ)*Actual.J (modelMeasure θ) b (r-1):=by
  apply Actual.J_stein_density (modelMeasure θ) (modelMeasure_supported hθ) (modelMeasure_positive_moments hθ)
    (thetaSupport_measurable θ) (thetaSupport_subset_Ioi θ) (thetaPdf_measurable θ)
    (fun w _=>thetaPdf_nonneg θ w) (θ:=θ) ?_ (modelMeasure_eq_density hθ hθ1) ?_ ?_ (b:=b) (r:=r) hb hr
  · intro w hw
    by_cases h0:θ=0
    · simp [h0]
    · have hp:0<θ:=lt_of_le_of_ne hθ (Ne.symm h0)
      rw [thetaSupport,if_neg h0] at hw
      have H:=mul_le_mul_of_nonneg_left hw.2.le hθ
      simpa [h0] using sub_nonneg.mpr H
  · intro w hw
    have hw0:0<w:=thetaSupport_subset_Ioi θ hw
    rw [modelMeasure_survival θ hθ,thetaSurv,if_neg (not_le.mpr hw0),thetaPdf]
    by_cases h0:θ=0
    · simp [h0]
    · have hp:0<θ:=lt_of_le_of_ne hθ (Ne.symm h0)
      rw [thetaSupport,if_neg h0] at hw
      have hbase:0<1-θ*w:=sub_pos.mpr (by have H:=mul_lt_mul_of_pos_left hw.2 hp;simpa [h0] using H)
      rw [if_neg h0,if_neg h0,max_eq_right hbase.le,mul_comm (1-θ*w),←Real.rpow_add_one hbase.ne'];congr 1;ring
  · intro w hw hws
    rw [modelMeasure_survival θ hθ,thetaSurv,if_neg (not_le.mpr hw)]
    by_cases h0:θ=0
    · exact (hws (by simp [thetaSupport,h0,hw])).elim
    · have hp:0<θ:=lt_of_le_of_ne hθ (Ne.symm h0)
      have htc:1/θ≤w:=le_of_not_gt (fun h=>hws (by rw [thetaSupport,if_neg h0];exact ⟨hw,h⟩))
      have H:1-θ*w≤0:=by
        have H:=mul_le_mul_of_nonneg_left htc hθ
        simpa [h0] using sub_nonpos.mpr H
      rw [if_neg h0,max_eq_left H,Real.zero_rpow (one_div_ne_zero h0)]

end
end R193
