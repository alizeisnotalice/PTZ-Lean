import R363.ActualCoordLaw
namespace R363
open MeasureTheory Set Real Filter Topology
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 2500000

def coordDensity (s r x:ℝ):ℝ:=hFun s r x/(2*s)
def coordMeasure (s r:ℝ):Measure ℝ:=volume.withDensity (fun x=>ENNReal.ofReal (coordDensity s r x))
def expDensity (x:ℝ):ℝ:=2*Real.exp (-2*x)
def expMeasure:Measure ℝ:=(volume.restrict (Ioi 0)).withDensity (fun x=>ENNReal.ofReal (expDensity x))
def coordLoss (s r x:ℝ):ℝ:=-Real.log (mFun s r x)

lemma coordDensity_nonneg {s r:ℝ} (hs:0<s) (hr:0<r) (x:ℝ):0≤coordDensity s r x:=
  div_nonneg (hFun_nonneg hr) (by positivity)
lemma coordDensity_cont (s r:ℝ):Continuous (coordDensity s r):=(continuous_hFun s r).div_const _
lemma coordDensity_integrable {s r:ℝ} (hs:0<s) (hr:0<r):Integrable (coordDensity s r):=
  (integrable_hFun hs hr).div_const _
lemma coordDensity_integral {s r:ℝ} (hs:0<s) (hr:0<r):∫ x,coordDensity s r x=1:=by
  unfold coordDensity
  rw [integral_div,integral_hFun hs hr,div_self (by positivity)]
lemma coordMeasure_prob {s r:ℝ} (hs:0<s) (hr:0<r):IsProbabilityMeasure (coordMeasure s r):=by
  constructor
  unfold coordMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,←ofReal_integral_eq_lintegral_ofReal (coordDensity_integrable hs hr)
    (Eventually.of_forall (coordDensity_nonneg hs hr)),coordDensity_integral hs hr,ENNReal.ofReal_one]
lemma expDensity_cont:Continuous expDensity:=continuous_const.mul (continuous_exp.comp (continuous_const.mul continuous_id))
lemma expDensity_nonneg (x:ℝ):0≤expDensity x:=by unfold expDensity;positivity
lemma expDensity_integrable:IntegrableOn expDensity (Ioi 0):=by
  unfold expDensity
  exact (integrableOn_exp_mul_Ioi (by norm_num :(-2:ℝ)<0) 0).const_mul _
lemma expDensity_integral:∫ x in Ioi (0:ℝ),expDensity x=1:=by
  unfold expDensity
  rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num :(-2:ℝ)<0)]
  norm_num
lemma expMeasure_prob:IsProbabilityMeasure expMeasure:=by
  constructor
  unfold expMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal expDensity_integrable (Eventually.of_forall expDensity_nonneg),
    expDensity_integral,ENNReal.ofReal_one]

lemma integral_coordMeasure {s r:ℝ} (hs:0<s) (hr:0<r) (f:ℝ→ℝ):
    ∫ x,f x ∂coordMeasure s r=∫ x,f x*coordDensity s r x:=by
  unfold coordMeasure
  rw [integral_withDensity_eq_integral_toReal_smul₀ (coordDensity_cont s r).measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top)) f]
  refine integral_congr_ae (Eventually.of_forall (fun x=>?_))
  simp [ENNReal.toReal_ofReal (coordDensity_nonneg hs hr x),mul_comm]
lemma integral_expMeasure (f:ℝ→ℝ):
    ∫ x,f x ∂expMeasure=∫ x in Ioi 0,f x*expDensity x:=by
  unfold expMeasure
  rw [integral_withDensity_eq_integral_toReal_smul₀ expDensity_cont.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top)) f]
  refine integral_congr_ae (Eventually.of_forall (fun x=>?_))
  simp [ENNReal.toReal_ofReal (expDensity_nonneg x),mul_comm]

lemma coordLoss_measurable (s r:ℝ):Measurable (coordLoss s r):=(continuous_mFun s r).measurable.log.neg

/-- The entire Borel law of the actual normalized overlap under its
weighted probability, not just a scalar moment identity. -/
theorem coordLoss_map {s r:ℝ} (hs:0<s) (hr:0<r):
    (coordMeasure s r).map (coordLoss s r)=
      ENNReal.ofReal (1-pFun s r) • Measure.dirac 0 +
        ENNReal.ofReal (pFun s r) • expMeasure:=by
  classical
  letI:=coordMeasure_prob hs hr
  letI:=expMeasure_prob
  have hp0:0≤pFun s r:=(pFun_pos hs hr).le
  have hp1:0≤1-pFun s r:=sub_nonneg.mpr (pFun_le_one (r:=r) hs)
  ext A hA
  let φ:=A.indicator fun _=> (1:ℝ)
  have hφ:Measurable φ:=measurable_const.indicator hA
  have hb:∀ x,|φ x|≤1:=by intro x;by_cases hx:x∈A <;> simp [φ,hx]
  have H:=integral_coord_borel_law hs hr hφ ⟨1,hb⟩
  change (∫ x,φ (coordLoss s r x)*coordDensity s r x)=
      (1-pFun s r)*φ 0+pFun s r*(∫ v in Ioi 0,φ v*expDensity v) at H
  rw [←integral_coordMeasure hs hr,←integral_expMeasure] at H
  rw [Measure.map_apply (coordLoss_measurable _ _) hA,Measure.add_apply,Measure.smul_apply,Measure.smul_apply]
  have hpre:MeasurableSet ((coordLoss s r) ⁻¹' A):=(coordLoss_measurable _ _) hA
  have hφpre:(fun x=>φ (coordLoss s r x))=((coordLoss s r)⁻¹' A).indicator (fun _=> (1:ℝ)):=by
    ext x;by_cases hx:coordLoss s r x∈A <;> simp [φ,hx]
  rw [hφpre,integral_indicator hpre,integral_const,smul_eq_mul,mul_one,
    show (∫ v,φ v ∂expMeasure)=(expMeasure A).toReal from by rw [show φ=A.indicator (fun _=> (1:ℝ)) from rfl,integral_indicator hA,integral_const,smul_eq_mul,mul_one,Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter]] at H
  simp only [Measure.real,Measure.restrict_apply MeasurableSet.univ,univ_inter] at H
  -- both sides are finite probability masses, convert the real identity
  have heA:expMeasure A≠⊤:=measure_ne_top _ _
  have hpA:coordMeasure s r ((coordLoss s r)⁻¹' A)≠⊤:=measure_ne_top _ _
  by_cases h0:(0:ℝ)∈A
  · simp [Measure.dirac_apply' _ hA,h0,φ] at H ⊢
    rw [←ENNReal.ofReal_toReal hpA,H,ENNReal.ofReal_add hp1 (mul_nonneg hp0 ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul hp0,ENNReal.ofReal_toReal heA]
  · simp [Measure.dirac_apply' _ hA,h0,φ] at H ⊢
    rw [←ENNReal.ofReal_toReal hpA,H,ENNReal.ofReal_mul hp0,ENNReal.ofReal_toReal heA]

end
end R363
