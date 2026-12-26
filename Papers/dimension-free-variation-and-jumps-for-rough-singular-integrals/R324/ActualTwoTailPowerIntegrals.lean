import R17.LayercakeStrong
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
namespace R324
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2300000
lemma lintegral_rpow_zero_to {a e:ℝ}(ha:0≤a)(he:-1<e):
    (∫⁻t in Ioo 0 a,ENNReal.ofReal (t^e))=ENNReal.ofReal (a^(e+1)/(e+1)):=by
  rw [restrict_Ioo_eq_restrict_Ioc]
  have hi:Integrable (fun t:ℝ=>t^e) (volume.restrict (Ioc 0 a)):=(intervalIntegral.intervalIntegrable_rpow' (a:=0) (b:=a) he).1
  have hn:∀ᵐt∂(volume:Measure ℝ).restrict (Ioc 0 a),0≤t^e:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact Real.rpow_nonneg ht.1.le _
  rw [←ofReal_integral_eq_lintegral_ofReal hi hn,←intervalIntegral.integral_of_le ha,integral_rpow (Or.inl he),
    Real.zero_rpow (by linarith:e+1≠0),sub_zero]
lemma lintegral_rpow_to_infty {a e:ℝ}(ha:0<a)(he:e< -1):
    (∫⁻t in Ioi a,ENNReal.ofReal (t^e))=ENNReal.ofReal (a^(e+1)/(-(e+1))):=by
  have hi:=integrableOn_Ioi_rpow_of_lt he ha
  have hn:∀ᵐt∂(volume:Measure ℝ).restrict (Ioi a),0≤t^e:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact Real.rpow_nonneg (ha.trans ht).le _
  rw [←ofReal_integral_eq_lintegral_ofReal hi hn,integral_Ioi_rpow_of_lt he ha]
  congr 1
  rw [div_neg_eq_neg_div,neg_div]

lemma high_tail_point_power {u a p r:ℝ}(hu:0≤u)(ha:0<a)(hr:0<r)(hp:r<p):
    (∫⁻t in Ioi 0,({t:ℝ|a*t<u}).indicator (fun t=>ENNReal.ofReal (u^r)*ENNReal.ofReal (t^(p-r-1))) t)=
      ENNReal.ofReal (a^(r-p)/(p-r))*ENNReal.ofReal (u^p):=by
  let ν:Measure ℝ:=volume.restrict (Ioi 0)
  have hSet:MeasurableSet {t:ℝ|a*t<u}:=measurableSet_lt (measurable_const.mul measurable_id) measurable_const
  rw [lintegral_indicator hSet]
  have he:{t:ℝ|a*t<u}∩Ioi 0=Ioo 0 (u/a):=by
    ext t
    simp only [mem_inter_iff,mem_setOf_eq,mem_Ioi,mem_Ioo]
    rw [lt_div_iff₀ ha,mul_comm t a,and_comm]
  change (∫⁻t,ENNReal.ofReal (u^r)*ENNReal.ofReal (t^(p-r-1)) ∂ν.restrict {t:ℝ|a*t<u})=_
  have hm:Measurable (fun t:ℝ=>ENNReal.ofReal (t^(p-r-1))):=(measurable_id.pow_const _).ennreal_ofReal
  rw [show ν.restrict {t:ℝ|a*t<u}=volume.restrict (Ioo 0 (u/a)) by unfold ν;rw [Measure.restrict_restrict hSet,he],
    lintegral_const_mul _ hm,
    lintegral_rpow_zero_to (div_nonneg hu ha.le) (by linarith:-1<p-r-1),show p-r-1+1=p-r by ring,
    ←ENNReal.ofReal_mul (Real.rpow_nonneg hu _),←ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg ha.le _) (by linarith))]
  congr 1
  by_cases hz:u=0
  · subst u
    rw [Real.zero_rpow hr.ne',zero_mul,Real.zero_rpow (by linarith:p≠0),mul_zero]
  · have hu':0<u:=lt_of_le_of_ne hu (Ne.symm hz)
    rw [Real.div_rpow hu ha.le,show a^(r-p)=(a^(p-r))⁻¹ by rw [←Real.rpow_neg ha.le];congr 1;ring]
    have hMul:u^r*u^(p-r)=u^p:=by rw [←Real.rpow_add hu'];congr 1;ring
    calc
      _=(u^r*u^(p-r))*((a^(p-r))⁻¹/(p-r)):=by ring
      _=_:=by rw [hMul];ring

lemma low_tail_point_power {u a p s:ℝ}(hu:0≤u)(ha:0<a)(hp:0<p)(hs:p<s):
    (∫⁻t in Ioi 0,({t:ℝ|u≤a*t}).indicator (fun t=>ENNReal.ofReal (u^s)*ENNReal.ofReal (t^(p-s-1))) t)=
      ENNReal.ofReal (a^(s-p)/(s-p))*ENNReal.ofReal (u^p):=by
  by_cases hz:u=0
  · subst u
    simp [Real.zero_rpow (show s≠0 by linarith),Real.zero_rpow hp.ne']
  have hu':0<u:=lt_of_le_of_ne hu (Ne.symm hz)
  let ν:Measure ℝ:=volume.restrict (Ioi 0)
  have hSet:MeasurableSet {t:ℝ|u≤a*t}:=measurableSet_le measurable_const (measurable_const.mul measurable_id)
  rw [lintegral_indicator hSet]
  have he:{t:ℝ|u≤a*t}∩Ioi 0=Ici (u/a):=by
    ext t
    simp only [mem_inter_iff,mem_setOf_eq,mem_Ioi,mem_Ici]
    rw [div_le_iff₀ ha,mul_comm t a]
    exact ⟨fun h=>h.1,fun h=>⟨h,by nlinarith⟩⟩
  change (∫⁻t,ENNReal.ofReal (u^s)*ENNReal.ofReal (t^(p-s-1)) ∂ν.restrict {t:ℝ|u≤a*t})=_
  have hm:Measurable (fun t:ℝ=>ENNReal.ofReal (t^(p-s-1))):=(measurable_id.pow_const _).ennreal_ofReal
  rw [show ν.restrict {t:ℝ|u≤a*t}=volume.restrict (Ici (u/a)) by unfold ν;rw [Measure.restrict_restrict hSet,he],
    ←restrict_Ioi_eq_restrict_Ici,lintegral_const_mul _ hm,
    lintegral_rpow_to_infty (div_pos hu' ha) (by linarith:p-s-1< -1),show p-s-1+1=p-s by ring,
    show -(p-s)=s-p by ring,
    ←ENNReal.ofReal_mul (Real.rpow_nonneg hu _),←ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg ha.le _) (by linarith))]
  congr 1
  rw [Real.div_rpow hu ha.le,show a^(s-p)=(a^(p-s))⁻¹ by rw [←Real.rpow_neg ha.le];congr 1;ring]
  have hMul:u^s*u^(p-s)=u^p:=by rw [←Real.rpow_add hu'];congr 1;ring
  calc
    _=(u^s*u^(p-s))*((a^(p-s))⁻¹/(s-p)):=by ring
    _=_:=by rw [hMul];ring
end
end R324
