import R324.ActualCircularShift
import R324.ActualRadialIntegralSwap
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate RealInnerProductSpace FourierTransform SchwartzMap BigOperators
noncomputable section
set_option maxHeartbeats 350000

def radialEnergyWeight (t:ℝ):ℝ≥0∞:=ENNReal.ofReal (t⁻¹)
lemma radialEnergyWeight_measurable:Measurable radialEnergyWeight:=measurable_id.inv.ennreal_ofReal

def radialSquare (a:ℝ→ℂ):ℝ≥0∞:=
  ∫⁻t in Ioc (1:ℝ) 2,radialEnergyWeight t*ENNReal.ofReal (‖a t‖^2)

lemma radialSquare_eq_ofReal {a:ℝ→ℂ}(ha:Measurable a){M:ℝ}(hM:∀t,‖a t‖≤M):
    radialSquare a=ENNReal.ofReal (∫t in Ioc (1:ℝ) 2,t⁻¹*‖a t‖^2):=by
  let η:Measure ℝ:=volume.restrict (Ioc (1:ℝ) 2)
  haveI:IsProbabilityMeasure η:=radialIntervalProbability
  have hm:Measurable (fun t:ℝ=>t⁻¹*‖a t‖^2):=measurable_id.inv.mul (ha.norm.pow_const 2)
  have hB:∀ᵐt∂η,0≤t⁻¹*‖a t‖^2 ∧ t⁻¹*‖a t‖^2≤M^2:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hT:0<t:=zero_lt_one.trans ht.1
    exact ⟨mul_nonneg (inv_nonneg.mpr hT.le) (sq_nonneg _),
      (mul_le_of_le_one_left (sq_nonneg _) (inv_le_one_of_one_le₀ ht.1.le)).trans
        (pow_le_pow_left₀ (norm_nonneg _) (hM t) 2)⟩
  have hi:Integrable (fun t:ℝ=>t⁻¹*‖a t‖^2) η:=
    (integrable_const (M^2)).mono' hm.aestronglyMeasurable (hB.mono fun t ht=>by
      rw [Real.norm_eq_abs,abs_of_nonneg ht.1];exact ht.2)
  unfold radialSquare
  change (∫⁻t,radialEnergyWeight t*ENNReal.ofReal (‖a t‖^2) ∂η)=_
  rw [ofReal_integral_eq_lintegral_ofReal hi (hB.mono fun _ ht=>ht.1)]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  unfold radialEnergyWeight
  exact (ENNReal.ofReal_mul (inv_nonneg.mpr (zero_lt_one.trans ht.1).le)).symm

def spatialCircularEnergy (K:Circle→ℂ)(R:ℝ)(f:Plane→ℂ)(x:Plane):ℝ≥0∞:=
  radialSquare (fun t=>circularConvolution K (R*t) f x)
def frequencyCircularEnergy (K:Circle→ℂ)(R:ℝ)(ξ:Plane):ℝ≥0∞:=
  radialSquare (fun t=>circularSymbol K (R*t) ξ)

lemma radialSquare_joint_measurable {a:ℝ×Plane→ℂ}(ha:Measurable a):
    Measurable (fun x:Plane=>radialSquare (fun t=>a (t,x))):=by
  unfold radialSquare
  have h:Measurable (fun p:Plane×ℝ=>radialEnergyWeight p.2*ENNReal.ofReal (‖a (p.2,p.1)‖^2)):=
    (radialEnergyWeight_measurable.comp measurable_snd).mul
      (((ha.comp (measurable_snd.prodMk measurable_fst)).norm.pow_const 2).ennreal_ofReal)
  exact h.lintegral_prod_right'

lemma spatialCircularEnergy_measurable {K:Circle→ℂ}{f:Plane→ℂ}(hmK:Measurable K)(hmf:Measurable f)(R:ℝ):
    Measurable (spatialCircularEnergy K R f):=by
  let a:ℝ×Plane→ℂ:=fun p=>circularConvolution K (R*p.1) f p.2
  have hP:Measurable (fun p:ℝ×Plane=>(R*p.1,p.2)):=(measurable_const.mul measurable_fst).prodMk measurable_snd
  have hm:Measurable a:=(circularConvolution_joint_measurable hmK hmf).comp hP
  have hh:Measurable (fun x:Plane=>radialSquare (fun t=>a (t,x))):=radialSquare_joint_measurable (a:=a) hm
  exact hh
set_option maxHeartbeats 350000 in
lemma frequencyCircularEnergy_measurable {K:Circle→ℂ}(hmK:Measurable K)(R:ℝ):
    Measurable (frequencyCircularEnergy K R):=by
  let b:ℝ×Plane→ℂ:=fun p=>circularSymbol K p.1 p.2
  let c:ℝ×Plane→ℝ×Plane:=fun p=>(R*p.1,p.2)
  have hP:Measurable c:=(measurable_const.mul measurable_fst).prodMk measurable_snd
  have h0:Measurable b:=circularSymbol_joint_measurable (K:=K) hmK
  have hm:Measurable (b∘c):=h0.comp hP
  have hh:=radialSquare_joint_measurable hm
  simpa only [frequencyCircularEnergy,b,c,Function.comp_def] using hh
end
end R324
