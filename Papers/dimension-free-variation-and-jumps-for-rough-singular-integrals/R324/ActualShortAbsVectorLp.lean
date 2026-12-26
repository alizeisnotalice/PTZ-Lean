import R324.ActualAnnularVectorAllP
import R324.ActualCircularEnergyClass
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2700000
variable {I:Type*}[Fintype I]
def shortAbsAmplitude (K:Circle→ℂ)(R:ℝ)(f:Plane→ℂ)(x:Plane):ℝ≥0∞:=
  ∫⁻t in Ioc (1:ℝ) 2,ENNReal.ofReal ‖circularConvolution K (R*t) f x‖
lemma shortAbsAmplitude_measurable {K:Circle→ℂ}(hmK:Measurable K)(R:ℝ){f:Plane→ℂ}(hmf:Measurable f):
    Measurable (shortAbsAmplitude K R f):=by
  unfold shortAbsAmplitude
  have hMe:Measurable (fun p:Plane×ℝ=>ENNReal.ofReal ‖circularConvolution K (R*p.2) f p.1‖):=
    ((circularConvolution_joint_measurable hmK hmf).comp ((measurable_const.mul measurable_snd).prodMk measurable_fst)).norm.ennreal_ofReal
  exact hMe.lintegral_prod_right'

lemma shortAbsAmplitude_positive_le {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){f:Plane→ℂ}(hmf:Measurable f)(x:Plane):
    shortAbsAmplitude K R f x≤positiveAnnulus K R (fun y=>ENNReal.ofReal ‖f y‖) x:=by
  let ν:=angularAbsMeasure K
  letI:=angularAbsMeasure_finite hmK hK
  let T:Circle×ℝ→ℝ≥0∞:=fun p=>ENNReal.ofReal ‖f (x-annulusShift R p)‖
  have hmT:Measurable T:=(hmf.comp (measurable_const.sub (annulusShift_measurable R))).norm.ennreal_ofReal
  have hPt:∀t,ENNReal.ofReal ‖circularConvolution K (R*t) f x‖≤∫⁻z,T (z,t) ∂ν:=by
    intro t
    unfold circularConvolution shiftConvolution
    have hN:=enorm_integral_le_lintegral_enorm (μ:=circleProb) (fun z=>K z*f (x-circularShift (R*t) z))
    rw [←ofReal_norm_eq_enorm] at hN
    refine hN.trans_eq ?_
    have hMe:Measurable (fun z=>T (z,t)):=hmT.comp (measurable_id.prodMk measurable_const)
    rw [show (∫⁻z,T (z,t) ∂ν)=(∫⁻z,ENNReal.ofReal ‖K z‖*T (z,t) ∂circleProb) from
      lintegral_withDensity_eq_lintegral_mul circleProb hmK.norm.ennreal_ofReal hMe]
    apply lintegral_congr
    intro z
    rw [←ofReal_norm_eq_enorm,norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]
    rfl
  unfold shortAbsAmplitude positiveAnnulus
  refine (lintegral_mono hPt).trans_eq ?_
  exact (lintegral_prod_symm _ hmT.aemeasurable).symm
lemma shortAbsAmplitude_sq_le_energy {K:Circle→ℂ}(hmK:Measurable K)(R:ℝ){f:Plane→ℂ}(hmf:Measurable f)(x:Plane):
    (shortAbsAmplitude K R f x)^2≤2*spatialCircularEnergy K R f x:=by
  let η:=radialUnitMeasure
  let F:=fun t:ℝ=>ENNReal.ofReal ‖circularConvolution K (R*t) f x‖
  have hmF:Measurable F:=((circularConvolution_joint_measurable hmK hmf).comp
    ((measurable_const.mul measurable_id).prodMk measurable_const)).norm.ennreal_ofReal
  have h:=lintegral_power_le_mass η F hmF (p:=2) (by norm_num)
  rw [show η univ=1 from radialUnitMeasure_mass,ENNReal.one_rpow,one_mul,
    ] at h
  have h':(∫⁻t,F t ∂η)^2≤∫⁻t,(F t)^2 ∂η:=by simpa only [show (2:ℝ)=((2:ℕ):ℝ) by norm_num,ENNReal.rpow_natCast] using h
  refine h'.trans ?_
  unfold spatialCircularEnergy radialSquare
  have hmE:Measurable (fun t:ℝ=>radialEnergyWeight t*ENNReal.ofReal (‖circularConvolution K (R*t) f x‖^2)):=
    radialEnergyWeight_measurable.mul (((circularConvolution_joint_measurable hmK hmf).comp
      ((measurable_const.mul measurable_id).prodMk measurable_const)).norm.pow_const (2:ℕ) |>.ennreal_ofReal)
  rw [←lintegral_const_mul _ hmE]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet (Ioc (1:ℝ) 2))] with t ht
  unfold F radialEnergyWeight
  rw [←ENNReal.ofReal_pow (norm_nonneg _),←mul_assoc]
  apply le_mul_of_one_le_left'
  rw [←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),←ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((le_mul_inv_iff₀ (by linarith [ht.1]:0<t)).2 (by linarith [ht.2]))

theorem actual_short_abs_vector_Lp {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(hr:∀i,0<r i)(f:I→Plane→ℂ)(hf:∀i,Measurable (f i)){M p:ℝ}
    (hM:∀i x,‖f i x‖≤M)(hp:1<p):
    (∫⁻x,(∑i,(shortAbsAmplitude K (r i) (f i) x)^2)^(p/2))≤
      positiveAnnularVectorC K p*(∫⁻x,(vectorSq f x)^(p/2)):=by
  let g:=fun i x=>ENNReal.ofReal ‖f i x‖
  have hg:∀i,Measurable (g i):=fun i=>(hf i).norm.ennreal_ofReal
  have hPt:∀x,(∑i,(shortAbsAmplitude K (r i) (f i) x)^2)≤
      vectorPosSq (fun i=>positiveAnnulus K (r i) (g i)) x:=by
    intro x
    apply Finset.sum_le_sum
    intro i hi
    exact pow_le_pow_left' (shortAbsAmplitude_positive_le hmK hK (r i) (hf i) x) 2
  refine (lintegral_mono (fun x=>ENNReal.rpow_le_rpow (hPt x) (by positivity:p/2≥0))).trans ?_
  have h:=actual_positive_annular_vector_Lp hmK hK r hr g hg (fun i x=>ENNReal.ofReal_le_ofReal (hM i x)) ENNReal.ofReal_ne_top hp
  refine h.trans_eq ?_
  unfold vectorPosSq vectorSq g
  simp_rw [←ENNReal.ofReal_pow (norm_nonneg _)]
end
end R324
