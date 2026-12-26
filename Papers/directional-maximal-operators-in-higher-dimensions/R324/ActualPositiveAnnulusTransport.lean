import R324.ActualAngularDirectionalMax
namespace R324
open MeasureTheory Set Filter Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2600000

local instance : SigmaFinite annulusParamMeasure := by unfold annulusParamMeasure;infer_instance

def radialUnitMeasure:Measure ℝ:=volume.restrict (Ioc (1:ℝ) 2)
lemma radialUnitMeasure_mass:radialUnitMeasure univ=1:=by
  unfold radialUnitMeasure
  rw [Measure.restrict_apply_univ,Real.volume_Ioc]
  norm_num
instance radialUnitMeasure_probability:IsProbabilityMeasure radialUnitMeasure:=⟨radialUnitMeasure_mass⟩

def annularAbsMeasure (K:Circle→ℂ):Measure (Circle×ℝ):=(angularAbsMeasure K).prod radialUnitMeasure
lemma annularAbsMeasure_mass {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb):
    annularAbsMeasure K univ=angularMass K:=by
  letI:=angularAbsMeasure_finite hmK hK
  unfold annularAbsMeasure
  rw [←Set.univ_prod_univ,Measure.prod_prod,angularAbsMeasure_mass hmK,radialUnitMeasure_mass,mul_one]
lemma annularAbsMeasure_finite {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb):
    IsFiniteMeasure (annularAbsMeasure K):=by
  constructor
  rw [annularAbsMeasure_mass hmK hK]
  exact lt_top_iff_ne_top.mpr (angularMass_ne_top hK)
lemma annularAbsMeasure_lintegral {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    {F:Circle×ℝ→ℝ≥0∞}(hF:Measurable F):
    (∫⁻p,F p ∂annularAbsMeasure K)=∫⁻p,ENNReal.ofReal ‖K p.1‖*F p ∂annulusParamMeasure:=by
  letI:=angularAbsMeasure_finite hmK hK
  unfold annularAbsMeasure annulusParamMeasure
  have hWF:Measurable (fun p:Circle×ℝ=>ENNReal.ofReal ‖K p.1‖*F p):=((hmK.norm.ennreal_ofReal).comp measurable_fst).mul hF
  rw [lintegral_prod _ hF.aemeasurable,lintegral_prod _ hWF.aemeasurable]
  change (∫⁻z,∫⁻t,F (z,t) ∂radialUnitMeasure ∂angularAbsMeasure K)=_
  rw [angularAbsMeasure,lintegral_withDensity_eq_lintegral_mul circleProb hmK.norm.ennreal_ofReal hF.lintegral_prod_right']
  apply lintegral_congr
  intro z
  have hMe:Measurable (fun t:ℝ=>F (z,t)):=hF.comp (measurable_const.prodMk measurable_id)
  change ENNReal.ofReal ‖K z‖*(∫⁻t,F (z,t) ∂radialUnitMeasure)=∫⁻t,ENNReal.ofReal ‖K z‖*F (z,t) ∂radialUnitMeasure
  exact (lintegral_const_mul _ hMe).symm

def positiveAnnulus (K:Circle→ℂ)(R:ℝ)(F:Plane→ℝ≥0∞)(x:Plane):ℝ≥0∞:=
  ∫⁻p,F (x-annulusShift R p) ∂annularAbsMeasure K

lemma positiveAnnulus_measurable {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){F:Plane→ℝ≥0∞}(hF:Measurable F):Measurable (positiveAnnulus K R F):=by
  letI : IsFiniteMeasure (annularAbsMeasure K):=annularAbsMeasure_finite hmK hK
  letI : SigmaFinite (annularAbsMeasure K):=IsFiniteMeasure.toSigmaFinite _
  exact (hF.comp (measurable_fst.sub ((annulusShift_measurable R).comp measurable_snd)) :
    Measurable (fun p:Plane×(Circle×ℝ)=>F (p.1-annulusShift R p.2))).lintegral_prod_right'

lemma actual_positiveAnnulus_pair {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){F:Plane→ℝ≥0∞}(hF:Measurable F){h:Plane→ℝ}(hm:Measurable h):
    (∫⁻x,positiveAnnulus K R F x*ENNReal.ofReal (h x))=
      ∫⁻x,F x*(∫⁻p,ENNReal.ofReal (h (x+annulusShift R p)) ∂annularAbsMeasure K):=by
  let ν:=annularAbsMeasure K
  letI:IsFiniteMeasure ν:=annularAbsMeasure_finite hmK hK
  letI : SigmaFinite ν:=IsFiniteMeasure.toSigmaFinite _
  let A:Plane×(Circle×ℝ)→ℝ≥0∞:=fun p=>F (p.1-annulusShift R p.2)*ENNReal.ofReal (h p.1)
  let B:Plane×(Circle×ℝ)→ℝ≥0∞:=fun p=>F p.1*ENNReal.ofReal (h (p.1+annulusShift R p.2))
  have hmA:Measurable A:=(hF.comp (measurable_fst.sub ((annulusShift_measurable R).comp measurable_snd))).mul
    (hm.ennreal_ofReal.comp measurable_fst)
  have hmB:Measurable B:=(hF.comp measurable_fst).mul
    (hm.ennreal_ofReal.comp (measurable_fst.add ((annulusShift_measurable R).comp measurable_snd)))
  calc
    _=∫⁻p,A p ∂volume.prod ν:=by
      rw [lintegral_prod _ hmA.aemeasurable]
      apply lintegral_congr
      intro x
      unfold positiveAnnulus A
      have hMe:Measurable (fun p=>F (x-annulusShift R p)):=hF.comp (measurable_const.sub (annulusShift_measurable R))
      change (∫⁻p,F (x-annulusShift R p) ∂ν)*ENNReal.ofReal (h x)=∫⁻p,F (x-annulusShift R p)*ENNReal.ofReal (h x) ∂ν
      exact (lintegral_mul_const _ hMe).symm
    _=∫⁻p,B p ∂volume.prod ν:=by
      rw [lintegral_prod_symm _ hmA.aemeasurable,lintegral_prod_symm _ hmB.aemeasurable]
      apply lintegral_congr
      intro p
      have hM:=measurePreserving_add_right (volume:Measure Plane) (annulusShift R p)
      have hMe:Measurable (fun x:Plane=>A (x,p)):=hmA.comp (measurable_id.prodMk measurable_const)
      have hEq:=hM.lintegral_comp hMe
      simp only [A,B,add_sub_cancel_right] at hEq
      exact hEq.symm
    _=_:=by
      rw [lintegral_prod _ hmB.aemeasurable]
      apply lintegral_congr
      intro x
      unfold B
      have hMe:Measurable (fun p=>ENNReal.ofReal (h (x+annulusShift R p))):=hm.ennreal_ofReal.comp (measurable_const.add (annulusShift_measurable R))
      change (∫⁻p,F x*ENNReal.ofReal (h (x+annulusShift R p)) ∂ν)=F x*(∫⁻p,ENNReal.ofReal (h (x+annulusShift R p)) ∂ν)
      exact lintegral_const_mul _ hMe

lemma positiveAnnulus_adjoint_le_max {I:Type*}[Fintype I]{K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (r:I→ℝ)(i:I){h:Plane→ℝ}(hm:Measurable h)(x:Plane):
    (∫⁻p,ENNReal.ofReal (h (x+annulusShift (r i) p)) ∂annularAbsMeasure K)≤angularDirectionalMax K r h x:=by
  letI:=angularAbsMeasure_finite hmK hK
  unfold annularAbsMeasure angularDirectionalMax
  have hMe:Measurable (fun p:Circle×ℝ=>ENNReal.ofReal (h (x+annulusShift (r i) p))):=hm.ennreal_ofReal.comp (measurable_const.add (annulusShift_measurable (r i)))
  rw [lintegral_prod _ hMe.aemeasurable]
  exact lintegral_mono fun z=>Finset.le_sup (f:=fun j=>directionalPositiveAvg (r j) h z x) (Finset.mem_univ i)

def actualAnnulusAt (K:Circle→ℂ)(R:ℝ)(f:Plane→ℂ):Plane→ℂ:=
  shiftConvolution annulusParamMeasure (annulusWeight K) (annulusShift R) f
lemma actualAnnulusAt_measurable {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){f:Plane→ℂ}(hmf:Measurable f):Measurable (actualAnnulusAt K R f):=by
  unfold actualAnnulusAt shiftConvolution
  let F:Plane×(Circle×ℝ)→ℂ:=fun p=>annulusWeight K p.2*f (p.1-annulusShift R p.2)
  have hF:Measurable F:=((annulusWeight_measurable hmK).comp measurable_snd).mul
    (hmf.comp (measurable_fst.sub ((annulusShift_measurable R).comp measurable_snd)))
  exact hF.stronglyMeasurable.integral_prod_right'.measurable

lemma actualAnnulusAt_square_majorize {K:Circle→ℂ}(hmK:Measurable K)(hK:Integrable K circleProb)
    (R:ℝ){f:Plane→ℂ}(hmf:Measurable f)(x:Plane):
    ENNReal.ofReal (‖actualAnnulusAt K R f x‖^2)≤angularMass K*
      positiveAnnulus K R (fun y=>ENNReal.ofReal (‖f y‖^2)) x:=by
  let ν:=annularAbsMeasure K
  letI : IsFiniteMeasure (annularAbsMeasure K):=annularAbsMeasure_finite hmK hK
  letI : SigmaFinite (annularAbsMeasure K):=IsFiniteMeasure.toSigmaFinite _
  let F:Circle×ℝ→ℝ≥0∞:=fun p=>ENNReal.ofReal ‖f (x-annulusShift R p)‖
  have hmF:Measurable F:=(hmf.comp (measurable_const.sub (annulusShift_measurable R))).norm.ennreal_ofReal
  have hN:ENNReal.ofReal ‖actualAnnulusAt K R f x‖≤∫⁻p,F p ∂ν:=by
    unfold actualAnnulusAt shiftConvolution
    rw [ofReal_norm_eq_enorm,annularAbsMeasure_lintegral hmK hK hmF]
    refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_ae ?_)
    have hp:∀ᵐp:Circle×ℝ ∂annulusParamMeasure,p.2∈Ioc (1:ℝ) 2:=by
      unfold annulusParamMeasure
      exact (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).2 (Eventually.of_forall fun _=>ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hp] with p hp'
    rw [←ofReal_norm_eq_enorm,norm_mul,ENNReal.ofReal_mul (norm_nonneg _)]
    apply mul_le_mul_right'
    unfold annulusWeight
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [hp'.1])]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ hp'.1.le))
  have h2:=ENNReal.rpow_le_rpow hN (show 0≤(2:ℝ) by norm_num)
  rw [ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num:0≤(2:ℝ)),Real.rpow_two] at h2
  have h3:=lintegral_power_le_mass ν F hmF (p:=2) (by norm_num)
  refine (h2.trans h3).trans_eq ?_
  rw [show ν univ=angularMass K from annularAbsMeasure_mass hmK hK,show (2:ℝ)-1=1 by norm_num,ENNReal.rpow_one]
  simp_rw [F,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num:0≤(2:ℝ)),Real.rpow_two]
  rfl
end
end R324
