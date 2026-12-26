import R324.ActualAngularMultiplierDecay
import R324.ActualCircleKernel
namespace R324
open MeasureTheory Set Filter Complex Real
open scoped ENNReal NNReal Topology Classical ComplexConjugate Interval
noncomputable section
set_option maxHeartbeats 2000000
variable {X:Type*}[MeasurableSpace X]

lemma radialIntervalProbability:IsProbabilityMeasure (volume.restrict (Ioc (1:ℝ) 2)):=⟨by
  norm_num [Measure.restrict_apply_univ,Real.volume_Ioc]⟩

lemma radialOscPhase_pair_measurable {a:X→ℝ}(ha:Measurable a):
    Measurable (fun p:X×ℝ=>(p.2:ℂ)⁻¹*oscPhase (a p.1) p.2):=by
  have h1:Measurable (fun p:X×ℝ=>(a p.1:ℂ)):=Complex.continuous_ofReal.measurable.comp (ha.comp measurable_fst)
  have h2:Measurable (fun p:X×ℝ=>(p.2:ℂ)):=Complex.continuous_ofReal.measurable.comp measurable_snd
  exact h2.inv.mul (Complex.continuous_exp.measurable.comp ((h1.mul h2).mul_const I))

lemma radialIntegral_pair_integrable (μ:Measure X)[SigmaFinite μ]{a:X→ℝ}{b:X→ℂ}
    (ha:Measurable a)(hmb:Measurable b)(hb:Integrable b μ):
    Integrable (fun p:X×ℝ=>b p.1*((p.2:ℂ)⁻¹*oscPhase (a p.1) p.2))
      (μ.prod (volume.restrict (Ioc (1:ℝ) 2))):=by
  let η:Measure ℝ:=volume.restrict (Ioc (1:ℝ) 2)
  haveI:IsProbabilityMeasure η:=radialIntervalProbability
  have hm:Measurable (fun p:X×ℝ=>b p.1*((p.2:ℂ)⁻¹*oscPhase (a p.1) p.2)):=
    (hmb.comp measurable_fst).mul (radialOscPhase_pair_measurable ha)
  apply (integrable_fst_prob (ν:=η) hb.norm).mono' hm.aestronglyMeasurable
  have hAE:∀ᵐp ∂μ.prod η,p.2∈Ioc (1:ℝ) 2:=(Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioc)).2 (Eventually.of_forall fun _=>ae_restrict_mem measurableSet_Ioc)
  filter_upwards [hAE] with p ht
  change ‖b p.1*((p.2:ℂ)⁻¹*oscPhase (a p.1) p.2)‖≤‖b p.1‖
  rw [norm_mul,norm_mul,oscPhase_norm,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith [ht.1]),mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (inv_le_one_of_one_le₀ ht.1.le)

theorem actual_radial_integral_swap (μ:Measure X)[SigmaFinite μ]{a:X→ℝ}{b:X→ℂ}
    (ha:Measurable a)(hmb:Measurable b)(hb:Integrable b μ):
    (∫t in Ioc (1:ℝ) 2,(t:ℂ)⁻¹*(∫p,b p*oscPhase (a p) t ∂μ))=
      ∫p,b p*radialOscillation (a p) ∂μ:=by
  let η:Measure ℝ:=volume.restrict (Ioc (1:ℝ) 2)
  let F:X×ℝ→ℂ:=fun p=>b p.1*((p.2:ℂ)⁻¹*oscPhase (a p.1) p.2)
  have hi:Integrable F (μ.prod η):=radialIntegral_pair_integrable μ ha hmb hb
  change (∫t,(t:ℂ)⁻¹*(∫p,b p*oscPhase (a p) t ∂μ) ∂η)=_
  simp_rw [←integral_const_mul]
  have he:∀(t:ℝ)(p:X),(t:ℂ)⁻¹*(b p*oscPhase (a p) t)=F (p,t):=by intro t p;unfold F;ring
  simp_rw [he]
  rw [←integral_prod_symm _ hi,integral_prod _ hi]
  simp_rw [F,integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun p=>by
    change b p*(∫t in Ioc (1:ℝ) 2,(t:ℂ)⁻¹*oscPhase (a p) t)=b p*radialOscillation (a p)
    unfold radialOscillation
    rw [intervalIntegral.integral_of_le (by norm_num)])
end
end R324
