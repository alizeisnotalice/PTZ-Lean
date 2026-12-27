import Caloric.ActualPairFamilySectionJoint
import Caloric.ActualConditionalMeasureEquality

/-! An exact a.e. phase conditional identity, derived from the
global family density and the true fixed-phase physical run.
The actual finite entrance measure gives finite sections.
No measurable choice of pointwise RN densities is assumed. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1200000
variable {W:Type*}[MeasurableSpace W]

def pairFamilyDensitySection (T:W×PairOutput→ℝ≥0∞)(z:W×RenewalPhase):Measure ℝ:=
  volume.withDensity (fun t=>T (z.1,(z.2,t)))

theorem pairFamilyDensitySection_measurable {T:W×PairOutput→ℝ≥0∞}(hT:Measurable T)
    (E:Set ℝ)(hE:MeasurableSet E):
    Measurable (fun z:W×RenewalPhase=>pairFamilyDensitySection T z E):=by
  let A:((W×RenewalPhase)×ℝ)→W×PairOutput:=fun z=>(z.1.1,(z.1.2,z.2))
  have hA:Measurable A:=measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have he(z:W×RenewalPhase):pairFamilyDensitySection T z E=∫⁻t,T (A (z,t))∂volume.restrict E:=by
    unfold pairFamilyDensitySection
    rw [withDensity_apply _ hE]
  simp_rw [he]
  exact (hT.comp hA).lintegral_prod_right'

theorem pairFamilyDensitySection_rect (μ:Measure W)
    {T:W×PairOutput→ℝ≥0∞}(hT:Measurable T)
    (D:Set (W×RenewalPhase))(hD:MeasurableSet D)(E:Set ℝ)(hE:MeasurableSet E):
    (∫⁻z in D,pairFamilyDensitySection T z E∂μ.prod renewalClockMeasure)=
      ∫⁻v,D.indicator (fun _=>1) (v.1,v.2.1)*E.indicator (fun _=>1) v.2.2
        ∂(μ.prod pairOutputReference).withDensity T:=by
  let H:W×PairOutput→ℝ≥0∞:=fun v=>D.indicator (fun _=>1) (v.1,v.2.1)*E.indicator (fun _=>1) v.2.2
  have hH:Measurable H:=((measurable_const.indicator hD).comp (measurable_fst.prodMk measurable_snd.fst)).mul
    ((measurable_const.indicator hE).comp measurable_snd.snd)
  change _=∫⁻v,H v∂(μ.prod pairOutputReference).withDensity T
  rw [lintegral_withDensity_eq_lintegral_mul _ hT hH,←lintegral_indicator hD]
  letI:SFinite pairOutputReference:=by unfold pairOutputReference;infer_instance
  rw [lintegral_prod _ ((pairFamilyDensitySection_measurable hT E hE).indicator hD).aemeasurable,
    lintegral_prod _ (hT.mul hH).aemeasurable]
  apply lintegral_congr
  intro w
  let G:PairOutput→ℝ≥0∞:=fun v=>T (w,v)*H (w,v)
  have hG:Measurable G:=(hT.mul hH).comp (measurable_const.prodMk measurable_id)
  change _=∫⁻v,G v∂renewalClockMeasure.prod (volume:Measure ℝ)
  rw [lintegral_prod _ hG.aemeasurable]
  apply lintegral_congr
  intro v
  let F:W×RenewalPhase→ℝ≥0∞:=fun z=>pairFamilyDensitySection T z E
  change D.indicator F (w,v)=∫⁻t,G (v,t)∂volume
  by_cases h:(w,v)∈D
  · simp only [Set.indicator_of_mem h,G,H,one_mul,F]
    unfold pairFamilyDensitySection
    rw [withDensity_apply _ hE,←lintegral_indicator hE]
    apply lintegral_congr
    intro t
    by_cases ht:t∈E <;> simp [Set.indicator_apply,ht]
  · simp [Set.indicator_of_notMem h,G,H]

theorem pairFamilyConditional_eq_density
    (μ:Measure W)[SigmaFinite μ](origin dest:Bool)
    {f:W×ℝ→ℝ≥0∞}(hf:Measurable f)
    (T:W×PairOutput→ℝ≥0∞)(hT:Measurable T)
    (hDensity:actualFamilyWeightedOutput μ (pairGlobalJoint origin dest) f=
      (μ.prod pairOutputReference).withDensity T)
    (hMass:∀ᵐw∂μ,(∫⁻s,f (w,s)∂volume)≠⊤):
    pairFamilyConditional origin dest f=ᵐ[μ.prod renewalClockMeasure]pairFamilyDensitySection T:=by
  apply actual_conditional_measure_equality (μ.prod renewalClockMeasure)
  · intro u v;exact pairFamilyConditional_sectionMeasurable origin dest hf _ measurableSet_Ioc
  · intro u v;exact pairFamilyDensitySection_measurable hT _ measurableSet_Ioc
  · intro D hD u v
    rw [pairFamilyConditional_rect μ origin dest hf D hD _ measurableSet_Ioc,
      pairFamilyDensitySection_rect μ hT D hD _ measurableSet_Ioc,hDensity]
  · have hM:∀ᵐz∂μ.prod renewalClockMeasure,(∫⁻s,f (z.1,s)∂volume)≠⊤:=
      (Measure.quasiMeasurePreserving_fst (μ:=μ) (ν:=renewalClockMeasure)).ae hMass
    filter_upwards [hM] with z hz n
    exact ne_top_of_le_ne_top hz ((measure_mono (subset_univ _)).trans
      (pairFamilyConditional_mass_le origin dest hf z))

theorem pairFamilySplit_conditional_eq
    (μ:Measure W)[SigmaFinite μ](side:Bool)
    {f g:W×ℝ→ℝ≥0∞}(hf:Measurable f)(hg:Measurable g)
    (hfMass:∀ᵐw∂μ,(∫⁻s,f (w,s)∂volume)≠⊤)
    (hgMass:∀ᵐw∂μ,(∫⁻s,g (w,s)∂volume)≠⊤):
    ∀ᵐz∂μ.prod renewalClockMeasure,
      pairFamilyConditional false side f z+pairFamilyConditional true side g z=
        pairFamilyDensitySection (pairFamilySplitDensity side f g) z:=by
  have hF:=pairFamilyConditional_eq_density μ false side hf (pairFamilyPureDensity side f)
    (pairFamilyPureDensity_measurable side hf) (pairFamilyPure_actual_density μ side hf) hfMass
  have hG:=pairFamilyConditional_eq_density μ true side hg (pairFamilyPureDensity (!side) g)
    (pairFamilyPureDensity_measurable (!side) hg) (pairFamilyLeft_actual_density μ side hg) hgMass
  filter_upwards [hF,hG] with z hz hz'
  change pairFamilyConditional false side f z=pairFamilyDensitySection (pairFamilyPureDensity side f) z at hz
  change pairFamilyConditional true side g z=pairFamilyDensitySection (pairFamilyPureDensity (!side) g) z at hz'
  rw [hz,hz']
  unfold pairFamilyDensitySection pairFamilySplitDensity
  exact (withDensity_add_left ((pairFamilyPureDensity_measurable side hf).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))) _).symm
end Caloric.Actual
