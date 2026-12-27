import Caloric.ActualRenewalExponentialHazard
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Genuine independent Palm coordinates and an exact age-conditioned
Fubini formula on the stationary length-biased suspension. -/
noncomputable section
open scoped ENNReal NNReal Topology
namespace Caloric.Actual
open Set Filter Real MeasureTheory ProbabilityTheory Function

theorem renewalPalm_iIndep:
    iIndepFun (fun (k:ℤ)(ω:RenewalSample)=>ω k) renewalPalm:=by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun k=>measurable_pi_apply k)]
  change Measure.map id renewalPalm=Measure.infinitePi (fun k:ℤ=>Measure.map (fun ω:RenewalSample=>ω k) renewalPalm)
  rw [Measure.map_id]
  have H:∀k:ℤ,Measure.map (fun ω:RenewalSample=>ω k) renewalPalm=unitExponential:=
    fun k=>Measure.infinitePi_map_eval _ k
  simp_rw [H]
  rfl

/-- All ordinary gaps under the Palm law are genuinely iid; arbitrary
subfamilies retain their actual infinite product distribution. -/
theorem renewalPalm_subfamily_law (s:Set ℤ):
    Measure.map (fun (ω:RenewalSample)(k:s)=>ω k) renewalPalm=
      Measure.infinitePi (fun _ : s=>unitExponential):=by
  have h:=renewalPalm_iIndep.precomp (g:=fun k:s=>(k:ℤ)) Subtype.val_injective
  have H:=h.map_fun_eq_infinitePi_map (fun k:s=>measurable_pi_apply (k:ℤ))
  have he:∀k:s,Measure.map (fun ω:RenewalSample=>ω k) renewalPalm=unitExponential:=
    fun k=>Measure.infinitePi_map_eval _ (k:ℤ)
  simpa only [he] using H

theorem renewalPalm_disjoint_subfamilies (s t:Set ℤ)(hst:Disjoint s t):
    Measure.map (fun ω:RenewalSample=>((fun k:s=>ω k),(fun k:t=>ω k))) renewalPalm=
      (Measure.infinitePi (fun _:s=>unitExponential)).prod
        (Measure.infinitePi (fun _:t=>unitExponential)):=by
  have h:=iIndepFun.indepFun_set s t hst renewalPalm_iIndep
    (fun k=>measurable_pi_apply k)
  have hs:Measurable (fun (ω:RenewalSample)(k:s)=>ω k):=
    measurable_pi_iff.mpr (fun k=>measurable_pi_apply (k:ℤ))
  have ht:Measurable (fun (ω:RenewalSample)(k:t)=>ω k):=
    measurable_pi_iff.mpr (fun k=>measurable_pi_apply (k:ℤ))
  have H:=h.map_prod_eq_prod_map_map hs.aemeasurable ht.aemeasurable
  rw [renewalPalm_subfamily_law,renewalPalm_subfamily_law] at H
  exact H

abbrev RenewalPastIndex:= {k:ℤ // k<0}
abbrev RenewalPastSample:=RenewalPastIndex→ℝ
abbrev RenewalPastView:=RenewalPastSample×ℝ

def renewalPast (ω:RenewalSample):RenewalPastSample:=fun k=>ω k

def renewalPastLaw:Measure RenewalPastSample:=Measure.map renewalPast renewalPalm

theorem renewalPast_measurable:Measurable renewalPast:=
  measurable_pi_iff.mpr (fun k=>measurable_pi_apply (k:ℤ))

theorem renewalPastLaw_eq:
    renewalPastLaw=Measure.infinitePi (fun _:RenewalPastIndex=>unitExponential):=
  renewalPalm_subfamily_law (Iio (0:ℤ))

instance renewalPastLaw_probability:IsProbabilityMeasure renewalPastLaw:=by
  rw [renewalPastLaw_eq]
  infer_instance

/-- The entire past ordinary-gap sample and the current Palm
exponential coordinate form exactly a product probability. -/
theorem renewalPalm_past_present:
    Measure.map (fun ω:RenewalSample=>(renewalPast ω,ω 0)) renewalPalm=
      renewalPastLaw.prod unitExponential:=by
  let S:Set ℤ:=Iio 0
  let T:Set ℤ:={0}
  have hST:Disjoint S T:=by
    rw [Set.disjoint_left]
    intro k hk ht
    have he:k=0:=Set.mem_singleton_iff.mp ht
    have hh:k<0:=hk
    omega
  have h:=iIndepFun.indepFun_set S T hST renewalPalm_iIndep
    (fun k=>measurable_pi_apply k)
  let k:T:=⟨0,Set.mem_singleton 0⟩
  have H:=h.comp measurable_id (measurable_pi_apply k)
  have hInd:IndepFun renewalPast (fun ω:RenewalSample=>ω 0) renewalPalm:=H
  have J:=hInd.map_prod_eq_prod_map_map renewalPast_measurable.aemeasurable
    (measurable_pi_apply (0:ℤ)).aemeasurable
  have he:Measure.map (fun ω:RenewalSample=>ω 0) renewalPalm=unitExponential:=
    Measure.infinitePi_map_eval _ 0
  rw [he] at J
  exact J

def renewalPastView (w:RenewalSample×ℝ):RenewalPastView:=(renewalPast w.1,w.2)

theorem renewalPastView_measurable:Measurable renewalPastView:=
  (renewalPast_measurable.comp measurable_fst).prodMk measurable_snd

def renewalPresentView (w:RenewalSample×ℝ):RenewalPastView×ℝ:=(renewalPastView w,w.1 0)

theorem renewalPresentView_measurable:Measurable renewalPresentView:=
  renewalPastView_measurable.prodMk ((measurable_pi_apply 0).comp measurable_fst)

/-- Actual length-biased phase law: conditioning on ANY measurable
function of ordinary past gaps and age can be reduced to a separate
one-dimensional current-gap integral. The factor 1/27 is literal. -/
theorem renewal_clock_past_current_lintegral
    (F:RenewalPastView×ℝ→ℝ≥0∞)(hF:Measurable F):
    (∫⁻w,F (renewalPresentView w) ∂renewalClockMeasure)=
      (1/27:ℝ≥0∞)*∫⁻u:ℝ,∫⁻p:RenewalPastSample,∫⁻x:ℝ,
        (if 0≤u∧u<renewalOrdinaryGap x then F ((p,u),x) else 0)
          ∂unitExponential ∂renewalPastLaw:=by
  let G:RenewalSample×ℝ→ℝ≥0∞:=renewalPhaseDomain.indicator (F∘renewalPresentView)
  have hG:Measurable G:=(hF.comp renewalPresentView_measurable).indicator renewalPhaseDomain_measurable
  rw [renewalClockMeasure,lintegral_smul_measure,←lintegral_indicator renewalPhaseDomain_measurable]
  change (1/27:ℝ≥0∞)*(∫⁻w,G w ∂renewalPalm.prod volume)=_
  rw [lintegral_prod_symm' G hG]
  apply congrArg (fun v:ℝ≥0∞=>(1/27:ℝ≥0∞)*v)
  apply lintegral_congr_ae
  filter_upwards [] with u
  let J:RenewalPastSample×ℝ→ℝ≥0∞:=fun v=>
    if 0≤u∧u<renewalOrdinaryGap v.2 then F ((v.1,u),v.2) else 0
  have hGapMeas:Measurable (fun v:RenewalPastSample×ℝ=>renewalOrdinaryGap v.2):=by
    unfold renewalOrdinaryGap;fun_prop
  have hJ₀:MeasurableSet {v:RenewalPastSample×ℝ|0≤u∧u<renewalOrdinaryGap v.2}:=
    (MeasurableSet.const (0≤u)).inter
      (measurableSet_lt measurable_const hGapMeas)
  have hJ:Measurable J:=Measurable.ite hJ₀ (hF.comp (by fun_prop)) measurable_const
  have hP:Measurable (fun ω:RenewalSample=>(renewalPast ω,ω 0)):=
    renewalPast_measurable.prodMk (measurable_pi_apply 0)
  have he:(fun ω:RenewalSample=>G (ω,u))=(fun ω=>J (renewalPast ω,ω 0)):=by
    funext ω
    unfold G J renewalPresentView renewalPastView
    by_cases hh:0≤u∧u<renewalOrdinaryGap (ω 0)
    · have hm:(ω,u)∈renewalPhaseDomain:=hh
      rw [indicator_of_mem hm,if_pos hh]
      rfl
    · have hm:(ω,u)∉renewalPhaseDomain:=hh
      rw [indicator_of_notMem hm,if_neg hh]
  rw [he,←lintegral_map hJ hP,renewalPalm_past_present,lintegral_prod J hJ.aemeasurable]

end Caloric.Actual
