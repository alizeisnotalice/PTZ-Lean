import Caloric.ActualUnitSurvivor
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! True unit incoming survivor law per group over the entire past,
with arbitrary measurable probability kernel for physical locations.
The law is exactly the integral of actual killed path laws. The
measure product a.e. commutation justifies summing the transition
bounds without a simultaneous-version assumption. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Function Finset

abbrev UnitInputState := ℝ×Spatial 1

def unitInjectionInput (a:ℝ) (opened:Set ℝ) (κ:Kernel ℝ (Spatial 1)) : Measure UnitInputState :=
  (volume.restrict (Iio a∩opened))⊗ₘκ

instance unitInjectionInput_sFinite (a:ℝ)(opened:Set ℝ)(κ:Kernel ℝ (Spatial 1))[IsMarkovKernel κ] :
    SFinite (unitInjectionInput a opened κ) := by
  unfold unitInjectionInput
  infer_instance

def unitInjectionStart (a:ℝ) (z:UnitInputState):KilledStart 1:=((z.2,timeMake z.1),(a-z.1).toNNReal)

lemma unitInjectionStart_measurable (a:ℝ):Measurable (unitInjectionStart a) :=
  (measurable_snd.prodMk (continuous_timeMake.measurable.comp measurable_fst)).prodMk
    (continuous_real_toNNReal.measurable.comp (measurable_const.sub measurable_fst))

lemma unitInjectionInput_time_AE (a:ℝ) (opened:Set ℝ)(hOpen:MeasurableSet opened)
    (κ:Kernel ℝ (Spatial 1))[IsMarkovKernel κ] :
    ∀ᵐz∂unitInjectionInput a opened κ,z.1<a := by
  unfold unitInjectionInput
  apply Measure.ae_compProd_of_ae_ae (measurableSet_lt measurable_fst measurable_const)
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Iio.inter hOpen)] with s hs
  exact ae_of_all _ (fun _=>hs.1)

lemma unitInjectionInput_support_AE (a:ℝ) (opened:Set ℝ)(hOpen:MeasurableSet opened)
    (κ:Kernel ℝ (Spatial 1))[IsMarkovKernel κ] {U:Set (Spatial 1)}(hU:MeasurableSet U)
    (hSupp:∀s,∀ᵐx∂κ s,x∈U):∀ᵐz∂unitInjectionInput a opened κ,z.2∈U := by
  unfold unitInjectionInput
  exact Measure.ae_compProd_of_ae_ae (measurable_snd hU) (ae_of_all _ hSupp)

def unitInjectionSurvivor (a:ℝ) (opened:Set ℝ)(κ:Kernel ℝ (Spatial 1)) {Ω:Set (SpaceTime 1)}
    (hΩ:IsOpen Ω):Measure (Spatial 1):=
  (unitInjectionInput a opened κ).bind (fun z=>killedPositionLaw .forward Ω (unitInjectionStart a z))

def unitInjectionDensity (a:ℝ) (opened:Set ℝ)(κ:Kernel ℝ (Spatial 1)) {Ω:Set (SpaceTime 1)}
    (hΩ:IsOpen Ω) (y:Spatial 1):ℝ≥0∞:=
  ∫⁻z,killedJointDensity .forward hΩ (unitInjectionStart a z) y∂unitInjectionInput a opened κ

lemma unitInjectionDensity_measurable (a:ℝ)(opened:Set ℝ)(κ:Kernel ℝ (Spatial 1))[IsMarkovKernel κ]
    {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω):Measurable (unitInjectionDensity a opened κ hΩ) := by
  unfold unitInjectionDensity
  exact ((killedJointDensity_measurable .forward hΩ).comp
    ((unitInjectionStart_measurable a |>.comp measurable_snd).prodMk measurable_fst)).lintegral_prod_right'

set_option maxHeartbeats 1000000 in
/-- Exact actual unit-input survivor law (whole past). No compact
input-time cutoff is imposed. -/
theorem actual_unitInjection_survivor_density (a:ℝ)(opened:Set ℝ)(hOpen:MeasurableSet opened)
    (κ:Kernel ℝ (Spatial 1))[IsMarkovKernel κ] {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω):
    unitInjectionSurvivor a opened κ hΩ=volume.withDensity (unitInjectionDensity a opened κ hΩ) := by
  let M:=unitInjectionInput a opened κ
  letI : SFinite M:=unitInjectionInput_sFinite a opened κ
  let K (z:UnitInputState):=killedPositionLaw .forward Ω (unitInjectionStart a z)
  have hK:Measurable K:=(Kernel.measurable (killedPositionKernel .forward hΩ)).comp (unitInjectionStart_measurable a)
  let F0 (v:KilledStart 1×Spatial 1):ℝ≥0∞:=killedJointDensity .forward hΩ v.1 v.2
  let J (v:UnitInputState×Spatial 1):KilledStart 1×Spatial 1:=(unitInjectionStart a v.1,v.2)
  let F:=F0∘J
  have hF0:Measurable F0:=killedJointDensity_measurable .forward hΩ
  have hJ:Measurable J:=((unitInjectionStart_measurable a |>.comp measurable_fst).prodMk measurable_snd)
  have hF:Measurable F:=hF0.comp hJ
  apply Measure.ext_of_lintegral
  intro g hg
  unfold unitInjectionSurvivor
  rw [Measure.lintegral_bind hK.aemeasurable hg.aemeasurable,lintegral_withDensity_eq_lintegral_mul _
    (unitInjectionDensity_measurable a opened κ hΩ) hg]
  have he:∀ᵐz∂M,(∫⁻y,g y∂K z)=∫⁻y,F (z,y)*g y := by
    filter_upwards [unitInjectionInput_time_AE a opened hOpen κ] with z hz
    have hD:0<(unitInjectionStart a z).2:=Real.toNNReal_pos.2 (sub_pos.2 hz)
    have hMeas : Measurable (fun y:Spatial 1=>F (z,y)):=hF.comp (measurable_const.prodMk measurable_id)
    have hExact : volume.withDensity (fun y=>F (z,y))=K z:=killedJointDensity_exact .forward hΩ (unitInjectionStart a z) hD
    rw [←hExact,lintegral_withDensity_eq_lintegral_mul _ hMeas hg]
    rfl
  calc
    _=∫⁻z,∫⁻y,F (z,y)*g y∂volume∂M := lintegral_congr_ae he
    _=∫⁻y,∫⁻z,F (z,y)*g y∂M∂volume := by
      have hM:Measurable (fun p:UnitInputState×Spatial 1=>F p*g p.2):=hF.mul (hg.comp measurable_snd)
      rw [←lintegral_prod _ hM.aemeasurable,lintegral_prod_symm _ hM.aemeasurable]
    _=_:=by
      apply lintegral_congr
      intro y
      have hSec : Measurable (fun z:UnitInputState=>F (z,y)):=hF.comp (measurable_id.prodMk measurable_const)
      exact lintegral_mul_const _ hSec

def unitInjectionEnvelope (a L:ℝ)(C:Set (Spatial 1))(opened:Set ℝ)(κ:Kernel ℝ (Spatial 1)) (y:Spatial 1):ℝ≥0∞ :=
  ∫⁻z,literalSurvivorMajorant L C (a-z.1) z.2 y∂unitInjectionInput a opened κ

lemma unitInjectionEnvelope_measurable (a L:ℝ)(C:Set (Spatial 1))(opened:Set ℝ)
    (κ:Kernel ℝ (Spatial 1))[IsMarkovKernel κ]:Measurable (unitInjectionEnvelope a L C opened κ) := by
  unfold unitInjectionEnvelope
  exact ((literalSurvivorMajorant_measurable L C).comp
    ((measurable_const.sub measurable_snd.fst).prodMk (measurable_snd.snd.prodMk measurable_fst))).lintegral_prod_right'

set_option maxHeartbeats 1000000 in
/-- True a.e. density bound under the product of incoming physical
state measure and endpoint Lebesgue measure, then commute the a.e.
quantifiers. This is the actual Tonelli receiver for arbitrary location
laws, including singular probabilities. -/
theorem actual_unitInjection_density_envelope {K N:ℕ}(hK:16≤K){A:ℝ≥0}(hA:1≤A)
    (u:ℕ→ℤ→ℝ)(hSep:∀k<N,∀i j,i<j→26*(A:ℝ)*anchorRad (2*K) k≤u k j-u k i)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)
    (a:ℝ)(opened:Set ℝ)(hOpen:MeasurableSet opened)(κ:Kernel ℝ (Spatial 1))[IsMarkovKernel κ]
    (hSupp:∀s,∀ᵐx∂κ s,x∈C):
    let Ω:=(compactAbsorbingTarget C (2*K) A u (some N))ᶜ
    let hΩ:IsOpen Ω:=(compactAbsorbingTarget_closed hC.isClosed (2*K) A u (some N)).isOpen_compl
    unitInjectionDensity a opened κ hΩ≤ᵐ[volume] unitInjectionEnvelope a (√(A:ℝ)) C opened κ := by
  dsimp
  let Ω:=(compactAbsorbingTarget C (2*K) A u (some N))ᶜ
  have hΩ:IsOpen Ω:=(compactAbsorbingTarget_closed hC.isClosed (2*K) A u (some N)).isOpen_compl
  let M:=unitInjectionInput a opened κ
  letI : SFinite M:=unitInjectionInput_sFinite a opened κ
  let F0 (v:KilledStart 1×Spatial 1):=killedJointDensity .forward hΩ v.1 v.2
  let J (v:UnitInputState×Spatial 1):KilledStart 1×Spatial 1:=(unitInjectionStart a v.1,v.2)
  let F:=F0∘J
  let G0 (v:ℝ×(Spatial 1×Spatial 1)):=literalSurvivorMajorant (√(A:ℝ)) C v.1 v.2.1 v.2.2
  let B (v:UnitInputState×Spatial 1):ℝ×(Spatial 1×Spatial 1):=(a-v.1.1,(v.1.2,v.2))
  let G:=G0∘B
  have hF0:Measurable F0:=killedJointDensity_measurable .forward hΩ
  have hJ:Measurable J:=((unitInjectionStart_measurable a |>.comp measurable_fst).prodMk measurable_snd)
  have hF:Measurable F:=hF0.comp hJ
  have hG0:Measurable G0:=literalSurvivorMajorant_measurable _ _
  have hB:Measurable B:=((measurable_const.sub measurable_fst.fst).prodMk (measurable_fst.snd.prodMk measurable_snd))
  have hG:Measurable G:=hG0.comp hB
  have hAE:∀ᵐz∂M,∀ᵐy∂volume,F (z,y)≤G (z,y) := by
    filter_upwards [unitInjectionInput_time_AE a opened hOpen κ,
      unitInjectionInput_support_AE a opened hOpen κ hC.isClosed.measurableSet hSupp] with z hz hx
    have hD:0<(a-z.1).toNNReal:=Real.toNNReal_pos.2 (sub_pos.2 hz)
    have hh:=literal_survivor_majorant_actual hK hA u hSep hC hCn z.1 z.2 hx hD
    unfold F F0 J G G0 B unitInjectionStart
    rwa [Real.coe_toNNReal _ (sub_nonneg.2 hz.le)] at hh
  have hSwap:∀ᵐy∂(volume:Measure (Spatial 1)),∀ᵐz∂M,F (z,y)≤G (z,y) :=
    (Measure.ae_ae_comm (p:=fun z:UnitInputState=>fun y:Spatial 1=>F (z,y)≤G (z,y)) (measurableSet_le hF hG)).mp hAE
  filter_upwards [hSwap] with y hy
  exact lintegral_mono_ae hy

end Caloric.Actual
