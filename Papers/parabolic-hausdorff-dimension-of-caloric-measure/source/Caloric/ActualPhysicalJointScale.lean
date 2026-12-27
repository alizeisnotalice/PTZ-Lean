import Caloric.ActualRenewalClockProductScale
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-! Exact normalized fixed-environment output/input joint
transport with arbitrary time-dependent Markov location kernel.
The physical time input law may be sigma-finite, including unit
injection or a density supported on newest-open windows. The
normalization transports the incoming location law, physical
first-hit transition and whole output-time/input-time joint law
simultaneously. No assumption of pointwise density or independent
input positions is made. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1000000

def actualInputState {n:ℕ}(v:ℝ×Spatial n):SpaceTime n:=(v.2,timeMake v.1)

theorem actualInputState_measurable {n:ℕ}:Measurable (actualInputState (n:=n)):=
  measurable_snd.prodMk (continuous_timeMake.measurable.comp measurable_fst)

def actualPhysicalJointHit {n:ℕ}{D:Set (SpaceTime n)}(hD:IsOpen D)
    (μ:Measure ℝ)(κ:Kernel ℝ (Spatial n)):Measure (SpaceTime n×ℝ):=
  Measure.map (fun v:((ℝ×Spatial n)×SpaceTime n)=>(v.2,v.1.1))
    ((μ⊗ₘκ)⊗ₘ(actualPhysicalHitKernel hD).comap actualInputState actualInputState_measurable)

theorem actualPhysicalJointHit_lintegral {n:ℕ}{D:Set (SpaceTime n)}(hD:IsOpen D)
    (μ:Measure ℝ)[SFinite μ](κ:Kernel ℝ (Spatial n))[IsMarkovKernel κ]
    (F:SpaceTime n×ℝ→ℝ≥0∞)(hF:Measurable F):
    (∫⁻v,F v∂actualPhysicalJointHit hD μ κ)=
      ∫⁻t,(∫⁻x,(∫⁻z,F (z,t)∂actualPhysicalHitKernel hD (x,timeMake t))∂κ t)∂μ:=by
  unfold actualPhysicalJointHit
  let K:Kernel (ℝ×Spatial n) (SpaceTime n):=
    (actualPhysicalHitKernel hD).comap actualInputState actualInputState_measurable
  have hG:Measurable (fun v:((ℝ×Spatial n)×SpaceTime n)=>F (v.2,v.1.1)):=
    hF.comp (measurable_snd.prodMk measurable_fst.fst)
  have hJ:Measurable (fun v:ℝ×Spatial n=>∫⁻z,F (z,v.1)∂K v):=
    hG.lintegral_kernel_prod_right'
  rw [lintegral_map hF (measurable_snd.prodMk measurable_fst.fst)]
  change (∫⁻v,F (v.2,v.1.1)∂((μ⊗ₘκ)⊗ₘK))=_
  rw [Measure.lintegral_compProd hG]
  change (∫⁻v,(∫⁻z,F (z,v.1)∂K v)∂(μ⊗ₘκ))=_
  rw [Measure.lintegral_compProd hJ]
  rfl

def actualScaledLocationKernel {n:ℕ}(d:ℝ≥0)(κ:Kernel ℝ (Spatial n)):
    Kernel ℝ (Spatial n):=
  (κ.comap (fun u:ℝ=>(d:ℝ)*u) (measurable_const.mul measurable_id)).map
    (fun x=>(√(d:ℝ))⁻¹•x)

instance {n:ℕ}(d:ℝ≥0)(κ:Kernel ℝ (Spatial n))[IsMarkovKernel κ]:
    IsMarkovKernel (actualScaledLocationKernel d κ):=by
  let T:ℝ→ℝ:=fun u=>(d:ℝ)*u
  have hT:Measurable T:=measurable_const.mul measurable_id
  let Q:=κ.comap T hT
  letI:IsMarkovKernel Q:=Kernel.IsMarkovKernel.comap κ hT
  let P:Spatial n→Spatial n:=fun x=>(√(d:ℝ))⁻¹•x
  have hP:Measurable P:=(continuous_id.const_smul ((√(d:ℝ))⁻¹)).measurable
  change IsMarkovKernel (Q.map P)
  exact Kernel.IsMarkovKernel.map Q hP

theorem actualScaledLocationKernel_apply {n:ℕ}(d:ℝ≥0)(κ:Kernel ℝ (Spatial n))(u:ℝ):
    actualScaledLocationKernel d κ u=
      Measure.map (fun x=>(√(d:ℝ))⁻¹•x) (κ ((d:ℝ)*u)):=by
  have hS:Measurable (fun x:Spatial n=>(√(d:ℝ))⁻¹•x):=
    continuous_id.const_smul ((√(d:ℝ))⁻¹) |>.measurable
  unfold actualScaledLocationKernel
  rw [Kernel.map_apply _ hS]
  rfl

def actualScaledJointState {n:ℕ}(d:ℝ≥0)(v:SpaceTime n×ℝ):SpaceTime n×ℝ:=
  (actualParabolicNormalize d v.1,v.2/(d:ℝ))

theorem actualScaledJointState_measurable {n:ℕ}(d:ℝ≥0):
    Measurable (actualScaledJointState (n:=n) d):=
  ((actualParabolicNormalize_continuous d).measurable.comp measurable_fst).prodMk
    (measurable_snd.div_const _)

/-- Literal equality of full fixed-environment joint transports
under actual parabolic scaling of every input and output. -/
theorem actualPhysicalJointHit_parabolic_scale {n:ℕ}{d:ℝ≥0}(hd:0<d)
    {D:Set (SpaceTime n)}(hD:IsOpen D)(μ:Measure ℝ)[SFinite μ]
    (κ:Kernel ℝ (Spatial n))[IsMarkovKernel κ]:
    Measure.map (actualScaledJointState d) (actualPhysicalJointHit hD μ κ)=
      actualPhysicalJointHit (actualParabolicNormalizedDomain_open d hD)
        (Measure.map (fun s=>s/(d:ℝ)) μ) (actualScaledLocationKernel d κ):=by
  let N:=actualParabolicNormalize (n:=n) d
  let T:ℝ→ℝ:=fun s=>s/(d:ℝ)
  let P:Spatial n→Spatial n:=fun x=>(√(d:ℝ))⁻¹•x
  let Ω:=actualParabolicNormalizedDomain d D
  let J:=actualPhysicalHitKernel (actualParabolicNormalizedDomain_open d hD)
  let K:=actualScaledLocationKernel d κ
  have hΩ:=actualParabolicNormalizedDomain_open d hD
  have hdR:0<(d:ℝ):=hd
  have hN:Measurable N:=(actualParabolicNormalize_continuous d).measurable
  have hT:Measurable T:=measurable_id.div_const _
  have hP:Measurable P:=(continuous_id.const_smul ((√(d:ℝ))⁻¹)).measurable
  letI:SFinite (Measure.map T μ):=inferInstance
  apply Measure.ext_of_lintegral
  intro F hF
  rw [lintegral_map hF (actualScaledJointState_measurable d)]
  change (∫⁻v,(F∘actualScaledJointState d) v∂actualPhysicalJointHit hD μ κ)=
    ∫⁻v,F v∂actualPhysicalJointHit hΩ (Measure.map T μ) K
  rw [actualPhysicalJointHit_lintegral hD μ κ _ (hF.comp (actualScaledJointState_measurable d)),
    actualPhysicalJointHit_lintegral hΩ (Measure.map T μ) K F hF]
  let G:ℝ→ℝ≥0∞:=fun u=>∫⁻y,(∫⁻z,F (z,u)∂J (y,timeMake u))∂K u
  have hG₀:Measurable (fun v:ℝ×Spatial n=>∫⁻z,F (z,v.1)∂
      (J.comap actualInputState actualInputState_measurable) v):=
    (hF.comp (measurable_snd.prodMk measurable_fst.fst)).lintegral_kernel_prod_right'
  have hG:Measurable G:=hG₀.lintegral_kernel_prod_right'
  change (∫⁻t,(∫⁻x,(∫⁻z,F (N z,T t)∂actualPhysicalHitKernel hD (x,timeMake t))∂κ t)∂μ)=
    ∫⁻u,G u∂Measure.map T μ
  rw [lintegral_map hG hT]
  apply lintegral_congr
  intro t
  unfold G
  have hTime:(d:ℝ)*(T t)=t:=by unfold T;field_simp [hdR.ne']
  have hK:K (T t)=Measure.map P (κ t):=by
    unfold K
    rw [actualScaledLocationKernel_apply d κ,hTime]
  rw [hK]
  let A:Spatial n→ℝ≥0∞:=fun y=>∫⁻z,F (z,T t)∂J (y,timeMake (T t))
  have hA:Measurable A:=hG₀.comp (measurable_const.prodMk measurable_id)
  change _=∫⁻y,A y∂Measure.map P (κ t)
  rw [lintegral_map hA hP]
  apply lintegral_congr
  intro x
  have hState:N (x,timeMake t)=(P x,timeMake (T t)):=rfl
  have hLaw:Measure.map N (actualPhysicalHitKernel hD (x,timeMake t))=
      J (P x,timeMake (T t)):=by
    rw [←hState]
    exact actualPhysicalHitKernel_parabolic_scale hd hD (x,timeMake t)
  unfold A
  rw [←hLaw]
  have hF':Measurable (fun z:SpaceTime n=>F (z,T t)):=
    hF.comp (measurable_id.prodMk measurable_const)
  exact (lintegral_map hF' hN).symm

/-- For weighted physical time input f, the actual normalized
joint law has the exact d f(d u) density, not the original f
evaluated at normalized time without its Jacobian. -/
theorem actualPhysicalJointHit_parabolic_density {n:ℕ}{d:ℝ≥0}(hd:0<d)
    {D:Set (SpaceTime n)}(hD:IsOpen D)(f:ℝ→ℝ≥0∞)(hf:Measurable f)
    (κ:Kernel ℝ (Spatial n))[IsMarkovKernel κ]:
    Measure.map (actualScaledJointState d) (actualPhysicalJointHit hD (volume.withDensity f) κ)=
      actualPhysicalJointHit (actualParabolicNormalizedDomain_open d hD)
        (volume.withDensity (fun u=>(d:ℝ≥0∞)*f ((d:ℝ)*u))) (actualScaledLocationKernel d κ):=by
  rw [actualPhysicalJointHit_parabolic_scale hd hD,actual_time_normalize_density hd f hf]

end Caloric.Actual
