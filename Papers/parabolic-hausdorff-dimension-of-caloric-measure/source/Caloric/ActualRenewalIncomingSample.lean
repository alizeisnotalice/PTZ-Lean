import Caloric.ActualRenewalTailContact
import Caloric.ActualRenewalGroupQuantile
import Caloric.ActualRenewalFinitePatch

/-! Actual input experiment: finite independent accepted clocks,
Lebesgue incoming time with its adapted nonnegative density, one
independent uniform for the possibly singular conditional
location, and an independent entire Wiener path. Splitting an
actual selected phase is exactly measure-preserving and the
genuine sampled input point has precisely the selected INITIAL
past measurability. Thus every younger-prefix contact time is
causal on that phase section, even for singular Cantor locations.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 850000

def renewalScalarPoint (s:ℝ):Spatial 1:=WithLp.toLp 2 (fun _:Fin 1=>s)

theorem renewalScalarPoint_continuous:Continuous renewalScalarPoint:=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun _=>continuous_id))

def renewalScalarCarrier (C:Set (Spatial 1)):Set ℝ:=renewalScalarPoint ⁻¹' C

theorem renewalScalarCarrier_measurable {C:Set (Spatial 1)}(hC:MeasurableSet C):
    MeasurableSet (renewalScalarCarrier C):=renewalScalarPoint_continuous.measurable hC

abbrev RenewalIncomingParam (n:ℕ):=RenewalFamily (n+1)×ℝ
abbrev RenewalInputExternal:=ℝ×(ℝ×SpatialPath 1)
abbrev RenewalExperiment (n:ℕ):=RenewalFamily (n+1)×RenewalInputExternal
abbrev RenewalOutside (n:ℕ):=RenewalFamily n×RenewalInputExternal

def renewalInputExternalLaw:Measure RenewalInputExternal:=
  (volume:Measure ℝ).prod (renewalUnitUniform.prod (wienerMeasure 1))

instance :SigmaFinite renewalInputExternalLaw:=by
  unfold renewalInputExternalLaw
  infer_instance

def renewalExperimentLaw (n:ℕ):Measure (RenewalExperiment n):=
  (renewalEnvironment (n+1)).prod renewalInputExternalLaw

def renewalOutsideLaw (n:ℕ):Measure (RenewalOutside n):=
  (renewalEnvironment n).prod renewalInputExternalLaw

instance (n:ℕ):SigmaFinite (renewalExperimentLaw n):=by
  unfold renewalExperimentLaw
  infer_instance

instance (n:ℕ):SigmaFinite (renewalOutsideLaw n):=by
  unfold renewalOutsideLaw
  infer_instance

def renewalExperimentParam {n:ℕ}(v:RenewalExperiment n):RenewalIncomingParam n:=
  (v.1,v.2.1)

theorem renewalExperimentParam_measurable (n:ℕ):Measurable (renewalExperimentParam (n:=n)):=
  measurable_fst.prodMk measurable_snd.fst

/-- Actual Borel incoming sampling. Even exceptional uniforms use
a fixed group point of C; on actual supported conditional laws
the retraction preserves the original conditional distribution. -/
def renewalIncomingPoint {n:ℕ}(κ:Kernel (RenewalIncomingParam n) ℝ)
    (C:Set (Spatial 1))(x₀:ℝ)(v:RenewalExperiment n):Spatial 1:=
  renewalScalarPoint (renewalKernelGroupQuantile κ (renewalScalarCarrier C) x₀
    (renewalExperimentParam v,v.2.2.1))

theorem renewalIncomingPoint_measurable {n:ℕ}(κ:Kernel (RenewalIncomingParam n) ℝ)
    [IsMarkovKernel κ]{C:Set (Spatial 1)}(hC:MeasurableSet C)(x₀:ℝ):
    Measurable (renewalIncomingPoint κ C x₀):=by
  let F:RenewalExperiment n→RenewalIncomingParam n×ℝ:=
    fun v=>(renewalExperimentParam v,v.2.2.1)
  have hF:Measurable F:=(renewalExperimentParam_measurable n).prodMk measurable_snd.snd.fst
  change Measurable (renewalScalarPoint ∘ renewalKernelGroupQuantile κ (renewalScalarCarrier C) x₀ ∘ F)
  exact renewalScalarPoint_continuous.measurable.comp
    ((renewalKernelGroupQuantile_measurable κ (renewalScalarCarrier_measurable hC) x₀).comp hF)

theorem renewalIncomingPoint_mem {n:ℕ}(κ:Kernel (RenewalIncomingParam n) ℝ)
    {C:Set (Spatial 1)}{x₀:ℝ}(hx₀:renewalScalarPoint x₀∈C)(v:RenewalExperiment n):
    renewalIncomingPoint κ C x₀ v∈C:=
  renewalKernelGroupQuantile_mem κ (show x₀∈renewalScalarCarrier C from hx₀) _

def renewalRestoreExperiment {n:ℕ}(i:Fin (n+1))(z:RenewalPhase×RenewalOutside n):
    RenewalExperiment n:=
  (renewalInsertClock i z.2.1 z.1,z.2.2)

theorem renewalRestoreExperiment_measurable {n:ℕ}(i:Fin (n+1)):
    Measurable (renewalRestoreExperiment i):=by
  let F:RenewalPhase×RenewalOutside n→RenewalPhase×RenewalFamily n:=fun v=>(v.1,v.2.1)
  have hF:Measurable F:=measurable_fst.prodMk measurable_snd.fst
  let G:RenewalPhase×RenewalOutside n→RenewalFamily (n+1):=
    (fun v:RenewalPhase×RenewalFamily n=>renewalInsertClock i v.2 v.1)∘F
  have hG:Measurable G:=(renewalInsertClock_joint_measurable i).comp hF
  exact hG.prodMk measurable_snd.snd

theorem renewalExperiment_section_integral {n:ℕ}(i:Fin (n+1))(F:RenewalExperiment n→ℝ≥0∞):
    (∫⁻v,F v∂renewalExperimentLaw n)=
      ∫⁻z,F (renewalRestoreExperiment i z)∂renewalClockMeasure.prod (renewalOutsideLaw n):=
  renewal_environment_section_lintegral i renewalInputExternalLaw F

/-- The actual conditional-location law is assumed jointly
measurable in the true physical older-clock past at each input
time (later constructed by the true stopping-CDF differentiation).
This is a condition on the incoming data of Lemma9, not an
assumed target probability estimate. -/
def renewalInputLawAdapted {n:ℕ}(r:Fin (n+1)→ℝ)(hr:∀i,0<r i)
    (κ:Kernel (RenewalIncomingParam n) ℝ):Prop:=
  ∀t,Measurable[renewalFamilyFiltration r hr t] (fun w=>κ (w,t))

def renewalInputDensityAdapted {n:ℕ}(r:Fin (n+1)→ℝ)(hr:∀i,0<r i)
    (f:RenewalIncomingParam n→ℝ≥0∞):Prop:=
  ∀t,Measurable[renewalFamilyFiltration r hr t] (fun w=>f (w,t))

theorem renewalIncomingPoint_section_past {n:ℕ}
    (r:Fin (n+1)→ℝ)(hr:∀i,0<r i)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    (hκ:renewalInputLawAdapted r hr κ){C:Set (Spatial 1)}(hC:MeasurableSet C)(x₀:ℝ)
    (i:Fin (n+1))(e:RenewalOutside n):
    Measurable[renewalPastFiltration (e.2.1/r i)]
      (fun w=>renewalIncomingPoint κ C x₀ (renewalRestoreExperiment i (w,e))):=by
  let t:=e.2.1
  let K:RenewalPhase→Measure ℝ:=fun w=>κ (renewalInsertClock i e.1 w,t)
  have hK:Measurable[renewalPastFiltration (t/r i)] K:=
    renewal_commonPast_section i e.1 r hr t (fun w=>κ (w,t)) (hκ t)
  have hP:∀w,IsProbabilityMeasure (K w):=fun _=>inferInstance
  exact renewalScalarPoint_continuous.measurable.comp
    (renewalMeasureGroupQuantile_past _ K hK hP (renewalScalarCarrier_measurable hC) x₀ e.2.2.1)

theorem renewalInputDensity_section_past {n:ℕ}
    (r:Fin (n+1)→ℝ)(hr:∀i,0<r i)
    (f:RenewalIncomingParam n→ℝ≥0∞)(hf:renewalInputDensityAdapted r hr f)
    (i:Fin (n+1))(e:RenewalOutside n):
    Measurable[renewalPastFiltration (e.2.1/r i)]
      (fun w=>f (renewalExperimentParam (renewalRestoreExperiment i (w,e)))):=
  renewal_commonPast_section i e.1 r hr _ _ (hf _)

def renewalExperimentElapsed {n:ℕ}(B:ℕ)(a:ℝ≥0)
    (κ:Kernel (RenewalIncomingParam n) ℝ)(C:Set (Spatial 1))(x₀:ℝ)(m:ℕ)
    (v:RenewalExperiment n):ℝ≥0∞:=
  renewalTailRunTime B a C m (v.1,(renewalIncomingPoint κ C x₀ v,timeMake v.2.1),v.2.2.2)

theorem renewalExperimentElapsed_measurable {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)(m:ℕ):
    Measurable (renewalExperimentElapsed B a κ C x₀ m):=by
  let F:RenewalExperiment n→RenewalTailSample n:=
    fun v=>(v.1,(renewalIncomingPoint κ C x₀ v,timeMake v.2.1),v.2.2.2)
  have hx:Measurable (renewalIncomingPoint κ C x₀):=
    renewalIncomingPoint_measurable κ hC.measurableSet x₀
  have hF:Measurable F:=measurable_fst.prodMk
    ((hx.prodMk (continuous_timeMake.measurable.comp measurable_snd.fst)).prodMk measurable_snd.snd.snd)
  change Measurable (renewalTailRunTime B a C m∘F)
  exact (renewalTailRunTime_measurable hB ha hC m).comp hF

theorem renewalExperimentElapsed_nested {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ){C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)
    {l m:ℕ}(hlm:l≤m)(v:RenewalExperiment n):
    renewalExperimentElapsed B a κ C x₀ m v≤renewalExperimentElapsed B a κ C x₀ l v:=
  renewalTailRunTime_nested hB ha hC hlm _

/-- Every truly omitted older-clock tail contact in the actual
experiment is measurable within the selected phase's INITIAL
past after fixing the independent external real time/uniform/path
and all remaining phase coordinates. No assumption that x is
independent of that phase. -/
theorem renewalExperimentElapsed_section_past {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    (hκ:renewalInputLawAdapted (fun i=>renewalListScale B a i.val)
      (fun i=>renewalListScale_pos hB ha i.val) κ)
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)(i:Fin (n+1))(e:RenewalOutside n)
    (w₀:RenewalPhase){m:ℕ}(hi:i.val<m):
    Measurable[renewalPastFiltration (e.2.1/renewalListScale B a i.val)]
      (fun w=>renewalExperimentElapsed B a κ C x₀ m (renewalRestoreExperiment i (w,e))):=
  renewalTailRunTime_selected_past hB ha hC i e.1 w₀ e.2.1 e.2.2.2 _
    (renewalIncomingPoint_section_past _ _ κ hκ hC.measurableSet x₀ i e) hi

end Caloric.Actual
