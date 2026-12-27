import Caloric.ActualRenewalWindowPast
import Mathlib.MeasureTheory.Integral.Prod

/-! Actual residual-length law at EVERY deterministic observation
time, and at arbitrary externally sampled input times independent
of the newest clock. Integrates arbitrary nonnegative measurable
functions of the true residual, exactly with dh/27 on (0,1).
Used in source pair/list/transport estimates. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 650000

def renewalResidualOpen (t:ℝ)(w:RenewalPhase):ℝ:=
  1-(renewalHistory t w).2

theorem renewalResidualOpen_measurable (t:ℝ):
    Measurable (renewalResidualOpen t):=measurable_const.sub (renewalHistory_measurable t).snd

theorem renewalResidualOpen_joint_measurable:
    Measurable (fun v:ℝ×RenewalPhase=>renewalResidualOpen v.1 v.2):=
  measurable_const.sub renewalHistory_joint_measurable.snd

theorem renewalOpenAt_measurable (t:ℝ):
    MeasurableSet {w|renewalActualOpenAt t w}:=
  ((measurable_const:Measurable (fun _:RenewalPhase=>t)).prodMk measurable_id)
    renewalActualOpenAt_joint_measurable

theorem renewalResidualOpen_mem (t:ℝ)(w:RenewalPhase)(h:renewalActualOpenAt t w):
    renewalResidualOpen t w∈Ioo 0 1:=by
  have H:0<(renewalHistory t w).2∧(renewalHistory t w).2<1:=(renewalActualOpenAt_age t w).mp h
  unfold renewalResidualOpen
  exact ⟨by linarith [H.2],by linarith [H.1]⟩

/-- Literal pushforward of the open phase to the actual residual
remaining duration, valid at every deterministic time t. -/
theorem renewalResidualOpen_law (t:ℝ):
    Measure.map (renewalResidualOpen t)
      (renewalClockMeasure.restrict {w|renewalActualOpenAt t w})=
        (1/27:ℝ≥0∞)•(volume.restrict (Ioo 0 1)):=by
  ext A hA
  rw [Measure.map_apply (renewalResidualOpen_measurable t) hA,
    Measure.restrict_apply ((renewalResidualOpen_measurable t) hA),
    Measure.smul_apply,Measure.restrict_apply hA]
  let B:=A∩Ioo (0:ℝ) 1
  have hB:MeasurableSet B:=hA.inter measurableSet_Ioo
  have hSub:B⊆Ioo 0 1:=inter_subset_right
  let C:Set RenewalPhase:={w|0<w.2∧w.2<1∧1-w.2∈B}
  have hC:MeasurableSet C:=by
    change MeasurableSet ({w:RenewalPhase|0<w.2}∩
      ({w:RenewalPhase|w.2<1}∩(fun w:RenewalPhase=>(1:ℝ)-w.2) ⁻¹' B))
    exact (measurableSet_lt (measurable_const:Measurable (fun _:RenewalPhase=>(0:ℝ))) measurable_snd).inter
      ((measurableSet_lt measurable_snd (measurable_const:Measurable (fun _:RenewalPhase=>(1:ℝ)))).inter
        (((measurable_const:Measurable (fun _:RenewalPhase=>(1:ℝ))).sub measurable_snd) hB))
  have he:renewalResidualOpen t ⁻¹' A∩{w|renewalActualOpenAt t w}=
      renewalPhaseShift t ⁻¹' C:=by
    ext w
    change (renewalResidualOpen t w∈A∧renewalActualOpenAt t w)↔
      (0<(renewalHistory t w).2∧(renewalHistory t w).2<1∧renewalResidualOpen t w∈B)
    constructor
    · rintro ⟨h1,h2⟩
      have H:0<(renewalHistory t w).2∧(renewalHistory t w).2<1:=
        (renewalActualOpenAt_age t w).mp h2
      exact ⟨H.1,H.2,h1,renewalResidualOpen_mem t w h2⟩
    · rintro ⟨h1,h2,h3⟩
      exact ⟨h3.1,(renewalActualOpenAt_age t w).mpr ⟨h1,h2⟩⟩
  rw [he,←Measure.map_apply (renewalPhaseShift_measurable t) hC,renewalClock_stationary]
  exact renewalClock_residual_law hB hSub

theorem renewalResidualOpen_lintegral (t:ℝ)(f:ℝ→ℝ≥0∞)(hf:Measurable f):
    (∫⁻w,{w|renewalActualOpenAt t w}.indicator (fun w=>f (renewalResidualOpen t w)) w
      ∂renewalClockMeasure)=
      (1/27:ℝ≥0∞)*∫⁻h in Ioo (0:ℝ) 1,f h:=by
  rw [lintegral_indicator (renewalOpenAt_measurable t),
    ←lintegral_map hf (renewalResidualOpen_measurable t),renewalResidualOpen_law,
    lintegral_smul_measure] <;> rfl

end Caloric.Actual
