import Caloric.ActualForeignBeforeReturn
import Caloric.ActualRenewalAcceptedOutput

/-! Actual same-path foreign contact during one release leg, with a
physical residual length and deterministic Brownian full frame law.
The isolated set need not have the sibling itself far away. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 750000

/-- The actual reference leg's first static contact can change only
on the strict premature foreign-hit event. Its probability is at
most the exact expected absolute placement displacement divided by G. -/
theorem renewalForeignLeg_probability {A F:Set (Spatial 1)}(hA:IsClosed A)(hF:IsClosed F)
    {x:Spatial 1}(hx:x∈A){G:ℝ}(hG:0<G)
    (hSep:∀u∈F,G≤|u 0-x 0|){h:ℝ≥0}(hh:0<h):
    (wienerMeasure 1) {p|renewalCompactReleaseReturn (A∪F) x h p<
      renewalCompactReleaseReturn A x h p}≤ENNReal.ofReal (2*√(h:ℝ)/(√π*G)):=by
  let P:=wienerMeasure 1
  let U:SpatialPath 1→StopFrame 1:=fun p=>actualFrame x p h
  let V:SpatialPath 1→StopState 1:=fun p=>actualState x p h
  let R:StopFrame 1→SpaceTime 1×SpatialPath 1:=fun z=>((z.1.2,timeMake 0),z.2)
  have hR:Measurable R:=(measurable_fst.snd.prodMk measurable_const).prodMk measurable_snd
  let T₁(v:SpaceTime 1×SpatialPath 1):ℝ≥0∞:=renewalCompactReturnTime (A∪F) v.1 v.2
  let T₂(v:SpaceTime 1×SpatialPath 1):ℝ≥0∞:=renewalCompactReturnTime A v.1 v.2
  have hT₁:Measurable T₁:=renewalCompactReturnTime_joint_measurable (hA.union hF)
  have hT₂:Measurable T₂:=renewalCompactReturnTime_joint_measurable hA
  let E:Set (StopFrame 1):={z|(T₁∘R) z<(T₂∘R) z}
  have hE:MeasurableSet E:=measurableSet_lt (hT₁.comp hR) (hT₂.comp hR)
  have hU:Measurable U:=(actualFrame_joint_continuous x).measurable.comp
    (measurable_id.prodMk measurable_const)
  have hV:Measurable V:=(actualState_joint_continuous x).measurable.comp
    (measurable_id.prodMk measurable_const)
  have hLaw:Measure.map U P=(Measure.map V P).prod P:=by
    have h:=deterministic_full_frame_law (wienerLaw_actual 1) x h (A:=univ) MeasurableSet.univ
    simpa only [preimage_univ,Measure.restrict_univ] using h
  have hMix:P {p|renewalCompactReleaseReturn (A∪F) x h p<renewalCompactReleaseReturn A x h p}=
      ∫⁻p,P {q|renewalCompactReturnTime (A∪F) (renewalReleasePole x h p) q<
        renewalCompactReturnTime A (renewalReleasePole x h p) q}∂P:=by
    change P (U ⁻¹' E)=_
    rw [←Measure.map_apply hU hE,hLaw,Measure.prod_apply hE,
      lintegral_map (measurable_measure_prodMk_left hE) hV] <;> rfl
  rw [hMix]
  calc
    _≤∫⁻p,ENNReal.ofReal (|(renewalReleasePole x h p).1 0-x 0| / G)∂P:=
      lintegral_mono (fun p=>actual_isolated_full_early_contact hA hF hx hG hSep _)
    _=_:=by
      have hI:Integrable (fun p:SpatialPath 1=>|(renewalReleasePole x h p).1 0-x 0| / G) P:=
        (renewalReleasePlacement_abs_integrable x h).div_const _
      rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _=>by positivity),
        MeasureTheory.integral_div]
      have hMean:(∫p:SpatialPath 1,|(renewalReleasePole x h p).1 0-x 0|∂P)=2*√(h:ℝ)/√π:=actual_gaussian_release_mean hh x
      rw [hMean]
      congr 1;ring

end Caloric.Actual
