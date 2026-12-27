import Caloric.ActualClosureMarkedLaw
import Caloric.ActualPartialCouplingTV

/-! Exact finite-gap alignment under actual Gaussian placement.
Each component keeps the WHOLE actual time distribution and its
original label; the compact placement domain on the right is
translated by its true endpoint mismatch. -/
noncomputable section
open scoped ENNReal NNReal MeasureTheory Topology
namespace Caloric.Actual
set_option maxHeartbeats 950000
open Set Filter MeasureTheory ProbabilityTheory Function

variable {E:Type*}[MeasurableSpace E]

def leftMarkedGapLaw (a b:ℝ)(e:E)(μ:Measure ℝ):Measure (ℝ×E):=
  Measure.map (fun t:ℝ=>(t,e)) (μ.bind (actualStaticLeftKernel a b))
def rightMarkedGapLaw (a b:ℝ)(e:E)(μ:Measure ℝ):Measure (ℝ×E):=
  Measure.map (fun t:ℝ=>(t,e)) (μ.bind (actualStaticRightKernel a b))

instance leftMarkedGapLaw_finite (a b:ℝ)(e:E)(μ:Measure ℝ)[IsFiniteMeasure μ]:
    IsFiniteMeasure (leftMarkedGapLaw a b e μ):=by unfold leftMarkedGapLaw;infer_instance
instance rightMarkedGapLaw_finite (a b:ℝ)(e:E)(μ:Measure ℝ)[IsFiniteMeasure μ]:
    IsFiniteMeasure (rightMarkedGapLaw a b e μ):=by unfold rightMarkedGapLaw;infer_instance

lemma actual_leftMarkedGapLaw_add (a b:ℝ)(e:E)(μ ν:Measure ℝ):
    leftMarkedGapLaw a b e (μ+ν)=leftMarkedGapLaw a b e μ+leftMarkedGapLaw a b e ν:=by
  unfold leftMarkedGapLaw
  rw [actual_input_bind_add,Measure.map_add _ _ (show Measurable (fun t:ℝ=>(t,e)) from measurable_id.prodMk measurable_const)]

lemma actual_rightMarkedGapLaw_add (a b:ℝ)(e:E)(μ ν:Measure ℝ):
    rightMarkedGapLaw a b e (μ+ν)=rightMarkedGapLaw a b e μ+rightMarkedGapLaw a b e ν:=by
  unfold rightMarkedGapLaw
  rw [actual_input_bind_add,Measure.map_add _ _ (show Measurable (fun t:ℝ=>(t,e)) from measurable_id.prodMk measurable_const)]

lemma actual_leftMarkedGapLaw_mass_le (a b:ℝ)(e:E)(μ:Measure ℝ):
    leftMarkedGapLaw a b e μ univ≤μ univ:=by
  unfold leftMarkedGapLaw
  rw [Measure.map_apply (show Measurable (fun t:ℝ=>(t,e)) from measurable_id.prodMk measurable_const) MeasurableSet.univ,preimage_univ]
  exact actual_input_bind_mass_le _ _ (actualStaticLeftKernel_subprob a b)

lemma actual_rightMarkedGapLaw_mass_le (a b:ℝ)(e:E)(μ:Measure ℝ):
    rightMarkedGapLaw a b e μ univ≤μ univ:=by
  unfold rightMarkedGapLaw
  rw [Measure.map_apply (show Measurable (fun t:ℝ=>(t,e)) from measurable_id.prodMk measurable_const) MeasurableSet.univ,preimage_univ]
  exact actual_input_bind_mass_le _ _ (actualStaticRightKernel_subprob a b)

theorem actual_leftMarkedGapLaw_change {a b B:ℝ}(hab:a < b)(hb:b≤B)
    (e:E)(μ ν:Measure ℝ)[IsFiniteMeasure μ][IsFiniteMeasure ν]
    (hSupp:∀ᵐz∂μ,z∈Ioo a b):
    signedMeasureTV (leftMarkedGapLaw a b e μ) (leftMarkedGapLaw a B e ν)≤
      ENNReal.ofReal ((B-b)/(b-a))*μ univ+signedMeasureTV μ ν := by
  apply (actual_signed_tv_map_contract _ _ (measurable_id.prodMk measurable_const)).trans
  exact actual_left_aligned_gap_input_change hab hb μ ν hSupp

theorem actual_rightMarkedGapLaw_change {A a b:ℝ}(hab:a < b)(ha:A≤a)
    (e:E)(μ ν:Measure ℝ)[IsFiniteMeasure μ][IsFiniteMeasure ν]
    (hSupp:∀ᵐz∂μ,z∈Ioo a b):
    signedMeasureTV (rightMarkedGapLaw a b e μ) (rightMarkedGapLaw A b e ν)≤
      ENNReal.ofReal ((a-A)/(b-a))*μ univ+signedMeasureTV μ ν := by
  apply (actual_signed_tv_map_contract _ _ (measurable_id.prodMk measurable_const)).trans
  exact actual_right_aligned_gap_input_change hab ha μ ν hSupp

/-- The actual aligned right-gap law is unchanged by translating the
entire entrance measure and the two physical gap endpoints. -/
theorem actual_rightMarkedGapLaw_translate {a b:ℝ}(d:ℝ)(e:E)(μ:Measure ℝ)
    (hSupp:∀ᵐz∂μ,z∈Ioo a b):
    rightMarkedGapLaw (a+d) (b+d) e (Measure.map (fun u:ℝ=>u+d) μ)=rightMarkedGapLaw a b e μ := by
  let G (u:ℝ):=u+d
  have hG:Measurable G:=measurable_id.add_const d
  have hL:∀ᵐu∂μ,actualStaticRightKernel (a+d) (b+d) (G u)=actualStaticRightKernel a b u:=by
    filter_upwards [hSupp] with u hu
    have hv:G u∈Ioo (a+d) (b+d):=by unfold G;exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
    have hZ:lineSpaceTime (G u)=translateIntervalStart d (lineSpaceTime u):=by
      apply Prod.ext
      · apply spatial_one_coord_injective
        simp [lineSpaceTime_coord,G,translated_start_coordinate]
      · rfl
    rw [actualStaticRightKernel_inside hv,actualStaticRightKernel_inside hu,hZ,actual_right_timeLaw_translate]
  unfold rightMarkedGapLaw
  congr 1
  ext B hB
  rw [Measure.bind_apply hB (Kernel.measurable _).aemeasurable,
    Measure.bind_apply hB (Kernel.measurable _).aemeasurable]
  let H:ℝ→ℝ≥0∞:=fun u=>actualStaticRightKernel (a+d) (b+d) u B
  have hH:Measurable H:=Kernel.measurable_coe _ hB
  change (∫⁻u,H u∂Measure.map G μ)=_
  rw [lintegral_map hH hG]
  apply lintegral_congr_ae
  exact hL.mono fun u hu=>congrArg (fun m:Measure ℝ=>m B) hu

/-- On the actual exterior left ray a finite auxiliary endpoint at
a+1 has no effect on the left time law. -/
lemma actual_leftRayKernel (a u:ℝ)(hu:u < a):
    actualStaticLeftKernel a (a+1) u=rayHitTimeLaw (wienerMeasure 1) (0:Fin 1) (a-u):=by
  unfold actualStaticLeftKernel
  exact staticPairLaw_left_exterior (by linarith) (by simpa only [lineSpaceTime_coord] using hu)

lemma actual_rightRayKernel (a u:ℝ)(hu:a < u):
    actualStaticRightKernel (a-1) a u=rayHitTimeLaw (wienerMeasure 1) (0:Fin 1) (u-a):=by
  unfold actualStaticRightKernel
  exact staticPairLaw_right_exterior (by linarith) (by simpa only [lineSpaceTime_coord] using hu)

theorem actual_leftMarkedRayLaw_translate (a d:ℝ)(e:E)(μ:Measure ℝ)
    (hSupp:∀ᵐz∂μ,z < a):
    leftMarkedGapLaw (a+d) ((a+d)+1) e (Measure.map (fun u:ℝ=>u+d) μ)=leftMarkedGapLaw a (a+1) e μ := by
  let G (u:ℝ):=u+d
  have hG:Measurable G:=measurable_id.add_const d
  have hL:∀ᵐu∂μ,actualStaticLeftKernel (a+d) ((a+d)+1) (G u)=actualStaticLeftKernel a (a+1) u:=by
    filter_upwards [hSupp] with u hu
    have hv:G u < a+d:=by unfold G;linarith
    rw [actual_leftRayKernel _ _ hv,actual_leftRayKernel _ _ hu]
    congr 1;unfold G;ring
  unfold leftMarkedGapLaw
  congr 1
  ext B hB
  rw [Measure.bind_apply hB (Kernel.measurable _).aemeasurable,
    Measure.bind_apply hB (Kernel.measurable _).aemeasurable]
  let H:ℝ→ℝ≥0∞:=fun u=>actualStaticLeftKernel (a+d) ((a+d)+1) u B
  have hH:Measurable H:=Kernel.measurable_coe _ hB
  change (∫⁻u,H u∂Measure.map G μ)=_
  rw [lintegral_map hH hG]
  exact lintegral_congr_ae (hL.mono fun u hu=>congrArg (fun m:Measure ℝ=>m B) hu)

theorem actual_leftMarkedRayLaw_input_tv (a:ℝ)(e:E)(μ ν:Measure ℝ)
    [IsFiniteMeasure μ][IsFiniteMeasure ν]:
    signedMeasureTV (leftMarkedGapLaw a (a+1) e μ) (leftMarkedGapLaw a (a+1) e ν)≤signedMeasureTV μ ν := by
  apply (actual_signed_tv_map_contract _ _ (measurable_id.prodMk measurable_const)).trans
  exact actual_subprobability_bind_tv_contract _ _ _ (actualStaticLeftKernel_subprob _ _)

theorem actual_rightMarkedRayLaw_input_tv (a:ℝ)(e:E)(μ ν:Measure ℝ)
    [IsFiniteMeasure μ][IsFiniteMeasure ν]:
    signedMeasureTV (rightMarkedGapLaw (a-1) a e μ) (rightMarkedGapLaw (a-1) a e ν)≤signedMeasureTV μ ν := by
  apply (actual_signed_tv_map_contract _ _ (measurable_id.prodMk measurable_const)).trans
  exact actual_subprobability_bind_tv_contract _ _ _ (actualStaticRightKernel_subprob _ _)

end Caloric.Actual
