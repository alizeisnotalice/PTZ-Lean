import Caloric.ActualAlignedGapMarkedChange
import Caloric.ActualOrderedCantorHulls
import Caloric.ActualTVFiniteFamily

/-! Write the actual physical Gaussian first-return law as the sum
of its two positive endpoint-time sublaws on each complementary
gap/ray, plus its true residual law inside the compact group hulls.
All splitting identities are at the level of whole measures. -/
noncomputable section
open scoped ENNReal NNReal MeasureTheory Topology BigOperators
namespace Caloric.Actual
set_option maxHeartbeats 950000
open Set Filter MeasureTheory ProbabilityTheory Finset Function

variable {E:Type*}[MeasurableSpace E]

theorem actual_markedStatic_gap_bind {C:Set (Spatial 1)}(hC:IsClosed C)
    {label:Spatial 1 → E}(hL:Measurable label){a b:Spatial 1}(ha:a∈C)(hb:b∈C)
    (hGap:∀y:Spatial 1,a 0 < y 0 → y 0 < b 0 → y∉C)(μ:Measure ℝ)
    (hSupp:∀ᵐu∂μ,u∈Ioo (a 0) (b 0)):
    μ.bind (actualMarkedStaticKernel C hC label hL)=
      leftMarkedGapLaw (a 0) (b 0) (label a) μ+
      rightMarkedGapLaw (a 0) (b 0) (label b) μ:=by
  unfold leftMarkedGapLaw rightMarkedGapLaw
  rw [Measure.map_bind (Kernel.measurable _).aemeasurable (show Measurable (fun t:ℝ=>(t,label a)) from measurable_id.prodMk measurable_const).aemeasurable,
    Measure.map_bind (Kernel.measurable _).aemeasurable (show Measurable (fun t:ℝ=>(t,label b)) from measurable_id.prodMk measurable_const).aemeasurable]
  ext B hB
  have hMa:Measurable (fun u=>Measure.map (fun t:ℝ=>(t,label a)) (actualStaticLeftKernel (a 0) (b 0) u)):=
    (Measure.measurable_map _ (show Measurable (fun t:ℝ=>(t,label a)) from measurable_id.prodMk measurable_const)).comp (Kernel.measurable _)
  have hMb:Measurable (fun u=>Measure.map (fun t:ℝ=>(t,label b)) (actualStaticRightKernel (a 0) (b 0) u)):=
    (Measure.measurable_map _ (show Measurable (fun t:ℝ=>(t,label b)) from measurable_id.prodMk measurable_const)).comp (Kernel.measurable _)
  rw [Measure.add_apply,Measure.bind_apply hB hMa.aemeasurable,Measure.bind_apply hB hMb.aemeasurable,
    Measure.bind_apply hB (Kernel.measurable _).aemeasurable]
  let F(u:ℝ):ℝ≥0∞:=Measure.map (fun t:ℝ=>(t,label a)) (actualStaticLeftKernel (a 0) (b 0) u) B
  let G(u:ℝ):ℝ≥0∞:=Measure.map (fun t:ℝ=>(t,label b)) (actualStaticRightKernel (a 0) (b 0) u) B
  have hF:Measurable F:=(Measure.measurable_coe hB).comp hMa
  change _=(∫⁻u,F u∂μ)+∫⁻u,G u∂μ
  rw [←lintegral_add_left hF]
  apply lintegral_congr_ae
  filter_upwards [hSupp] with u hu
  have hz:lineSpaceTime u∈intervalDomain (a 0) (b 0):=by
    change a 0 < (lineSpaceTime u).1 0 ∧ (lineSpaceTime u).1 0 < b 0
    rw [lineSpaceTime_coord]
    exact hu
  change actualMarkedStaticMeasure C label (lineSpaceTime u) B=_
  rw [actual_marked_static_gap hC hL ha hb hGap hz,Measure.add_apply]
  unfold F G
  rw [actualStaticLeftKernel_inside hu,actualStaticRightKernel_inside hu]

theorem actual_markedStatic_left_ray_bind {C:Set (Spatial 1)}(hC:IsClosed C)
    {label:Spatial 1 → E}(hL:Measurable label){a:Spatial 1}(ha:a∈C)
    (hMin:∀y∈C,a 0≤y 0)(μ:Measure ℝ)(hSupp:∀ᵐu∂μ,u < a 0):
    μ.bind (actualMarkedStaticKernel C hC label hL)=leftMarkedGapLaw (a 0) (a 0+1) (label a) μ:=by
  unfold leftMarkedGapLaw
  rw [Measure.map_bind (Kernel.measurable _).aemeasurable (show Measurable (fun t:ℝ=>(t,label a)) from measurable_id.prodMk measurable_const).aemeasurable]
  have hM:Measurable (fun u=>Measure.map (fun t:ℝ=>(t,label a)) (actualStaticLeftKernel (a 0) (a 0+1) u)):=
    (Measure.measurable_map _ (show Measurable (fun t:ℝ=>(t,label a)) from measurable_id.prodMk measurable_const)).comp (Kernel.measurable _)
  ext B hB
  rw [Measure.bind_apply hB (Kernel.measurable _).aemeasurable,Measure.bind_apply hB hM.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hSupp] with u hu
  change actualMarkedStaticMeasure C label (lineSpaceTime u) B=_
  rw [actual_marked_static_left_ray hC hL ha hMin (z:=lineSpaceTime u) (by simpa only [lineSpaceTime_coord] using hu),
    actual_leftRayKernel _ _ hu,lineSpaceTime_coord]

theorem actual_markedStatic_right_ray_bind {C:Set (Spatial 1)}(hC:IsClosed C)
    {label:Spatial 1 → E}(hL:Measurable label){b:Spatial 1}(hb:b∈C)
    (hMax:∀y∈C,y 0≤b 0)(μ:Measure ℝ)(hSupp:∀ᵐu∂μ,b 0 < u):
    μ.bind (actualMarkedStaticKernel C hC label hL)=rightMarkedGapLaw (b 0-1) (b 0) (label b) μ:=by
  unfold rightMarkedGapLaw
  rw [Measure.map_bind (Kernel.measurable _).aemeasurable (show Measurable (fun t:ℝ=>(t,label b)) from measurable_id.prodMk measurable_const).aemeasurable]
  have hM:Measurable (fun u=>Measure.map (fun t:ℝ=>(t,label b)) (actualStaticRightKernel (b 0-1) (b 0) u)):=
    (Measure.measurable_map _ (show Measurable (fun t:ℝ=>(t,label b)) from measurable_id.prodMk measurable_const)).comp (Kernel.measurable _)
  ext B hB
  rw [Measure.bind_apply hB (Kernel.measurable _).aemeasurable,Measure.bind_apply hB hM.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hSupp] with u hu
  change actualMarkedStaticMeasure C label (lineSpaceTime u) B=_
  rw [actual_marked_static_right_ray hC hL hb hMax (z:=lineSpaceTime u) (by simpa only [lineSpaceTime_coord] using hu),
    actual_rightRayKernel _ _ hu,lineSpaceTime_coord]

/-- Actual Gaussian placement partition: positive kernel bind over
a measurable hull union and each actual complementary ray/gap. -/
theorem actual_bind_gap_partition {n:ℕ}{l r:Fin (n+1) → ℝ}
    (hLR:∀j,l j≤r j)(hAdj:∀i:Fin n,r i.castSucc < l i.succ)
    (μ:Measure ℝ)(K:Kernel ℝ (ℝ×E)):
    μ.bind K=(μ.restrict (⋃i:Fin (n+1),Icc (l i) (r i))).bind K+
      ∑g:GapIndex n,(μ.restrict (finiteHullGap l r g)).bind K:=by
  let B:=⋃i:Fin (n+1),Icc (l i) (r i)
  let D:=finiteHullGap l r
  have hB:MeasurableSet B:=MeasurableSet.iUnion fun i=>measurableSet_Icc
  have hD:∀g,MeasurableSet (D g):=finiteHullGap_measurable l r
  have hCover:Bᶜ=⋃g,D g:=actual_finiteHull_gap_cover hLR hAdj
  have hDis:Pairwise (Disjoint on D):=actual_finiteHull_gap_disjoint hLR hAdj
  have hSplit:μ=μ.restrict B+Measure.sum (fun g:GapIndex n=>μ.restrict (D g)):=by
    rw [←Measure.restrict_iUnion hDis hD,←hCover,Measure.restrict_add_restrict_compl hB]
  conv_lhs=>rw [hSplit,actual_input_bind_add,Measure.bind_sum _ _ (Kernel.measurable _).aemeasurable]
  congr 1
  rw [Measure.sum_fintype]

end Caloric.Actual
