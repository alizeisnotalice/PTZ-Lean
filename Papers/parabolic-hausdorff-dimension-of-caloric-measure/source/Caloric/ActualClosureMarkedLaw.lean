import Caloric.ActualStaticMarkedGapKernel
import Caloric.ActualReleaseJointDensity

/-! The actual static first-return experiment launched at a physical
closure. Its Gaussian starting location comes from the proved
deterministic Wiener frame law, and its entire future path from the
same Brownian increment law. This exact equality is what permits
the gapwise comparison on real placement intervals. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
set_option maxHeartbeats 950000
open Set Filter MeasureTheory ProbabilityTheory Function

variable {E:Type*}[MeasurableSpace E]

def closureStaticTime (C:Set (Spatial 1))(x:ℝ)(h:ℝ≥0)(p:SpatialPath 1):ℝ≥0∞:=
    renewalCompactReturnTime C (lineSpaceTime (releaseFrame x h p).1) (releaseFrame x h p).2

def closureStaticPosition (C:Set (Spatial 1))(x:ℝ)(h:ℝ≥0)(p:SpatialPath 1):Spatial 1:=
    (trajectory .forward (lineSpaceTime (releaseFrame x h p).1) (releaseFrame x h p).2
      (closureStaticTime C x h p).toNNReal).1

def actualClosureMarkedLaw (C:Set (Spatial 1))(label:Spatial 1 → E)(x:ℝ)(h:ℝ≥0):Measure (ℝ×E):=
  Measure.map (fun p:SpatialPath 1=>((closureStaticTime C x h p).toReal,label (closureStaticPosition C x h p)))
    ((wienerMeasure 1).restrict {p|closureStaticTime C x h p≠⊤})

instance actualClosureMarkedLaw_finite (C:Set (Spatial 1))(label:Spatial 1 → E)(x:ℝ)(h:ℝ≥0):
    IsFiniteMeasure (actualClosureMarkedLaw C label x h):=by unfold actualClosureMarkedLaw;infer_instance

lemma actualClosurePairLaw_measurable {C:Set (Spatial 1)}(hC:IsClosed C)
    {label:Spatial 1 → E}(hL:Measurable label):
    Measurable (fun v:ℝ×SpatialPath 1=>((renewalCompactReturnTime C (lineSpaceTime v.1) v.2).toReal,
      label (trajectory .forward (lineSpaceTime v.1) v.2
        (renewalCompactReturnTime C (lineSpaceTime v.1) v.2).toNNReal).1)):=by
  let Q (v:ℝ×SpatialPath 1):SpaceTime 1×SpatialPath 1:=(lineSpaceTime v.1,v.2)
  have hQ:Measurable Q:=(lineSpaceTime_measurable.comp measurable_fst).prodMk measurable_snd
  change Measurable (actualStaticMarkJoint C label∘Q)
  exact (actualStaticMarkJoint_measurable hC hL).comp hQ

theorem actual_closureMarkedLaw_bind {C:Set (Spatial 1)}(hC:IsClosed C)
    {label:Spatial 1 → E}(hL:Measurable label)(x:ℝ)(h:ℝ≥0):
    actualClosureMarkedLaw C label x h=(gaussianReal x (2*h)).bind (actualMarkedStaticKernel C hC label hL):=by
  let Q:ℝ×SpatialPath 1→SpaceTime 1×SpatialPath 1:=fun v=>(lineSpaceTime v.1,v.2)
  have hQ:Measurable Q:=(lineSpaceTime_measurable.comp measurable_fst).prodMk measurable_snd
  let R0:=actualStaticReturnJoint C
  have hR0:Measurable R0:=renewalCompactReturnTime_joint_measurable hC
  let R:=R0∘Q
  let M:=actualStaticMarkJoint C label∘Q
  let A:Set (ℝ×SpatialPath 1):={v|R v≠⊤}
  have hR:Measurable R:=hR0.comp hQ
  have hA:MeasurableSet A:=(measurableSet_eq_fun hR measurable_const).compl
  have hM:Measurable M:=actualClosurePairLaw_measurable hC hL
  have hF:=releaseFrame_measurable x h
  have hLaw:=actual_releaseFrame_law x h
  ext B hB
  unfold actualClosureMarkedLaw
  change Measure.map (M∘releaseFrame x h) ((wienerMeasure 1).restrict (releaseFrame x h ⁻¹'A)) B=_
  rw [←Measure.map_map hM hF,←Measure.restrict_map hF hA,hLaw,Measure.map_apply hM hB,
    Measure.restrict_apply (hM hB),Measure.prod_apply ((hM hB).inter hA),
    Measure.bind_apply hB (Kernel.measurable _).aemeasurable]
  apply lintegral_congr
  intro u
  change (wienerMeasure 1) (Prod.mk u ⁻¹' (M⁻¹'B∩A))=
    actualMarkedStaticMeasure C label (lineSpaceTime u) B
  rw [actualMarkedStaticMeasure_eval hC hL (lineSpaceTime u) hB]
  rfl

/-- Actual finite nonnegative Gaussian restriction. -/
def releaseGaussianPiece (x:ℝ)(h:ℝ≥0)(D:Set ℝ):Measure ℝ:=(gaussianReal x (2*h)).restrict D

instance releaseGaussianPiece_finite (x:ℝ)(h:ℝ≥0)(D:Set ℝ):IsFiniteMeasure (releaseGaussianPiece x h D):=by
  unfold releaseGaussianPiece;infer_instance

theorem releaseGaussianPiece_withDensity (x:ℝ){h:ℝ≥0}(hh:0 < h){D:Set ℝ}(hD:MeasurableSet D):
    releaseGaussianPiece x h D=(volume.restrict D).withDensity (releasePDF x h):=by
  unfold releaseGaussianPiece
  rw [gaussianReal_of_var_ne_zero x (v:=2*h) (by positivity),restrict_withDensity hD]
  congr 1
  exact (funext fun z=>releasePDF_gaussian hh x z).symm

lemma releaseGaussianPiece_mass (x:ℝ){h:ℝ≥0}(hh:0 < h){D:Set ℝ}(hD:MeasurableSet D):
    releaseGaussianPiece x h D univ=∫⁻z in D,ENNReal.ofReal (releaseGaussian (h:ℝ) (z-x)):=by
  rw [releaseGaussianPiece_withDensity x hh hD,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
  rfl

lemma releasePDF_fixed_measurable (x:ℝ){h:ℝ≥0}(hh:0<h):Measurable (releasePDF x h):=by
  rw [show releasePDF x h=gaussianPDF x (2*h) from funext (releasePDF_gaussian hh x)]
  exact measurable_gaussianPDF _ _

/-- Exact translated Gaussian restriction. The actual Gaussian map
under translation follows directly from the verified Mathlib law. -/
theorem releaseGaussianPiece_translate (x:ℝ){h:ℝ≥0}(hh:0<h)(s:ℝ){D:Set ℝ}(hD:MeasurableSet D):
    Measure.map (fun u:ℝ=>u+s) (releaseGaussianPiece x h D)=
      releaseGaussianPiece (x+s) h ((fun u:ℝ=>u-s)⁻¹'D):=by
  let F:ℝ→ℝ:=fun u=>u+s
  let G:ℝ→ℝ:=fun u=>u-s
  let D':Set ℝ:=G⁻¹'D
  have hF:Measurable F:=measurable_id.add_const s
  have hG:Measurable G:=measurable_id.sub_const s
  have hD':MeasurableSet D':=hG hD
  have he:F⁻¹'D'=D:=by ext u;simp [F,G,D']
  unfold releaseGaussianPiece
  change Measure.map F ((gaussianReal x (2*h)).restrict D)=(gaussianReal (x+s) (2*h)).restrict D'
  rw [←he,←Measure.restrict_map hF hD']
  change (Measure.map (fun u:ℝ=>u+s) (gaussianReal x (2*h))).restrict D' =_
  rw [gaussianReal_map_add_const]

/-- Actual Gaussian total variation on one common gap under the
two means, not a proxy metric on the placement distribution. -/
theorem releaseGaussianPiece_tv (x y:ℝ){h:ℝ≥0}(hh:0 < h){D:Set ℝ}(hD:MeasurableSet D):
    signedMeasureTV (releaseGaussianPiece x h D) (releaseGaussianPiece y h D)=
      ∫⁻z in D,ENNReal.ofReal |releaseGaussian (h:ℝ) (z-x)-releaseGaussian h (z-y)| := by
  let F:=releasePDF x h
  let G:=releasePDF y h
  have hF:Measurable F:=releasePDF_fixed_measurable _ hh
  have hG:Measurable G:=releasePDF_fixed_measurable _ hh
  letI:IsFiniteMeasure ((volume.restrict D).withDensity F):=by
    rw [←releaseGaussianPiece_withDensity x hh hD];infer_instance
  letI:IsFiniteMeasure ((volume.restrict D).withDensity G):=by
    rw [←releaseGaussianPiece_withDensity y hh hD];infer_instance
  rw [signedMeasureTV_congr (releaseGaussianPiece_withDensity x hh hD) (releaseGaussianPiece_withDensity y hh hD),
    actual_withDensity_tv _ F G hF hG]
  apply lintegral_congr
  intro z
  unfold F G releasePDF
  rw [←ENNReal.ofReal_sub _ (releaseGaussian_nonneg _ _),←ENNReal.ofReal_sub _ (releaseGaussian_nonneg _ _)]
  rcases le_total (releaseGaussian (h:ℝ) (z-x)) (releaseGaussian h (z-y)) with he|he
  · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr he),zero_add,abs_of_nonpos (sub_nonpos.mpr he)]
    congr 1;ring
  · rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr he),add_zero,abs_of_nonneg (sub_nonneg.mpr he)]

end Caloric.Actual
