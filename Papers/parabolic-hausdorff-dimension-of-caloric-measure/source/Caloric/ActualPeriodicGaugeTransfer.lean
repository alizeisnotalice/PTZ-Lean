import Caloric.ActualPeriodicBlockGeometry
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! Exact gauge Hausdorff measure, as the actual metric outer
measure construction in Mathlib (not a proxy dimension).
All surjective isometries preserve it for any gauge; actual
time-reflected and translated block hit laws then transfer
null sets, and the countable periodic obstacle uses the
literal pathwise first-hit union receiver. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1400000

def actualGaugeHausdorff {X:Type*}[MetricSpace X][MeasurableSpace X][BorelSpace X]
    (g:ℝ≥0∞→ℝ≥0∞):Measure X:=Measure.mkMetric g

theorem actualGaugeHausdorff_isometry_image {X Y:Type*}
    [MetricSpace X][MeasurableSpace X][BorelSpace X]
    [MetricSpace Y][MeasurableSpace Y][BorelSpace Y]
    (g:ℝ≥0∞→ℝ≥0∞){f:X→Y}(hf:Isometry f)(hSur:Surjective f)(S:Set X):
    (actualGaugeHausdorff g:Measure Y) (f '' S)=(actualGaugeHausdorff g:Measure X) S:=by
  unfold actualGaugeHausdorff
  simp only [←OuterMeasure.coe_mkMetric,←OuterMeasure.comap_apply]
  rw [OuterMeasure.isometry_comap_mkMetric g hf (Or.inr hSur)]

theorem actualGaugeHausdorff_isometry_preimage {X Y:Type*}
    [MetricSpace X][MeasurableSpace X][BorelSpace X]
    [MetricSpace Y][MeasurableSpace Y][BorelSpace Y]
    (g:ℝ≥0∞→ℝ≥0∞){f:X→Y}(hf:Isometry f)(hSur:Surjective f)(T:Set Y):
    (actualGaugeHausdorff g:Measure X) (f⁻¹' T)=(actualGaugeHausdorff g:Measure Y) T:=by
  rw [←actualGaugeHausdorff_isometry_image g hf hSur]
  rw [image_preimage_eq_inter_range,hSur.range_eq,inter_univ]

theorem actualGauge_map_preserves_ac {X Y:Type*}
    [MetricSpace X][MeasurableSpace X][BorelSpace X]
    [MetricSpace Y][MeasurableSpace Y][BorelSpace Y]
    (g:ℝ≥0∞→ℝ≥0∞){f:X→Y}(hf:Isometry f)(hSur:Surjective f)
    (μ:Measure X)(hμ:μ≪(actualGaugeHausdorff g:Measure X)):
    Measure.map f μ≪(actualGaugeHausdorff g:Measure Y):=by
  apply Measure.AbsolutelyContinuous.mk
  intro E hE hNull
  rw [Measure.map_apply hf.continuous.measurable hE]
  apply hμ
  rw [actualGaugeHausdorff_isometry_preimage g hf hSur E,hNull]

theorem actualPeriodicBase_caloric_ac (g:ℝ≥0∞→ℝ≥0∞){D:Set (SpaceTime 1)}(hD:IsCompact D)
    (hBlock:∀c:Clock,∀z∉D,caloricMeasure (wienerMeasure 1) c Dᶜ z≪actualGaugeHausdorff g)
    (b:Bool)(c:Clock){z:SpaceTime 1}(hz:z∉actualPeriodicBase D b):
    caloricMeasure (wienerMeasure 1) c (actualPeriodicBase D b)ᶜ z≪actualGaugeHausdorff g:=by
  cases b
  · exact hBlock c z (by simpa [actualPeriodicBase] using hz)
  · let R:=actualBlockReflect (n:=1) 15
    have hSur:Surjective R:=(actualBlockReflect_involutive 15).surjective
    have hBase:actualPeriodicBase D true=R '' D:=by simp [actualPeriodicBase,R]
    have hzR:R z∉D:=by
      intro h
      exact hz (by rw [hBase];exact ⟨R z,h,actualBlockReflect_involutive 15 z⟩)
    have hComp:R '' Dᶜ=(R '' D)ᶜ:=by
      rw [actualBlockReflect_image,actualBlockReflect_image,preimage_compl]
    have hClock:oppositeClock (oppositeClock c)=c:=by cases c <;> rfl
    have h:=actualBlockReflect_caloricMeasure 15 (oppositeClock c) hD.isClosed.isOpen_compl (R z)
    change caloricMeasure (wienerMeasure 1) (oppositeClock (oppositeClock c)) (R '' Dᶜ) (R (R z))=_ at h
    rw [hClock,hComp,show R (R z)=z from actualBlockReflect_involutive 15 z,←hBase] at h
    rw [h]
    exact actualGauge_map_preserves_ac g (actualBlockReflect_isometry 15) hSur _
      (hBlock (oppositeClock c) (R z) hzR)

theorem actualPeriodicCopy_caloric_ac (g:ℝ≥0∞→ℝ≥0∞){D:Set (SpaceTime 1)}(hD:IsCompact D)
    (hBlock:∀c:Clock,∀z∉D,caloricMeasure (wienerMeasure 1) c Dᶜ z≪actualGaugeHausdorff g)
    (i:ActualPeriodicIndex)(c:Clock){z:SpaceTime 1}(hz:z∉actualPeriodicCopy D i):
    caloricMeasure (wienerMeasure 1) c (actualPeriodicCopy D i)ᶜ z≪actualGaugeHausdorff g:=by
  let a:=renewalScalarPoint (i.1:ℝ)
  let b:=16*(i.2.1:ℝ)-15/2
  let U:=actualPeriodicBase D i.2.2
  let T:=actualBlockTranslate a b
  let R:=actualBlockTranslate (-a) (-b)
  have hSur:Surjective T:=fun y=>⟨R y,actualBlockTranslate_inverse' a b y⟩
  have hzR:R z∉U:=fun h=>hz ⟨R z,h,actualBlockTranslate_inverse' a b z⟩
  change caloricMeasure (wienerMeasure 1) c (T '' U)ᶜ z≪_
  rw [actualBlockTranslate_obstacle_caloric a b c (wienerMeasure 1)
    (actualPeriodicBase_compact hD i.2.2).isClosed z]
  exact actualGauge_map_preserves_ac g (actualBlockTranslate_isometry a b) hSur _
    (actualPeriodicBase_caloric_ac g hD hBlock i.2.2 c hzR)

theorem actualPeriodicObstacle_caloric_ac (g:ℝ≥0∞→ℝ≥0∞){D:Set (SpaceTime 1)}
    (hD:IsCompact D)(hX:∀z∈D,|z.1 0|≤1)
    (hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7)
    (hBlock:∀c:Clock,∀z∉D,caloricMeasure (wienerMeasure 1) c Dᶜ z≪actualGaugeHausdorff g)
    (c:Clock){z:SpaceTime 1}(hz:z∉actualPeriodicObstacle D):
    caloricMeasure (wienerMeasure 1) c (actualPeriodicObstacle D)ᶜ z≪actualGaugeHausdorff g:=by
  apply Measure.AbsolutelyContinuous.mk
  intro E hE hNull
  exact actual_countable_obstacle_null_from_exterior (wienerMeasure 1) c (actualPeriodicCopy D)
    (fun i=>(actualPeriodicCopy_compact hD i).isClosed) (actualPeriodicObstacle_closed hD hX hT) hz hE
    (fun i y hy=>actualPeriodicCopy_caloric_ac g hD hBlock i c hy hNull)

end Caloric.Actual
