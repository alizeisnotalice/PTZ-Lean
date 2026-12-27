import Caloric.ActualGapContactLaw
import Caloric.ActualKernelTVInput
import Caloric.ActualGaussianBandMass

/-! Literal single-gap common-part law comparison in source Lemma8.
The same physical time/endpoint subkernel is integrated against two
actual shifted Gaussian placement measures on the common gap. The
bound accounts for both kernel variation and input alignment cost.
All source-only until actual Lean checking. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real

def actualStaticLeftKernel (a b:ℝ):Kernel ℝ ℝ:=
  ⟨fun z=>staticPairLaw a b a (lineSpaceTime z),
    (staticPairLaw_measurable a b a).comp lineSpaceTime_measurable⟩

def actualStaticRightKernel (a b:ℝ):Kernel ℝ ℝ:=
  ⟨fun z=>staticPairLaw a b b (lineSpaceTime z),
    (staticPairLaw_measurable a b b).comp lineSpaceTime_measurable⟩

lemma actualStaticPairLaw_subprobability (a b y:ℝ)(z:SpaceTime 1):
    staticPairLaw a b y z univ≤1:=by
  have hT:Measurable (fun p:SpatialPath 1=>(staticPairTime a b z p).toReal):=by
    unfold staticPairTime
    exact ENNReal.measurable_toReal.comp (exitTime_measurable (c:=.forward) (staticPairDomain_open a b) z)
  unfold staticPairLaw
  rw [Measure.map_apply hT MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
  exact prob_le_one

lemma actualStaticLeftKernel_subprob (a b z:ℝ):(actualStaticLeftKernel a b) z univ≤1:=
  actualStaticPairLaw_subprobability a b a (lineSpaceTime z)
lemma actualStaticRightKernel_subprob (a b z:ℝ):(actualStaticRightKernel a b) z univ≤1:=
  actualStaticPairLaw_subprobability a b b (lineSpaceTime z)

instance actualStaticLeftKernel_finite (a b:ℝ):IsFiniteKernel (actualStaticLeftKernel a b):=
  ⟨⟨1,by norm_num,actualStaticLeftKernel_subprob a b⟩⟩
instance actualStaticRightKernel_finite (a b:ℝ):IsFiniteKernel (actualStaticRightKernel a b):=
  ⟨⟨1,by norm_num,actualStaticRightKernel_subprob a b⟩⟩

lemma actualStaticLeftKernel_inside {a b z:ℝ}(hz:z∈Ioo a b):
    actualStaticLeftKernel a b z=intervalLeftTimeLaw a b (lineSpaceTime z):=by
  exact staticPairLaw_inside_left (by change z∈Ioo _ _;exact hz)
lemma actualStaticRightKernel_inside {a b z:ℝ}(hz:z∈Ioo a b):
    actualStaticRightKernel a b z=intervalRightTimeLaw a b (lineSpaceTime z):=by
  exact staticPairLaw_inside_right (by change z∈Ioo _ _;exact hz)

/-- Common left-aligned part of an actual gap: the one-side entire
subprobability law varies by the exact gambler's-ruin bound. -/
theorem actual_left_aligned_gap_input_change {a b B:ℝ}(hab:a<b)(hb:b≤B)
    (μ ν:Measure ℝ)[IsFiniteMeasure μ][IsFiniteMeasure ν]
    (hSupp:∀ᵐz∂μ,z∈Ioo a b):
    signedMeasureTV (μ.bind (actualStaticLeftKernel a b)) (ν.bind (actualStaticLeftKernel a B))≤
      ENNReal.ofReal ((B-b)/(b-a))*μ univ+signedMeasureTV μ ν := by
  apply (actual_two_input_kernel_tv_le μ ν (actualStaticLeftKernel a b)
    (actualStaticLeftKernel a B) (actualStaticLeftKernel_subprob a B)).trans
  apply add_le_add _ le_rfl
  calc
    _≤∫⁻z,ENNReal.ofReal ((B-b)/(b-a))∂μ:=by
      apply lintegral_mono_ae
      filter_upwards [hSupp] with z hz
      rw [signedMeasureTV_congr (actualStaticLeftKernel_inside hz)
        (actualStaticLeftKernel_inside (show z∈Ioo a B from ⟨hz.1,hz.2.trans_le hb⟩)),signedMeasureTV_comm]
      exact actual_left_timeLaw_gap_tv (by change z∈Ioo _ _;exact hz) hb
    _=_:=lintegral_const _

/-- Right alignment retains the true time sublaw after reflected
near/far endpoint comparison. -/
theorem actual_right_aligned_gap_input_change {A a b:ℝ}(hab:a<b)(ha:A≤a)
    (μ ν:Measure ℝ)[IsFiniteMeasure μ][IsFiniteMeasure ν]
    (hSupp:∀ᵐz∂μ,z∈Ioo a b):
    signedMeasureTV (μ.bind (actualStaticRightKernel a b)) (ν.bind (actualStaticRightKernel A b))≤
      ENNReal.ofReal ((a-A)/(b-a))*μ univ+signedMeasureTV μ ν := by
  apply (actual_two_input_kernel_tv_le μ ν (actualStaticRightKernel a b)
    (actualStaticRightKernel A b) (actualStaticRightKernel_subprob A b)).trans
  apply add_le_add _ le_rfl
  calc
    _≤∫⁻z,ENNReal.ofReal ((a-A)/(b-a))∂μ:=by
      apply lintegral_mono_ae
      filter_upwards [hSupp] with z hz
      rw [signedMeasureTV_congr (actualStaticRightKernel_inside hz)
        (actualStaticRightKernel_inside (show z∈Ioo A b from ⟨ha.trans_lt hz.1,hz.2⟩)),signedMeasureTV_comm]
      exact actual_right_timeLaw_gap_tv (by change z∈Ioo _ _;exact hz) ha
    _=_:=lintegral_const _

end Caloric.Actual
