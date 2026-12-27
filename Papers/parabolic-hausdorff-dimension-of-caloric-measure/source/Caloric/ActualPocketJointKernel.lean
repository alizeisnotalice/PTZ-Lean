import Caloric.ActualPocketReflection
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Distributions.Gaussian.Real

/-! A joint physical endpoint-time density. The Radon–Nikodym derivative
is a genuine jointly measurable Mathlib kernel derivative against a
nondegenerate Gaussian reference, then converted to Lebesgue density.
No arbitrary uncoordinated selection of per-start RN versions. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real

theorem intervalRightLaw_measurable (a b : ℝ) :
    Measurable (intervalRightTimeLaw a b) := by
  let P := wienerMeasure 1
  let J (w : SpaceTime 1×SpatialPath 1) := exitTime .forward (intervalDomain a b) w.1 w.2
  let E (w : SpaceTime 1×SpatialPath 1) := exactIntervalEnd a b w.1 w.2
  have hJ : Measurable J := actual_exitTime_joint_measurable (c:=.forward) (intervalDomain_open a b)
  have hE : Measurable E := intervalEnd_joint_measurable a b
  have ht : Measurable (fun w=>(J w).toReal) := ENNReal.measurable_toReal.comp hJ
  apply Measure.measurable_of_measurable_coe
  intro B hB
  let U : Set (SpaceTime 1×SpatialPath 1) := {w|(J w).toReal∈B∧J w≠⊤∧E w=b}
  have hU : MeasurableSet U := (ht hB).inter
    ((measurableSet_eq_fun hJ measurable_const).compl.inter
      (measurableSet_eq_fun hE measurable_const))
  have he : (fun z=>intervalRightTimeLaw a b z B)=(fun z=>P (Prod.mk z ⁻¹' U)) := by
    funext z
    unfold intervalRightTimeLaw
    have hτ : Measurable (fun p:SpatialPath 1=>(exitTime .forward (intervalDomain a b) z p).toReal) :=
      ENNReal.measurable_toReal.comp (exitTime_measurable (c:=.forward) (intervalDomain_open a b) z)
    rw [Measure.map_apply hτ hB,Measure.restrict_apply (hτ hB)]
    rfl
  rw [he]
  exact measurable_measure_prodMk_left hU

def intervalRightKernel (a b : ℝ) : Kernel (SpaceTime 1) ℝ :=
  ⟨intervalRightTimeLaw a b,intervalRightLaw_measurable a b⟩

instance intervalRightKernel_finite (a b : ℝ) : IsFiniteKernel (intervalRightKernel a b) := by
  constructor
  refine ⟨1,by norm_num,?_⟩
  intro z
  change intervalRightTimeLaw a b z univ≤1
  unfold intervalRightTimeLaw
  have hτ : Measurable (fun p:SpatialPath 1=>(exitTime .forward (intervalDomain a b) z p).toReal) :=
    ENNReal.measurable_toReal.comp (exitTime_measurable (c:=.forward) (intervalDomain_open a b) z)
  rw [Measure.map_apply hτ MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ]
  exact (measure_mono (subset_univ _)).trans_eq measure_univ

def pocketReference : Kernel (SpaceTime 1) ℝ := Kernel.const _ (gaussianReal 0 1)

instance pocketReference_finite : IsFiniteKernel pocketReference := by
  unfold pocketReference;infer_instance

def pocketRightJointDensity (a b : ℝ) (z : SpaceTime 1) (t : ℝ) : ℝ≥0∞ :=
  gaussianPDF 0 1 t * Kernel.rnDeriv (intervalRightKernel a b) pocketReference z t

theorem pocketRightJointDensity_measurable (a b : ℝ) :
    Measurable (fun w : SpaceTime 1×ℝ=>pocketRightJointDensity a b w.1 w.2) :=
  ((measurable_gaussianPDF 0 1).comp measurable_snd).mul
    (Kernel.measurable_rnDeriv (intervalRightKernel a b) pocketReference)

theorem pocketRightJointDensity_exact {a b : ℝ} {z : SpaceTime 1} (hz : z∈intervalDomain a b) :
    volume.withDensity (pocketRightJointDensity a b z)=intervalRightTimeLaw a b z := by
  have hAC : intervalRightTimeLaw a b z≪volume := by
    rw [←intervalRight_density_exact hz]
    exact withDensity_absolutelyContinuous _ _
  have hAC' : intervalRightKernel a b z≪pocketReference z := hAC.trans
    (gaussianReal_absolutelyContinuous' 0 (v:=1) (by norm_num))
  have hm := Kernel.withDensity_rnDeriv_eq hAC'
  rw [Kernel.withDensity_apply] at hm
  · change (gaussianReal 0 1).withDensity (Kernel.rnDeriv (intervalRightKernel a b) pocketReference z)
      =intervalRightTimeLaw a b z at hm
    rw [gaussianReal_of_var_ne_zero 0 (v:=1) (by norm_num),
      ←MeasureTheory.withDensity_mul volume (measurable_gaussianPDF 0 1)
        (Kernel.measurable_rnDeriv_right (intervalRightKernel a b) pocketReference z)] at hm
    exact hm
  · exact Kernel.measurable_rnDeriv (intervalRightKernel a b) pocketReference

/-- Uniqueness of the chosen joint version allows the sharp bound to
hold almost everywhere for each actual in-interval input. -/
theorem pocketRightJointDensity_bound {a b : ℝ} {z : SpaceTime 1} (hz : z∈intervalDomain a b) :
    ∀ᵐ t ∂volume,0<t→pocketRightJointDensity a b z t≤
      ENNReal.ofReal (8*(b-a)^2/(π^3*t^2)) := by
  have h := pocketRightJointDensity_exact hz
  rw [←intervalRight_density_exact hz] at h
  have he : pocketRightJointDensity a b z=ᵐ[volume]actualPocketRightDensity a b z := by
    apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      ((pocketRightJointDensity_measurable a b).comp (measurable_const.prodMk measurable_id))
      (Measure.measurable_rnDeriv _ _)
    intro B hB hfin
    rw [←withDensity_apply _ hB,←withDensity_apply _ hB]
    change volume.withDensity (pocketRightJointDensity a b z) B=volume.withDensity (actualPocketRightDensity a b z) B
    rw [h]
  filter_upwards [he,actual_right_pocket_density_bound hz] with t h1 h2
  rwa [h1]

def pocketLeftJointDensity (a b : ℝ) (z : SpaceTime 1) (t : ℝ) : ℝ≥0∞ :=
  pocketRightJointDensity (-b) (-a) (-z.1,z.2) t

theorem pocketLeftJointDensity_measurable (a b : ℝ) :
    Measurable (fun w:SpaceTime 1×ℝ=>pocketLeftJointDensity a b w.1 w.2) := by
  unfold pocketLeftJointDensity
  exact (pocketRightJointDensity_measurable (-b) (-a)).comp
    (((continuous_neg.comp continuous_fst).prodMk continuous_snd).measurable.comp measurable_fst |>.prodMk measurable_snd)

theorem pocketLeftJointDensity_exact {a b : ℝ} {z : SpaceTime 1} (hz : z∈intervalDomain a b) :
    volume.withDensity (pocketLeftJointDensity a b z)=intervalLeftTimeLaw a b z := by
  have hz' : (-z.1,z.2)∈intervalDomain (-b) (-a) := by
    change (-z.1:Spatial 1) 0∈Ioo (-b) (-a)
    simp [hz.1,hz.2]
  unfold pocketLeftJointDensity
  rw [pocketRightJointDensity_exact hz',intervalLeft_reflect_law]

theorem pocketLeftJointDensity_bound {a b : ℝ} {z : SpaceTime 1} (hz : z∈intervalDomain a b) :
    ∀ᵐ t ∂volume,0<t→pocketLeftJointDensity a b z t≤
      ENNReal.ofReal (8*(b-a)^2/(π^3*t^2)) := by
  have hz' : (-z.1,z.2)∈intervalDomain (-b) (-a) := by
    change (-z.1:Spatial 1) 0∈Ioo (-b) (-a)
    simp [hz.1,hz.2]
  have h := pocketRightJointDensity_bound hz'
  have he : -a- -b=b-a := by ring
  simpa [pocketLeftJointDensity,he] using h

end Caloric.Actual
