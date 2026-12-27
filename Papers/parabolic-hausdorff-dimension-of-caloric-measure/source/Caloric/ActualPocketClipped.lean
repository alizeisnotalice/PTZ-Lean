import Caloric.ActualPocketJointKernel

/-! A jointly Borel representative of the actual pocket density
satisfying its envelope at every duration, obtained by clipping
only a true null discrepancy. This is useful for summing physical
release kernels pointwise and does not change their measures. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real

def pocketDensityEnvelope (a b t:ℝ) : ℝ≥0∞ :=
  if 0<t then ENNReal.ofReal (8*(b-a)^2/(π^3*t^2)) else 0

theorem pocketDensityEnvelope_measurable (a b:ℝ) : Measurable (pocketDensityEnvelope a b) := by
  unfold pocketDensityEnvelope
  exact Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const

def pocketRightSafe (a b:ℝ) (z:SpaceTime 1) (t:ℝ) : ℝ≥0∞ :=
  min (pocketRightJointDensity a b z t) (pocketDensityEnvelope a b t)

def pocketLeftSafe (a b:ℝ) (z:SpaceTime 1) (t:ℝ) : ℝ≥0∞ :=
  min (pocketLeftJointDensity a b z t) (pocketDensityEnvelope a b t)

theorem pocketRightSafe_measurable (a b:ℝ) :
    Measurable (fun w:SpaceTime 1×ℝ=>pocketRightSafe a b w.1 w.2) :=
  (pocketRightJointDensity_measurable a b).min
    ((pocketDensityEnvelope_measurable a b).comp measurable_snd)

theorem pocketLeftSafe_measurable (a b:ℝ) :
    Measurable (fun w:SpaceTime 1×ℝ=>pocketLeftSafe a b w.1 w.2) :=
  (pocketLeftJointDensity_measurable a b).min
    ((pocketDensityEnvelope_measurable a b).comp measurable_snd)

theorem pocketRightSafe_bound (a b:ℝ) (z:SpaceTime 1) (t:ℝ) :
    pocketRightSafe a b z t≤pocketDensityEnvelope a b t :=
  min_le_right _ _

theorem pocketLeftSafe_bound (a b:ℝ) (z:SpaceTime 1) (t:ℝ) :
    pocketLeftSafe a b z t≤pocketDensityEnvelope a b t :=
  min_le_right _ _

lemma pocketRightJointDensity_nonpos_ae {a b:ℝ} {z:SpaceTime 1} (hz:z∈intervalDomain a b) :
    ∀ᵐ t ∂volume,t≤0→pocketRightJointDensity a b z t=0 := by
  have h0 : intervalRightTimeLaw a b z (Iic 0)=0 := by
    have h := (intervalRightTimeLaw_le_ray hz) (Iic 0)
    have hR := rayHitTimeLaw_positive (wienerLaw_actual 1) (0:Fin 1) (sub_pos.2 hz.2)
    rw [compl_Ioi] at hR
    exact le_antisymm (h.trans_eq hR) zero_le
  have hD : ∫⁻ t in Iic 0,pocketRightJointDensity a b z t=0 := by
    rw [←withDensity_apply _ measurableSet_Iic,pocketRightJointDensity_exact hz,h0]
  have hMeas : Measurable (pocketRightJointDensity a b z) := by
    unfold pocketRightJointDensity
    exact (measurable_gaussianPDF 0 1).mul (Kernel.measurable_rnDeriv_right (intervalRightKernel a b) pocketReference z)
  have hAE := (lintegral_eq_zero_iff hMeas).1 hD
  exact (ae_restrict_iff' measurableSet_Iic).1 hAE

theorem pocketRightSafe_exact {a b:ℝ} {z:SpaceTime 1} (hz:z∈intervalDomain a b) :
    volume.withDensity (pocketRightSafe a b z)=intervalRightTimeLaw a b z := by
  rw [←pocketRightJointDensity_exact hz]
  apply withDensity_congr_ae
  filter_upwards [pocketRightJointDensity_bound hz,pocketRightJointDensity_nonpos_ae hz] with t ht h0
  unfold pocketRightSafe pocketDensityEnvelope
  by_cases h:0<t
  · rw [if_pos h,min_eq_left (ht h)]
  · rw [if_neg h,h0 (le_of_not_gt h),min_self]

theorem pocketLeftSafe_exact {a b:ℝ} {z:SpaceTime 1} (hz:z∈intervalDomain a b) :
    volume.withDensity (pocketLeftSafe a b z)=intervalLeftTimeLaw a b z := by
  have hz' : (-z.1,z.2)∈intervalDomain (-b) (-a) := by
    change (-z.1:Spatial 1) 0∈Ioo (-b) (-a)
    simp [hz.1,hz.2]
  have he : pocketLeftSafe a b z=pocketRightSafe (-b) (-a) (-z.1,z.2) := by
    funext t
    unfold pocketLeftSafe pocketRightSafe pocketLeftJointDensity pocketDensityEnvelope
    rw [show -a- -b=b-a by ring]
  rw [he,pocketRightSafe_exact hz',intervalLeft_reflect_law]

end Caloric.Actual
