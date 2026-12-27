import Caloric.ActualContactEnergyBudget
import Caloric.ActualAreaReceiver
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

/-! The literal weighted area inequality and cutoff-difference loss.
The counted set is the actual contact set (including all three
derivative inequalities), and uses the actual determinant. Draft. -/
noncomputable section
open scoped Topology MeasureTheory ENNReal InnerProductSpace
namespace Caloric.Actual
open Set Real MeasureTheory Filter Metric Function

theorem contactMap_contDiff_one {n : ℕ} {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) (a : ℝ) : ContDiff ℝ 1 (contactMap v a) := by
  have hg := smooth_spatialGradient hv
  have hV : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  unfold contactMap
  have hG2 : ContDiff ℝ 1 (fun z=>‖spatialGradient v z‖^2) := (contDiff_norm_sq ℝ).comp hg
  exact (contDiff_fst.sub (hg.const_smul a⁻¹)).prodMk
    ((contDiff_snd.add (hV.div_const a)).sub (hG2.div_const (2*a^2)))

theorem contactJacobian_continuous {n : ℕ} {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) (a : ℝ) : Continuous (contactJacobian v a) := by
  unfold contactJacobian
  exact ContinuousLinearMap.continuous_det.comp
    ((contactMap_contDiff_one hv a).continuous_fderiv (by norm_num))

theorem contactLoss_measurable {n : ℕ} {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) (a0 a : ℝ) : Measurable (contactLoss v a0 a) := by
  unfold contactLoss
  exact measurable_const.sub ((contactJacobian_continuous hv a).measurable.indicator
    (contactAdmissible_closed hv a0 a).measurableSet)

theorem compact_restrict_integrable {n : ℕ} {D : Set (OrdinaryST n)}
    (hD : IsOpen D) (hK : IsCompact (closure D)) {g : OrdinaryST n→ℝ}
    (hg : Measurable g) (hBound : ∃ B : ℝ,∀ z∈D,‖g z‖≤B) : IntegrableOn g D := by
  have hDfin : volume D≠⊤ := ne_top_of_le_ne_top hK.measure_ne_top (measure_mono subset_closure)
  letI : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.2 hDfin
  obtain ⟨B,hB⟩ := hBound
  exact Integrable.mono' (integrable_const B) hg.aestronglyMeasurable
    ((ae_restrict_mem hD.measurableSet).mono fun z hz=>hB z hz)

/-- Product of bounded measurable factor and true continuous function
is integrable on the compactly bounded physical region. -/
theorem compact_restrict_bounded_mul {n : ℕ} {D : Set (OrdinaryST n)}
    (hD : IsOpen D) (hK : IsCompact (closure D)) {g q : OrdinaryST n→ℝ}
    (hg : Measurable g) {B : ℝ} (hB : 0≤B) (hBound : ∀ z∈D,‖g z‖≤B)
    (hq : Continuous q) : IntegrableOn (fun z=>g z*q z) D := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hq.continuousOn
  refine compact_restrict_integrable hD hK (hg.mul hq.measurable)
    ⟨B*max 0 C,?_⟩
  intro z hz
  rw [norm_mul]
  exact mul_le_mul (hBound z hz) ((hC z (subset_closure hz)).trans (le_max_right _ _))
    (norm_nonneg _) hB

theorem contactLoss_bounds_on {n : ℕ} {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) {D : Set (OrdinaryST n)} {a0 a : ℝ} (ha : 0<a)
    (hF : ∀ z∈D,0≤physDefect v z) :
    ∀ z∈D,0≤contactLoss v a0 a z ∧ contactLoss v a0 a z≤1 := by
  intro z hz
  exact contactLoss_mem_Icc hv ha z (by rw [(contact_ordinary_jets hv z).1];exact hF z hz)

/-- The weighted area comparison in the manuscript for the
non-injective contact map. No multiplicity hypothesis is used. -/
theorem actual_contact_area_inequality {n : ℕ} {v ψ : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hψ0 : ∀ z,0≤ψ z)
    {D : Set (OrdinaryST n)} (hD : IsOpen D) (hK : IsCompact (closure D))
    {a0 a : ℝ} (ha : 0<a)
    (hCover : tsupport ψ⊆contactMap v a '' (D∩{z | contactAdmissible v a0 a z})) :
    (∫ z,ψ z)≤∫ z in D,(1-contactLoss v a0 a z)*ψ (contactMap v a z) := by
  let C : Set (OrdinaryST n) := {z | contactAdmissible v a0 a z}
  let S := D∩C
  let J := contactJacobian v a
  let P := contactMap v a
  have hCm : MeasurableSet C := (contactAdmissible_closed hv a0 a).measurableSet
  have hS : MeasurableSet S := hD.measurableSet.inter hCm
  have hPm : Measurable P := (contactMap_continuous hv a).measurable
  have hJ : Continuous J := contactJacobian_continuous hv a
  have hJac : Measurable (jacobianWeight (fderiv ℝ P)) :=
    ENNReal.measurable_ofReal.comp hJ.abs.measurable
  have hI : Integrable ψ := hψ.integrable_of_hasCompactSupport hψc
  have hI' : IntegrableOn (fun z=>|J z| *ψ (P z)) S := by
    apply IntegrableOn.mono_set _ (show S⊆closure D from inter_subset_left.trans subset_closure)
    apply ContinuousOn.integrableOn_compact hK
    exact (hJ.abs.mul (hψ.comp (contactMap_continuous hv a))).continuousOn
  have hArea := contact_cover_weighted_integral (volume : Measure (OrdinaryST n))
    hPm hS (isClosed_tsupport ψ).measurableSet hCover
    (fun z _=>(contactMap_contDiff_one hv a).differentiable (by norm_num) z |>.hasFDerivAt)
    hJac hψ.measurable hψ0 (fun z hz=>image_eq_zero_of_notMem_tsupport hz) hI hI'
  refine hArea.trans_eq ?_
  change (∫ z in D∩C,|J z| *ψ (P z))=_
  have he : (∫ z in D,C.indicator (fun z=>|J z| *ψ (P z)) z)=
      ∫ z in D∩C,|J z| *ψ (P z) := by
    rw [MeasureTheory.integral_indicator hCm,Measure.restrict_restrict hCm,inter_comm]
  rw [←he]
  -- The explicitly inserted indicator is exactly 1-E on the counted
  -- set; outside it both integrands vanish.
  apply integral_congr_ae
  exact ae_of_all _ (fun z=>by
    by_cases hc:z∈C
    · have hJ0 := (actual_contactJacobian_bounds hv ha z hc.2.1 hc.2.2.1).1
      simp [contactLoss,C,J,P,hc,abs_of_nonneg hJ0]
    · simp [contactLoss,C,J,P,hc])

def contactLossIntegral {n : ℕ} (ψ v : OrdinaryST n→ℝ)
    (D : Set (OrdinaryST n)) (a0 a : ℝ) :=
  ∫ z in D,ψ z*contactLoss v a0 a z

theorem actual_contact_area_loss_difference {n : ℕ} {v ψ : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) (hψ : Continuous ψ) (hψc : HasCompactSupport ψ)
    (hψ0 : ∀ z,0≤ψ z)
    {D : Set (OrdinaryST n)} (hD : IsOpen D) (hK : IsCompact (closure D))
    (hSupp : tsupport ψ⊆D)
    {a0 a : ℝ} (ha : 0<a) (hF : ∀ z∈D,0≤physDefect v z)
    (hCover : tsupport ψ⊆contactMap v a '' (D∩{z | contactAdmissible v a0 a z})) :
    0≤contactLossIntegral ψ v D a0 a ∧
    contactLossIntegral ψ v D a0 a≤
      ∫ z in D,(1-contactLoss v a0 a z)*(ψ (contactMap v a z)-ψ z) := by
  let E := contactLoss v a0 a
  let P := contactMap v a
  have hE := contactLoss_bounds_on hv (a0:=a0) ha hF
  have hEm : Measurable E := contactLoss_measurable hv a0 a
  have hE1 : ∀ z∈D,‖E z‖≤1 := fun z hz=>by
    rw [Real.norm_of_nonneg (hE z hz).1]
    exact (hE z hz).2
  have h1E : ∀ z∈D,‖1-E z‖≤1 := fun z hz=>by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (hE z hz).2)]
    linarith [(hE z hz).1]
  have hψD : IntegrableOn ψ D :=
    (hψ.continuousOn.integrableOn_compact hK).mono_set subset_closure
  have hEψ : IntegrableOn (fun z=>E z*ψ z) D :=
    compact_restrict_bounded_mul hD hK hEm zero_le_one hE1 hψ
  have h1ψ : IntegrableOn (fun z=>(1-E z)*ψ z) D :=
    compact_restrict_bounded_mul hD hK (measurable_const.sub hEm) zero_le_one h1E hψ
  have h1ψP : IntegrableOn (fun z=>(1-E z)*ψ (P z)) D :=
    compact_restrict_bounded_mul hD hK (measurable_const.sub hEm) zero_le_one h1E
      (hψ.comp (contactMap_continuous hv a))
  have hArea := actual_contact_area_inequality hv hψ hψc hψ0 hD hK ha hCover
  have hh : (∫ z in D,ψ z)≤∫ z in D,(1-E z)*ψ (P z) := by
    rw [integral_restrict_of_point_support hD.measurableSet
      (fun z hz=>image_eq_zero_of_notMem_tsupport (fun h=>hz (hSupp h)))]
    exact hArea
  unfold contactLossIntegral
  change 0≤(∫ z in D,ψ z*E z) ∧ _
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem hD.measurableSet] with z hz
    exact mul_nonneg (hψ0 z) (hE z hz).1
  · have he₁ : (fun z=>(1-E z)*ψ z)=(fun z=>ψ z-E z*ψ z) := by funext z;ring
    have he₂ : (fun z=>(1-E z)*(ψ (P z)-ψ z))=
        (fun z=>(1-E z)*ψ (P z)-(1-E z)*ψ z) := by funext z;ring
    change (∫ z in D,ψ z*E z)≤∫ z in D,(1-E z)*(ψ (P z)-ψ z)
    rw [he₂,integral_sub h1ψP (by rw [he₁];exact hψD.sub hEψ)]
    rw [he₁,integral_sub hψD hEψ]
    simp_rw [mul_comm (ψ _)]
    linarith

end Caloric.Actual
