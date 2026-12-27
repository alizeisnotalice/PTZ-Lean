import Caloric.ActualPositiveHeatClassical

/-! Positive-time cutoff Green formula. At every counted test point
the truncated Gaussian solves the true classical homogeneous heat
equation; its global smooth truncation justifies ordinary IBP. Draft. -/
noncomputable section
open scoped Topology InnerProductSpace BigOperators MeasureTheory
namespace Caloric.Actual
open Set Filter Real MeasureTheory

def heatCutTest {n : ℕ} (φ : OrdinaryST n→ℝ) (ε : ℝ) (z : OrdinaryST n) :=
  φ z*positiveTimeCut ε z.2

theorem positiveTimeGraph_contDiff (n : ℕ) (ε : ℝ) :
    ContDiff ℝ 2 (fun z : OrdinaryST n=>positiveTimeCut ε z.2) :=
  (positiveTimeCut_contDiff.of_le (by norm_num)).comp contDiff_snd

theorem positiveTimeGraph_spacePartial {n : ℕ} (ε : ℝ) (z : OrdinaryST n) (e : Spatial n) :
    ordinaryPartial (e,0) (fun w : OrdinaryST n=>positiveTimeCut ε w.2) z=0 := by
  rw [ordinaryPartial_line_eq ((positiveTimeGraph_contDiff n ε).differentiable (by norm_num) z)]
  simp

theorem positiveTimeGraph_timePartial {n : ℕ} (ε : ℝ) (z : OrdinaryST n) :
    ordinaryPartial (physTimeDir n) (fun w : OrdinaryST n=>positiveTimeCut ε w.2) z=
      deriv (positiveTimeCut ε) z.2 := by
  have hc : ContDiff ℝ 1 (positiveTimeCut ε) := positiveTimeCut_contDiff.of_le (by norm_num)
  have hd := hc.differentiable (by norm_num) z.2
  rw [ordinaryPartial_line_eq ((positiveTimeGraph_contDiff n ε).differentiable (by norm_num) z)]
  have hD : HasDerivAt (positiveTimeCut ε) (deriv (positiveTimeCut ε) z.2) ((fun u : ℝ=>z.2+u) 0) := by simpa using hd.hasDerivAt
  have h := hD.comp 0 ((hasDerivAt_id (0:ℝ)).const_add z.2)
  simpa [physTimeDir,Function.comp_def] using h.deriv

theorem heatCutTest_spacePartial {n : ℕ} {φ : OrdinaryST n→ℝ}
    (hφ : ContDiff ℝ 2 φ) (ε : ℝ) (e : Spatial n) (z : OrdinaryST n) :
    ordinaryPartial (e,0) (heatCutTest φ ε) z=
      ordinaryPartial (e,0) φ z*positiveTimeCut ε z.2 := by
  unfold heatCutTest
  rw [ordinaryPartial_mul (hφ.differentiable (by norm_num) z)
    ((positiveTimeGraph_contDiff n ε).differentiable (by norm_num) z),
    positiveTimeGraph_spacePartial,mul_zero,add_zero]

theorem heatCutTest_spaceSecond {n : ℕ} {φ : OrdinaryST n→ℝ}
    (hφ : ContDiff ℝ 2 φ) (ε : ℝ) (e : Spatial n) (z : OrdinaryST n) :
    ordinarySecond (e,0) (heatCutTest φ ε) z=
      ordinarySecond (e,0) φ z*positiveTimeCut ε z.2 := by
  unfold ordinarySecond
  rw [funext (heatCutTest_spacePartial hφ ε e),
    ordinaryPartial_mul ((ordinaryPartial_contDiff (e,0) hφ).differentiable (by norm_num) z)
      ((positiveTimeGraph_contDiff n ε).differentiable (by norm_num) z),
    positiveTimeGraph_spacePartial,mul_zero,add_zero]

theorem heatCutTest_adjoint {n : ℕ} {φ : OrdinaryST n→ℝ}
    (hφ : ContDiff ℝ 2 φ) (ε : ℝ) (z : OrdinaryST n) :
    physAdjoint (heatCutTest φ ε) z=
      physAdjoint φ z*positiveTimeCut ε z.2+φ z*deriv (positiveTimeCut ε) z.2 := by
  unfold physAdjoint physLap physSpaceDir
  simp_rw [heatCutTest_spaceSecond hφ,←Finset.sum_mul]
  unfold heatCutTest
  rw [ordinaryPartial_mul (hφ.differentiable (by norm_num) z)
    ((positiveTimeGraph_contDiff n ε).differentiable (by norm_num) z),
    positiveTimeGraph_timePartial]
  ring

theorem positiveHeat_cutoff_identity {n : ℕ} {φ : OrdinaryST n→ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    {ε : ℝ} (hε : 0<ε) :
    (∫ z,physicalKernel z*physAdjoint φ z*positiveTimeCut ε z.2)=
      -(∫ z,physicalKernel z*φ z*deriv (positiveTimeCut ε) z.2) := by
  let χ (z : OrdinaryST n) := heatCutTest φ ε z
  let W := @truncatedPhysicalHeat n ε
  have hχ : ContDiff ℝ 2 χ := hφ.mul (positiveTimeGraph_contDiff n ε)
  have hχc : HasCompactSupport χ := hφc.mul_right
  have hW := truncatedPhysicalHeat_contDiff (n:=n) hε
  have hleft : (∫ z,χ z*physDefect W z)=0 := by
    have hpoint : ∀ z,χ z*physDefect W z=0 := by
      intro z
      by_cases ht:z.2≤ε
      · simp [χ,heatCutTest,positiveTimeCut_zero hε ht]
      · have ht' : 2*(ε/3)<z.2 := by linarith [lt_of_not_ge ht]
        simp [W,truncatedPhysicalHeat_classical hε z ht']
    simp_rw [hpoint];simp
  have hIBP := actual_phys_IBP hχ hχc hW
  rw [hleft] at hIBP
  have he : (fun z=>W z*physAdjoint χ z)=
    (fun z=>physicalKernel z*physAdjoint φ z*positiveTimeCut ε z.2+
      physicalKernel z*φ z*deriv (positiveTimeCut ε) z.2) := by
    funext z
    rw [show χ=heatCutTest φ ε from rfl,heatCutTest_adjoint hφ]
    by_cases ht:2*(ε/3)<z.2
    · have hOne := positiveTimeCut_one (by positivity : 0<ε/3) ht.le
      simp [W,truncatedPhysicalHeat,hOne]
      ring
    · have ht' : z.2<ε := by linarith [le_of_not_gt ht]
      have hcut := positiveTimeCut_zero hε ht'.le
      have hd := positiveTimeCut_deriv_off hε (t:=z.2) (fun h=>ht'.not_ge h.1)
      simp [hcut,hd]
  have hdχ : Continuous (deriv (positiveTimeCut ε)) :=
    (positiveTimeCut_contDiff.of_le (show (1:WithTop ℕ∞)≤↑(⊤:ℕ∞) by norm_num)).continuous_deriv
      (by norm_num)
  have hq₁ : Continuous (fun z : OrdinaryST n=>physAdjoint φ z*positiveTimeCut ε z.2) :=
    (physAdjoint_continuous hφ).mul ((positiveTimeGraph_contDiff n ε).continuous)
  have hq₁c : HasCompactSupport (fun z : OrdinaryST n=>physAdjoint φ z*positiveTimeCut ε z.2) :=
    (physAdjoint_compact hφc).mul_right
  have hq₂ : Continuous (fun z : OrdinaryST n=>φ z*deriv (positiveTimeCut ε) z.2) :=
    hφ.continuous.mul (hdχ.comp continuous_snd)
  have hq₂c : HasCompactSupport (fun z : OrdinaryST n=>φ z*deriv (positiveTimeCut ε) z.2) :=
    hφc.mul_right
  have hi₁ : Integrable (fun z=>physicalKernel z*physAdjoint φ z*positiveTimeCut ε z.2) := by
    convert physical_heat_compact_integrable ((0,0):OrdinaryST n) hq₁ hq₁c using 1
    funext z
    simp [physicalKernel,shiftedPhysicalHeat,mul_assoc]
  have hi₂ : Integrable (fun z=>physicalKernel z*φ z*deriv (positiveTimeCut ε) z.2) := by
    convert physical_heat_compact_integrable ((0,0):OrdinaryST n) hq₂ hq₂c using 1
    funext z
    simp [physicalKernel,shiftedPhysicalHeat,mul_assoc]
  rw [he,integral_add hi₁ hi₂] at hIBP
  linarith

end Caloric.Actual
