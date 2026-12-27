import Caloric.ActualParabolic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Actual physical coordinate jet calculus independent of contact
geometry. This makes the fundamental heat solution and entropy
chain usable directly from ordinary smooth functions. Draft. -/
noncomputable section
open scoped Topology InnerProductSpace BigOperators MeasureTheory
namespace Caloric.Actual
open Set Filter Real MeasureTheory

abbrev OrdinaryST (n : ℕ) := Spatial n×ℝ

instance (n : ℕ) : Measure.IsAddHaarMeasure (volume : Measure (OrdinaryST n)) :=
  Measure.prod.instIsAddHaarMeasure _ _

def ordinaryPartial {n : ℕ} (e : OrdinaryST n) (v : OrdinaryST n→ℝ) (z : OrdinaryST n) :=
  fderiv ℝ v z e

def ordinarySecond {n : ℕ} (e : OrdinaryST n) (v : OrdinaryST n→ℝ) :=
  ordinaryPartial e (ordinaryPartial e v)

theorem ordinaryPartial_contDiff {n : ℕ} (e : OrdinaryST n) {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) :
    ContDiff ℝ 1 (ordinaryPartial e v) :=
  ((hv.fderiv_right (m:=1) (by norm_num))).clm_apply contDiff_const

theorem ordinaryPartial_continuous {n : ℕ} (e : OrdinaryST n) {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 1 v) :
    Continuous (ordinaryPartial e v) :=
  (hv.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem ordinarySecond_continuous {n : ℕ} (e : OrdinaryST n) {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) :
    Continuous (ordinarySecond e v) :=
  ordinaryPartial_continuous e (ordinaryPartial_contDiff e hv)

theorem ordinaryPartial_compact {n : ℕ} {v : OrdinaryST n→ℝ} (hv : HasCompactSupport v)
    (e : OrdinaryST n) : HasCompactSupport (ordinaryPartial e v) :=
  hv.fderiv_apply ℝ e

/-- Exact physical integration by parts once, for any chosen
direction in ordinary space-time. -/
theorem actual_IBP_one {n : ℕ} {φ v : OrdinaryST n→ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) (hv : ContDiff ℝ 1 v)
    (e : OrdinaryST n) :
    (∫ z,φ z*ordinaryPartial e v z)=-∫ z,ordinaryPartial e φ z*v z := by
  have hφ' := ordinaryPartial_continuous e hφ
  have hv' := ordinaryPartial_continuous e hv
  have hi₁ : Integrable (fun z=>ordinaryPartial e φ z*v z) :=
    (hφ'.mul hv.continuous).integrable_of_hasCompactSupport ((ordinaryPartial_compact hφc e).mul_right)
  have hi₂ : Integrable (fun z=>φ z*ordinaryPartial e v z) :=
    (hφ.continuous.mul hv').integrable_of_hasCompactSupport hφc.mul_right
  have hi₃ : Integrable (fun z=>φ z*v z) :=
    (hφ.continuous.mul hv.continuous).integrable_of_hasCompactSupport hφc.mul_right
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    hi₁ hi₂ hi₃ (fun z _=>hφ.differentiable (by norm_num) z)
    (fun z _=>hv.differentiable (by norm_num) z)

/-- Two real directional integrations by parts. -/
theorem actual_IBP_two {n : ℕ} {φ v : OrdinaryST n→ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (hv : ContDiff ℝ 2 v)
    (e : OrdinaryST n) :
    (∫ z,φ z*ordinarySecond e v z)=∫ z,ordinarySecond e φ z*v z := by
  have h₁ := actual_IBP_one (hφ.of_le (by norm_num)) hφc
    (ordinaryPartial_contDiff e hv) e
  have h₂ := actual_IBP_one (ordinaryPartial_contDiff e hφ) (ordinaryPartial_compact hφc e)
    (hv.of_le (by norm_num)) e
  unfold ordinarySecond
  rw [h₁,h₂,neg_neg]

theorem ordinaryPartial_chain {n : ℕ} {v : OrdinaryST n→ℝ} {z : OrdinaryST n}
    (hv : DifferentiableAt ℝ v z) {F : ℝ→ℝ} {u : ℝ}
    (hF : HasDerivAt F u (v z)) (e : OrdinaryST n) :
    ordinaryPartial e (F∘v) z=u*ordinaryPartial e v z := by
  unfold ordinaryPartial
  rw [(hF.comp_hasFDerivAt z hv.hasFDerivAt).fderiv]
  rfl

theorem ordinaryPartial_mul {n : ℕ} {v w : OrdinaryST n→ℝ} {z : OrdinaryST n}
    (hv : DifferentiableAt ℝ v z) (hw : DifferentiableAt ℝ w z) (e : OrdinaryST n) :
    ordinaryPartial e (fun z=>v z*w z) z=
      ordinaryPartial e v z*w z+v z*ordinaryPartial e w z := by
  unfold ordinaryPartial
  change fderiv ℝ (v*w) z e=_
  rw [(hv.hasFDerivAt.mul hw.hasFDerivAt).fderiv]
  simp
  ring

theorem ordinarySecond_chain {n : ℕ} {v : OrdinaryST n→ℝ} (hv : ContDiff ℝ 2 v)
    {F F1 F2 : ℝ→ℝ} (hF1 : ∀ z,HasDerivAt F (F1 (v z)) (v z))
    (hF2 : ∀ z,HasDerivAt F1 (F2 (v z)) (v z))
    (e : OrdinaryST n) (z : OrdinaryST n) :
    ordinarySecond e (F∘v) z=
      F2 (v z)*(ordinaryPartial e v z)^2+F1 (v z)*ordinarySecond e v z := by
  have he : ordinaryPartial e (F∘v)=fun z=>F1 (v z)*ordinaryPartial e v z :=
    funext fun w=>ordinaryPartial_chain (hv.differentiable (by norm_num) w) (hF1 w) e
  unfold ordinarySecond
  rw [he]
  have hh : DifferentiableAt ℝ (F1∘v) z :=
    ((hF2 z).comp_hasFDerivAt z (hv.differentiable (by norm_num) z).hasFDerivAt).differentiableAt
  have hp : DifferentiableAt ℝ (ordinaryPartial e v) z :=
    (ordinaryPartial_contDiff e hv).differentiable (by norm_num) z
  rw [show (fun z=>F1 (v z)*ordinaryPartial e v z)=(fun z=>(F1∘v) z*ordinaryPartial e v z) from rfl,
    ordinaryPartial_mul hh hp e,ordinaryPartial_chain (hv.differentiable (by norm_num) z) (hF2 z)]
  simp only [Function.comp_apply]
  ring


def physSpaceDir (n : ℕ) (i : Fin n) : OrdinaryST n :=
  ((EuclideanSpace.basisFun (Fin n) ℝ) i,0)

def physTimeDir (n : ℕ) : OrdinaryST n := (0,1)

def physLap {n : ℕ} (v : OrdinaryST n→ℝ) (z : OrdinaryST n) :=
  ∑ i : Fin n,ordinarySecond (physSpaceDir n i) v z

def physDefect {n : ℕ} (v : OrdinaryST n→ℝ) (z : OrdinaryST n) :=
  physLap v z-ordinaryPartial (physTimeDir n) v z

def physAdjoint {n : ℕ} (v : OrdinaryST n→ℝ) (z : OrdinaryST n) :=
  physLap v z+ordinaryPartial (physTimeDir n) v z

def physGradientSq {n : ℕ} (v : OrdinaryST n→ℝ) (z : OrdinaryST n) :=
  ∑ i : Fin n,(ordinaryPartial (physSpaceDir n i) v z)^2

theorem physGradientSq_nonneg {n : ℕ} (v : OrdinaryST n→ℝ) (z : OrdinaryST n) :
    0≤physGradientSq v z := by unfold physGradientSq;positivity

theorem physLap_continuous {n : ℕ} {v : OrdinaryST n→ℝ} (hv : ContDiff ℝ 2 v) :
    Continuous (physLap v) := continuous_finsetSum _ (fun i _=>ordinarySecond_continuous _ hv)

theorem physAdjoint_continuous {n : ℕ} {v : OrdinaryST n→ℝ} (hv : ContDiff ℝ 2 v) :
    Continuous (physAdjoint v) := (physLap_continuous hv).add
      (ordinaryPartial_continuous _ (hv.of_le (by norm_num)))

theorem physDefect_continuous {n : ℕ} {v : OrdinaryST n→ℝ} (hv : ContDiff ℝ 2 v) :
    Continuous (physDefect v) := (physLap_continuous hv).sub
      (ordinaryPartial_continuous _ (hv.of_le (by norm_num)))

theorem physLap_compact {n : ℕ} {v : OrdinaryST n→ℝ} (hvc : HasCompactSupport v) :
    HasCompactSupport (physLap v) := by
  unfold physLap
  classical
  apply HasCompactSupport.of_support_subset_isCompact hvc
  intro z hz
  by_contra h
  apply hz
  apply Finset.sum_eq_zero
  intro i hi
  have hh : z∉tsupport (ordinaryPartial (physSpaceDir n i) v) :=
    fun hx=>h ((tsupport_fderiv_apply_subset ℝ (physSpaceDir n i)) hx)
  simp [ordinarySecond,ordinaryPartial,fderiv_of_notMem_tsupport ℝ hh]

theorem physAdjoint_compact {n : ℕ} {v : OrdinaryST n→ℝ} (hvc : HasCompactSupport v) :
    HasCompactSupport (physAdjoint v) :=
  (physLap_compact hvc).add (ordinaryPartial_compact hvc _)

theorem ordinaryPartial_local_eq {n : ℕ} {v w : OrdinaryST n→ℝ} {z : OrdinaryST n}
    (hEq : v=ᶠ[𝓝 z] w) (e : OrdinaryST n) :
    ordinaryPartial e v z=ordinaryPartial e w z := by
  unfold ordinaryPartial
  rw [hEq.fderiv_eq]

theorem ordinaryPartial_eventually_eq {n : ℕ} {v w : OrdinaryST n→ℝ} {z : OrdinaryST n}
    (hEq : v=ᶠ[𝓝 z] w) (e : OrdinaryST n) :
    ordinaryPartial e v=ᶠ[𝓝 z] ordinaryPartial e w := by
  filter_upwards [hEq.fderiv (𝕜:=ℝ)] with u hu
  unfold ordinaryPartial
  rw [hu]

theorem ordinarySecond_local_eq {n : ℕ} {v w : OrdinaryST n→ℝ} {z : OrdinaryST n}
    (hEq : v=ᶠ[𝓝 z] w) (e : OrdinaryST n) :
    ordinarySecond e v z=ordinarySecond e w z :=
  ordinaryPartial_local_eq (ordinaryPartial_eventually_eq hEq e) e

theorem physAdjoint_local_eq {n : ℕ} {v w : OrdinaryST n→ℝ} {z : OrdinaryST n}
    (hEq : v=ᶠ[𝓝 z] w) :
    physAdjoint v z=physAdjoint w z := by
  unfold physAdjoint physLap
  simp_rw [ordinarySecond_local_eq hEq,ordinaryPartial_local_eq hEq]

theorem physDefect_local_eq {n : ℕ} {v w : OrdinaryST n→ℝ} {z : OrdinaryST n}
    (hEq : v=ᶠ[𝓝 z] w) :
    physDefect v z=physDefect w z := by
  unfold physDefect physLap
  simp_rw [ordinarySecond_local_eq hEq,ordinaryPartial_local_eq hEq]

theorem actual_phys_IBP {n : ℕ} {φ v : OrdinaryST n→ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (hv : ContDiff ℝ 2 v) :
    (∫ z,φ z*physDefect v z)=∫ z,v z*physAdjoint φ z := by
  have hiSpace (e : OrdinaryST n) : Integrable (fun z=>φ z*ordinarySecond e v z) :=
    (hφ.continuous.mul (ordinarySecond_continuous e hv)).integrable_of_hasCompactSupport hφc.mul_right
  have hiSpace' (e : OrdinaryST n) : Integrable (fun z=>ordinarySecond e φ z*v z) :=
    ((ordinarySecond_continuous e hφ).mul hv.continuous).integrable_of_hasCompactSupport
      ((ordinaryPartial_compact (ordinaryPartial_compact hφc e) e).mul_right)
  have ht : Integrable (fun z=>φ z*ordinaryPartial (physTimeDir n) v z) :=
    (hφ.continuous.mul (ordinaryPartial_continuous _ (hv.of_le (by norm_num)))).integrable_of_hasCompactSupport hφc.mul_right
  have ht' : Integrable (fun z=>ordinaryPartial (physTimeDir n) φ z*v z) :=
    ((ordinaryPartial_continuous _ (hφ.of_le (by norm_num))).mul hv.continuous).integrable_of_hasCompactSupport
      ((ordinaryPartial_compact hφc _).mul_right)
  simp_rw [physDefect,physAdjoint,physLap,mul_sub,mul_add,Finset.mul_sum,mul_comm (v _)]
  rw [integral_sub (integrable_finsetSum _ (fun i _=>hiSpace _)) ht,
    integral_add (integrable_finsetSum _ (fun i _=>hiSpace' _)) ht',
    integral_finsetSum _ (fun i _=>hiSpace _),integral_finsetSum _ (fun i _=>hiSpace' _)]
  rw [actual_IBP_one (hφ.of_le (by norm_num)) hφc (hv.of_le (by norm_num)) (physTimeDir n),sub_neg_eq_add]
  congr 1
  exact Finset.sum_congr rfl (fun i _=>actual_IBP_two hφ hφc hv _)

theorem actual_phys_chain {n : ℕ} {v : OrdinaryST n→ℝ} (hv : ContDiff ℝ 2 v)
    {F F1 F2 : ℝ→ℝ} (hF1 : ∀ z,HasDerivAt F (F1 (v z)) (v z))
    (hF2 : ∀ z,HasDerivAt F1 (F2 (v z)) (v z))
    (hComp : ContDiff ℝ 2 (F∘v)) (z : OrdinaryST n) :
    physDefect (F∘v) z=F1 (v z)*physDefect v z+F2 (v z)*physGradientSq v z := by
  unfold physDefect physLap physGradientSq
  simp_rw [ordinarySecond_chain hv hF1 hF2,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [ordinaryPartial_chain (hv.differentiable (by norm_num) z) (hF1 z)]
  ring

end Caloric.Actual
