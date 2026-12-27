import Caloric.ActualHeatFundamental
import Caloric.ActualSourceFubini
import Caloric.ActualMollifierBand

/-! Actual inhomogeneous Green distribution on the positive-time
half-space. The translated fundamental identity is integrated
against the genuine first-exit measure. Draft. -/
noncomputable section
open scoped Topology InnerProductSpace BigOperators MeasureTheory ENNReal NNReal
namespace Caloric.Actual
open Set Filter Real MeasureTheory

theorem ordinaryPartial_translate {n : ℕ} {φ : OrdinaryST n→ℝ}
    (hφ : ContDiff ℝ 1 φ) (a z e : OrdinaryST n) :
    ordinaryPartial e (fun w=>φ (a+w)) z=ordinaryPartial e φ (a+z) := by
  have hg : ContDiff ℝ 1 (fun w=>φ (a+w)) :=
    hφ.comp (contDiff_const.add contDiff_id)
  rw [ordinaryPartial_line_eq (hg.differentiable (by norm_num) z),
    ordinaryPartial_line_eq (hφ.differentiable (by norm_num) (a+z))]
  congr 1
  funext t
  rw [add_assoc]

theorem ordinarySecond_translate {n : ℕ} {φ : OrdinaryST n→ℝ}
    (hφ : ContDiff ℝ 2 φ) (a z e : OrdinaryST n) :
    ordinarySecond e (fun w=>φ (a+w)) z=ordinarySecond e φ (a+z) := by
  unfold ordinarySecond
  rw [funext (fun w=>ordinaryPartial_translate (hφ.of_le (by norm_num)) a w e),
    ordinaryPartial_translate (ordinaryPartial_contDiff e hφ)]

theorem physAdjoint_translate {n : ℕ} {φ : OrdinaryST n→ℝ}
    (hφ : ContDiff ℝ 2 φ) (a z : OrdinaryST n) :
    physAdjoint (fun w=>φ (a+w)) z=physAdjoint φ (a+z) := by
  unfold physAdjoint physLap
  simp_rw [ordinarySecond_translate hφ,ordinaryPartial_translate (hφ.of_le (by norm_num))]

theorem actual_heat_fundamental_shift {n : ℕ} {φ : OrdinaryST n→ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (a : OrdinaryST n) :
    (∫ z,shiftedPhysicalHeat a z*physAdjoint φ z)=-φ a := by
  letI : (volume : Measure (OrdinaryST n)).IsAddHaarMeasure := by
    change ((volume : Measure (Spatial n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  let ψ (z : OrdinaryST n) := φ (a+z)
  have hψ : ContDiff ℝ 2 ψ := hφ.comp (contDiff_const.add contDiff_id)
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph (Homeomorph.addLeft a)
  let f (z : OrdinaryST n) := shiftedPhysicalHeat a z*physAdjoint φ z
  have htr := integral_add_left_eq_self a (μ:=(volume : Measure (OrdinaryST n))) (f:=f)
  change (∫ z,f z)=-φ a
  rw [←htr]
  have he : (fun z=>f (a+z))=(fun z=>physicalKernel z*physAdjoint ψ z) := by
    funext z
    have hsub : (a+z)-a=z := by abel
    have hK : shiftedPhysicalHeat a (a+z)=physicalKernel z := by
      unfold shiftedPhysicalHeat physicalKernel
      rw [show (a+z).1-a.1=z.1 by change a.1+z.1-a.1=z.1;abel,
        show (a+z).2-a.2=z.2 by change a.2+z.2-a.2=z.2;ring]
    unfold f
    rw [hK,show physAdjoint ψ z=physAdjoint φ (a+z) from physAdjoint_translate hφ a z]
  rw [he,actual_heat_fundamental hψ hψc]
  simp [ψ]

theorem ordinaryPartial_zero_off_tsupport {n : ℕ} {φ : OrdinaryST n→ℝ} {z : OrdinaryST n}
    (hz : z∉tsupport φ) (e : OrdinaryST n) :
    ordinaryPartial e φ z=0 := by
  unfold ordinaryPartial
  rw [fderiv_of_notMem_tsupport ℝ hz,ContinuousLinearMap.zero_apply]

theorem ordinarySecond_zero_off_tsupport {n : ℕ} {φ : OrdinaryST n→ℝ} {z : OrdinaryST n}
    (hz : z∉tsupport φ) (e : OrdinaryST n) :
    ordinarySecond e φ z=0 := by
  have hz' : z∉tsupport (ordinaryPartial e φ) :=
    fun h=>hz (tsupport_fderiv_apply_subset ℝ e h)
  exact ordinaryPartial_zero_off_tsupport hz' e

theorem physAdjoint_zero_off_tsupport {n : ℕ} {φ : OrdinaryST n→ℝ} {z : OrdinaryST n}
    (hz : z∉tsupport φ) : physAdjoint φ z=0 := by
  unfold physAdjoint physLap
  simp_rw [ordinarySecond_zero_off_tsupport hz,ordinaryPartial_zero_off_tsupport hz,
    Finset.sum_const_zero,zero_add]

/-- Literal (Δ−∂t)G=μ, on all actual compactly supported C² tests
inside positive time. The arbitrary source dimension is irrelevant
in this identity, which holds for every actual open domain. -/
theorem actual_G_distributional {n : ℕ}
    {P : Measure (SpatialPath n)} (hP : WienerLaw P) {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hΩC : Ωᶜ.Nonempty) (hz : originST n∈Ω)
    {φ : OrdinaryST n→ℝ} (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ)
    (hφTime : ∀ z∈tsupport φ,0<z.2) :
    let μ := elapsedExitMeasure P .forward Ω (originST n)
    (∫ z,ordinaryGreen μ z*physAdjoint φ z)=∫ y,φ (paraValue y) ∂μ := by
  let μ := elapsedExitMeasure P .forward Ω (originST n)
  let q := physAdjoint φ
  have hq := physAdjoint_continuous hφ
  have hqc := physAdjoint_compact hφc
  have hqt : ∀ z : OrdinaryST n,z.2≤0 → q z=0 := by
    intro z ht
    exact physAdjoint_zero_off_tsupport (fun h=>ht.not_gt (hφTime z h))
  have he : (fun z=>ordinaryGreen μ z*physAdjoint φ z)=
    (fun z=>actualG μ (paraMake z)*physAdjoint φ z) := by
    funext z
    by_cases ht:0<z.2
    · simp [ordinaryGreen,ht]
    · simp [ordinaryGreen,ht,show physAdjoint φ z=0 from hqt z (le_of_not_gt ht)]
  have H := actual_G_test_subtraction hP hΩ hΩC hz hq hqc hqt
  have hφ0 : φ 0=0 := by
    by_contra hn
    have h:=hφTime 0 (subset_tsupport _ hn)
    exact (lt_irrefl (0:ℝ) h)
  change (∫ z,ordinaryGreen μ z*physAdjoint φ z)=_
  rw [he,H.2,actual_heat_fundamental_shift hφ hφc (0,0),show ((0,0):OrdinaryST n)=0 from rfl,hφ0,neg_zero]
  have hi : (fun y : SpaceTime n=>∫ z,shiftedPhysicalHeat (paraValue y) z*physAdjoint φ z)=
    (fun y=>-φ (paraValue y)) := funext fun y=>actual_heat_fundamental_shift hφ hφc _
  rw [hi,integral_neg,zero_sub,neg_neg]

end Caloric.Actual
