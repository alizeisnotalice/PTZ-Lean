import Caloric.ActualHeatDistribution

/-! From the genuine Green distribution to the true smoothed PDE.
Derivatives are computed by actual locally integrable convolution
against the compact C∞ physical mollifier. Reflection changes the
adjoint time sign, while spatial second derivatives remain even.
Draft. -/
noncomputable section
open scoped Topology MeasureTheory ENNReal NNReal Convolution
namespace Caloric.Actual
open Set Filter Real MeasureTheory

def scalarPhysicalConvolution {n : ℕ} (v φ : OrdinaryST n→ℝ) (z : OrdinaryST n) :=
  ∫ y,v y*φ (z-y)

theorem scalarPhysicalConvolution_integrable {n : ℕ} {v φ : OrdinaryST n→ℝ}
    (hv : LocallyIntegrable v volume) (hφ : Continuous φ) (hφc : HasCompactSupport φ)
    (z : OrdinaryST n) :
    Integrable (fun y=>v y*φ (z-y)) :=
  hφc.convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hv hφ z

theorem ordinaryPartial_convolution {n : ℕ} {v φ : OrdinaryST n→ℝ}
    (hv : LocallyIntegrable v volume) (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (e z : OrdinaryST n) :
    ordinaryPartial e (scalarPhysicalConvolution v φ) z=
      scalarPhysicalConvolution v (ordinaryPartial e φ) z := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have h := hφc.hasFDerivAt_convolution_right L hv hφ z
  unfold ordinaryPartial scalarPhysicalConvolution
  change fderiv ℝ (v ⋆[L,volume] φ) z e=(v ⋆[L,volume] (fun a=>fderiv ℝ φ a e)) z
  rw [h.fderiv]
  exact convolution_precompR_apply L hv (hφc.fderiv ℝ)
    (hφ.continuous_fderiv (by norm_num)) z e

theorem ordinarySecond_convolution {n : ℕ} {v φ : OrdinaryST n→ℝ}
    (hv : LocallyIntegrable v volume) (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (e z : OrdinaryST n) :
    ordinarySecond e (scalarPhysicalConvolution v φ) z=
      scalarPhysicalConvolution v (ordinarySecond e φ) z := by
  unfold ordinarySecond
  rw [funext (ordinaryPartial_convolution hv (hφ.of_le (by norm_num)) hφc e)]
  exact ordinaryPartial_convolution hv (ordinaryPartial_contDiff e hφ)
    (ordinaryPartial_compact hφc e) e z

theorem physDefect_convolution {n : ℕ} {v φ : OrdinaryST n→ℝ}
    (hv : LocallyIntegrable v volume) (hφ : ContDiff ℝ 2 φ)
    (hφc : HasCompactSupport φ) (z : OrdinaryST n) :
    physDefect (scalarPhysicalConvolution v φ) z=
      scalarPhysicalConvolution v (physDefect φ) z := by
  unfold physDefect physLap
  simp_rw [ordinarySecond_convolution hv hφ hφc,
    ordinaryPartial_convolution hv (hφ.of_le (by norm_num)) hφc]
  unfold scalarPhysicalConvolution
  have hI (e : OrdinaryST n) : Integrable (fun y=>v y*ordinarySecond e φ (z-y)) :=
    scalarPhysicalConvolution_integrable hv (ordinarySecond_continuous e hφ)
      (ordinaryPartial_compact (ordinaryPartial_compact hφc e) e) z
  have ht : Integrable (fun y=>v y*ordinaryPartial (physTimeDir n) φ (z-y)) :=
    scalarPhysicalConvolution_integrable hv (ordinaryPartial_continuous _ (hφ.of_le (by norm_num)))
      (ordinaryPartial_compact hφc _) z
  rw [←integral_finsetSum _ (fun i _=>hI _),
    ←integral_sub (integrable_finsetSum _ (fun i _=>hI _)) ht]
  apply integral_congr_ae
  exact ae_of_all _ (fun y=>by
    change (∑ i : Fin n,v y*ordinarySecond (physSpaceDir n i) φ (z-y))-v y*ordinaryPartial (physTimeDir n) φ (z-y)=_
    rw [←Finset.mul_sum,←mul_sub])

theorem ordinaryPartial_reflect {n : ℕ} {φ : OrdinaryST n→ℝ}
    (hφ : ContDiff ℝ 1 φ) (a y e : OrdinaryST n) :
    ordinaryPartial e (fun w=>φ (a-w)) y=-ordinaryPartial e φ (a-y) := by
  have h := (hφ.differentiable (by norm_num) (a-y)).hasFDerivAt.comp y
    ((hasFDerivAt_const a y).sub (hasFDerivAt_id y))
  unfold ordinaryPartial
  rw [show fderiv ℝ (fun w=>φ (a-w)) y=_
        from h.fderiv]
  simp

theorem ordinarySecond_reflect {n : ℕ} {φ : OrdinaryST n→ℝ}
    (hφ : ContDiff ℝ 2 φ) (a y e : OrdinaryST n) :
    ordinarySecond e (fun w=>φ (a-w)) y=ordinarySecond e φ (a-y) := by
  have hc : ContDiff ℝ 1 (fun w=>ordinaryPartial e φ (a-w)) :=
    (ordinaryPartial_contDiff e hφ).comp (contDiff_const.sub contDiff_id)
  have hd := (hc.differentiable (by norm_num) y).hasFDerivAt.neg
  unfold ordinarySecond
  rw [funext (fun z=>ordinaryPartial_reflect (hφ.of_le (by norm_num)) a z e)]
  change ordinaryPartial e (-(fun w=>ordinaryPartial e φ (a-w))) y=_
  unfold ordinaryPartial at hd ⊢
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.neg_apply]
  change -ordinaryPartial e (fun w=>ordinaryPartial e φ (a-w)) y=_
  rw [ordinaryPartial_reflect (ordinaryPartial_contDiff e hφ),neg_neg]
  rfl

theorem physAdjoint_reflect {n : ℕ} {φ : OrdinaryST n→ℝ}
    (hφ : ContDiff ℝ 2 φ) (a y : OrdinaryST n) :
    physAdjoint (fun w=>φ (a-w)) y=physDefect φ (a-y) := by
  unfold physAdjoint physDefect physLap
  simp_rw [ordinarySecond_reflect hφ,ordinaryPartial_reflect (hφ.of_le (by norm_num)),sub_eq_add_neg]

theorem ordinaryPartial_add_const {n : ℕ} {v : OrdinaryST n→ℝ} {z : OrdinaryST n}
    (hv : DifferentiableAt ℝ v z) (c : ℝ) (e : OrdinaryST n) :
    ordinaryPartial e (fun w=>v w+c) z=ordinaryPartial e v z := by
  unfold ordinaryPartial
  rw [(hv.hasFDerivAt.add_const c).fderiv]

theorem physDefect_add_const {n : ℕ} {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) (c : ℝ) (z : OrdinaryST n) :
    physDefect (fun w=>v w+c) z=physDefect v z := by
  unfold physDefect physLap ordinarySecond
  have he (e : OrdinaryST n) : ordinaryPartial e (fun w=>v w+c)=ordinaryPartial e v :=
    funext fun w=>ordinaryPartial_add_const (hv.differentiable (by norm_num) w) c e
  simp only [he]

theorem reflected_mollifier_positive_support {n : ℕ} {ε : ℝ} (hε : 0<ε)
    (z : OrdinaryST n) (ht : ε^2<z.2) :
    ∀ y∈tsupport (fun w=>actualMollifier n ε (z-w)),0<y.2 := by
  have hsub : Function.support (fun w=>actualMollifier n ε (z-w))⊆
      {y | z.2-ε^2≤(y:OrdinaryST n).2} := by
    intro y hy
    have h := (actualMollifier_support_radius hε hy).2
    change |z.2-y.2|<ε^2 at h
    change z.2-ε^2≤y.2
    linarith [(abs_lt.mp h).2]
  have hc : IsClosed {y : OrdinaryST n | z.2-ε^2≤y.2} :=
    isClosed_le continuous_const continuous_snd
  have hs : tsupport (fun w=>actualMollifier n ε (z-w))⊆
      {y | z.2-ε^2≤(y:OrdinaryST n).2} := closure_minimal hsub hc
  intro y hy
  have hh : z.2-ε^2≤y.2 := hs hy
  linarith

/-- Actual smoothed PDE wherever the entire parabolic mollifier
test lies at positive physical time. -/
theorem actual_mollified_heat_equation {n : ℕ}
    {P : Measure (SpatialPath n)} (hP : WienerLaw P) {Ω : Set (SpaceTime n)}
    (hΩ : IsOpen Ω) (hΩC : Ωᶜ.Nonempty) (hz : originST n∈Ω)
    {ε : ℝ} (hε : 0<ε) (z : OrdinaryST n) (ht : ε^2<z.2) :
    let μ:=elapsedExitMeasure P .forward Ω (originST n)
    physDefect (actualSmoothV μ ε) z=actualSmoothF μ ε z := by
  let μ := elapsedExitMeasure P .forward Ω (originST n)
  let φ := actualMollifier n ε
  let g := ordinaryGreen μ
  let v := scalarPhysicalConvolution g φ
  have hg := ordinaryGreen_locallyIntegrable hP hΩ hΩC hz
  have hφ : ContDiff ℝ 2 φ := (actualMollifier_contDiff n ε).of_le (by norm_num)
  have hφc := actualMollifier_compact (n:=n) hε
  have hv : ContDiff ℝ 2 v := hφc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hg hφ
  change physDefect (fun w=>v w+ε^4) z=_
  rw [physDefect_add_const hv,physDefect_convolution hg hφ hφc]
  let ψ (y : OrdinaryST n) := φ (z-y)
  have hψ : ContDiff ℝ 2 ψ := hφ.comp (contDiff_const.sub contDiff_id)
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph (Homeomorph.subLeft z)
  have hψT : ∀ y∈tsupport ψ,0<y.2 := reflected_mollifier_positive_support hε z ht
  have H := actual_G_distributional hP hΩ hΩC hz hψ hψc hψT
  unfold scalarPhysicalConvolution
  have he : (fun y=>physDefect φ (z-y))=physAdjoint ψ :=
    funext fun y=>(physAdjoint_reflect hφ z y).symm
  change (∫ y,g y*physDefect φ (z-y))=actualSmoothF μ ε z
  rw [show (fun y=>g y*physDefect φ (z-y))=(fun y=>g y*physAdjoint ψ y) from congrArg (fun k=>fun y=>g y*k y) he]
  exact H

end Caloric.Actual
