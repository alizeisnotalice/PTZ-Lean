import Caloric.ActualContactDerivatives
import Caloric.ActualMatrixContact
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Dual

/-! True physical jets computed from one C² graph on Euclidean
space–time. No independent Hessian or gradient data is introduced.
Draft. -/
noncomputable section
open scoped Topology InnerProductSpace BigOperators
namespace Caloric.Actual
open Set Filter Real Matrix ContinuousLinearMap

abbrev spaceIn (n : ℕ) : Spatial n→L[ℝ] OrdinaryST n :=
  ContinuousLinearMap.inl ℝ (Spatial n) ℝ

abbrev timeIn (n : ℕ) : ℝ→L[ℝ] OrdinaryST n :=
  ContinuousLinearMap.inr ℝ (Spatial n) ℝ

def timeDerivative {n : ℕ} (v : OrdinaryST n→ℝ) (z : OrdinaryST n) :=
  fderiv ℝ v z (timeIn n 1)

def gradientRestriction (n : ℕ) :
    (OrdinaryST n→L[ℝ] ℝ)→L[ℝ] Spatial n :=
  (InnerProductSpace.toDual ℝ (Spatial n)).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ (Spatial n) (OrdinaryST n) ℝ).flip (spaceIn n))

theorem gradientRestriction_inner {n : ℕ} (L : OrdinaryST n→L[ℝ] ℝ) (e : Spatial n) :
    ⟪gradientRestriction n L,e⟫_ℝ=L (spaceIn n e) := by
  change ⟪(InnerProductSpace.toDual ℝ (Spatial n)).symm (L.comp (spaceIn n)),e⟫_ℝ=_
  exact InnerProductSpace.toDual_symm_apply

theorem spatialGradient_eq_restriction {n : ℕ} {v : OrdinaryST n→ℝ}
    {z : OrdinaryST n} (h : DifferentiableAt ℝ v z) :
    spatialGradient v z=gradientRestriction n (fderiv ℝ v z) := by
  let j : Spatial n→OrdinaryST n := fun x=>(x,z.2)
  have hj : HasFDerivAt j (spaceIn n) z.1 := by
    exact (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
  have hv : HasFDerivAt (fun x=>v (x,z.2)) ((fderiv ℝ v z).comp (spaceIn n)) z.1 := by
    exact h.hasFDerivAt.comp z.1 hj
  unfold spatialGradient gradient
  rw [hv.fderiv]
  rfl

theorem timeDerivative_eq_deriv {n : ℕ} {v : OrdinaryST n→ℝ}
    {z : OrdinaryST n} (h : DifferentiableAt ℝ v z) :
    timeDerivative v z=deriv (fun t=>v (z.1,t)) z.2 := by
  let j : ℝ→OrdinaryST n := fun t=>(z.1,t)
  have hj : HasFDerivAt j (timeIn n) z.2 := by
    exact (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  have hv : HasFDerivAt (fun t=>v (z.1,t)) ((fderiv ℝ v z).comp (timeIn n)) z.2 := by
    exact h.hasFDerivAt.comp z.2 hj
  rw [hv.hasDerivAt.deriv]
  rfl

def fullGradientDerivative {n : ℕ} (v : OrdinaryST n→ℝ) (z : OrdinaryST n) :
    OrdinaryST n→L[ℝ] Spatial n :=
  fderiv ℝ (spatialGradient v) z

def spatialHessian {n : ℕ} (v : OrdinaryST n→ℝ) (z : OrdinaryST n) :
    Spatial n→L[ℝ] Spatial n :=
  (fullGradientDerivative v z).comp (spaceIn n)

def mixedGradient {n : ℕ} (v : OrdinaryST n→ℝ) (z : OrdinaryST n) : Spatial n :=
  fullGradientDerivative v z (timeIn n 1)

theorem fderiv_smooth_two {n : ℕ} {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) : ContDiff ℝ 1 (fderiv ℝ v) :=
  hv.fderiv_right (by norm_num)

theorem smooth_spatialGradient {n : ℕ} {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) : ContDiff ℝ 1 (spatialGradient v) := by
  have he : spatialGradient v=gradientRestriction n ∘ fderiv ℝ v := by
    funext z
    exact spatialGradient_eq_restriction (hv.differentiable (by norm_num) z)
  rw [he]
  exact (gradientRestriction n).contDiff.comp (fderiv_smooth_two hv)

theorem fullGradientDerivative_eq {n : ℕ} {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) (z : OrdinaryST n) :
    fullGradientDerivative v z=(gradientRestriction n).comp (fderiv ℝ (fderiv ℝ v) z) := by
  have h := (fderiv_smooth_two hv).differentiable (by norm_num) z
  have hg := (gradientRestriction n).hasFDerivAt.comp z h.hasFDerivAt
  have he : spatialGradient v=gradientRestriction n ∘ fderiv ℝ v := by
    funext w
    exact spatialGradient_eq_restriction (hv.differentiable (by norm_num) w)
  unfold fullGradientDerivative
  rw [he]
  exact hg.fderiv

theorem spatialHessian_inner {n : ℕ} {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) (z : OrdinaryST n) (e u : Spatial n) :
    ⟪spatialHessian v z e,u⟫_ℝ=fderiv ℝ (fderiv ℝ v) z (spaceIn n e) (spaceIn n u) := by
  unfold spatialHessian
  rw [ContinuousLinearMap.comp_apply,fullGradientDerivative_eq hv]
  exact gradientRestriction_inner _ _

theorem spatialHessian_symmetric {n : ℕ} {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) (z : OrdinaryST n) (e u : Spatial n) :
    ⟪spatialHessian v z e,u⟫_ℝ=⟪spatialHessian v z u,e⟫_ℝ := by
  rw [spatialHessian_inner hv,spatialHessian_inner hv]
  exact hv.contDiffAt.isSymmSndFDerivAt (by simp) _ _

/-- The line's literal derivatives agree with the quadratic form of
the actual spatial Hessian on the same physical graph. -/
theorem directionalSecond_eq_hessian {n : ℕ} {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) (z : OrdinaryST n) (e : Spatial n) :
    directionalSecond v z e=⟪spatialHessian v z e,e⟫_ℝ := by
  let j : ℝ→OrdinaryST n := fun r=>(z.1+r • e,z.2)
  let E : ℝ→L[ℝ] OrdinaryST n := (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) (spaceIn n e))
  have hj (r : ℝ) : HasFDerivAt j E r := by
    have hh := (E.hasFDerivAt (x:=r)).const_add z
    convert hh using 1
    funext t
    apply Prod.ext <;> simp [j,E]
  have hderiv (r : ℝ) :
      deriv (fun t : ℝ=>v (z.1+t • e,z.2)) r=fderiv ℝ v (j r) (spaceIn n e) := by
    have hh := (hv.differentiable (by norm_num) (j r)).hasFDerivAt.comp r (hj r)
    change deriv (v∘j) r=_
    rw [hh.hasDerivAt.deriv]
    simp [E]
  have hj0 : j 0=z := by simp [j]
  have hf := ((fderiv_smooth_two hv).differentiable (by norm_num) (j 0)).hasFDerivAt.comp 0 (hj 0)
  have h := hf.clm_apply (hasFDerivAt_const (spaceIn n e) (0:ℝ))
  unfold directionalSecond
  rw [funext hderiv]
  change deriv (fun y=>(fderiv ℝ v∘j) y (spaceIn n e)) 0=_
  rw [h.hasDerivAt.deriv,spatialHessian_inner hv,hj0]
  simp [E]

/-- First-contact constraint for the literal Hessian, not a chosen
matrix with an assumed spectral cap. -/
theorem firstContact_hessian_le {n : ℕ} {v : OrdinaryST n→ℝ}
    {a t0 b : ℝ} (ha : 0<a) {y : Spatial n} {z : OrdinaryST n}
    (h : FirstContact v a t0 y b z) (hv : ContDiff ℝ 2 v) (e : Spatial n) :
    ⟪spatialHessian v z e,e⟫_ℝ≤a*‖e‖^2 := by
  rw [←directionalSecond_eq_hessian hv]
  have hf : ContDiff ℝ 2 (fun u : ℝ=>v (z.1+u • e,z.2)) := by
    exact hv.comp (by fun_prop)
  apply firstContact_directionalSecond_le ha h e
  · exact hf.differentiable (by norm_num)
  · exact hf.differentiable_deriv_two 0

abbrev spaceBasis (n : ℕ) := EuclideanSpace.basisFun (Fin n) ℝ

/-- The matrix is the actual Hessian in Euclidean coordinate basis. -/
def HessianMatrix {n : ℕ} (v : OrdinaryST n→ℝ) (z : OrdinaryST n) :
    Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toMatrix (spaceBasis n).toBasis (spaceBasis n).toBasis
    (spatialHessian v z).toLinearMap

theorem HessianMatrix_apply {n : ℕ} (v : OrdinaryST n→ℝ) (z : OrdinaryST n) (i j : Fin n) :
    HessianMatrix v z i j=⟪spatialHessian v z (spaceBasis n j),spaceBasis n i⟫_ℝ := by
  rw [HessianMatrix,LinearMap.toMatrix_apply]
  rw [show (spaceBasis n).toBasis j=spaceBasis n j from rfl,
    EuclideanSpace.inner_basisFun_real,OrthonormalBasis.coe_toBasis_repr_apply]
  rfl

theorem HessianMatrix_transpose {n : ℕ} {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) (z : OrdinaryST n) :
    (HessianMatrix v z).transpose=HessianMatrix v z := by
  ext i j
  rw [Matrix.transpose_apply,HessianMatrix_apply,HessianMatrix_apply]
  exact spatialHessian_symmetric hv _ _ _

def contactSpatialBlock {n : ℕ} (v : OrdinaryST n→ℝ) (a : ℝ) (z : OrdinaryST n) :=
  (1:Matrix (Fin n) (Fin n) ℝ)-a⁻¹ • HessianMatrix v z

theorem contactSpatialBlock_posSemidef {n : ℕ} {v : OrdinaryST n→ℝ}
    {a : ℝ} (ha : 0<a) (hv : ContDiff ℝ 2 v) (z : OrdinaryST n)
    (h : ∀ e : Spatial n,⟪spatialHessian v z e,e⟫_ℝ≤a*‖e‖^2) :
    (contactSpatialBlock v a z).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · unfold contactSpatialBlock Matrix.IsHermitian
    change ((1:Matrix (Fin n) (Fin n) ℝ)-a⁻¹ • HessianMatrix v z)ᴴ=_
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_smul]
    simp [Matrix.conjTranspose,HessianMatrix_transpose hv]
    congr 1
  · intro x
    let u : Spatial n := (spaceBasis n).toBasis.equivFun.symm x
    let A := (spatialHessian v z).toLinearMap
    have hx : (⇑((spaceBasis n).toBasis.repr u))=x := by
      change (spaceBasis n).toBasis.equivFun u=x
      exact LinearEquiv.apply_symm_apply _ _
    have hAx : HessianMatrix v z *ᵥ x=⇑((spaceBasis n).toBasis.repr (A u)) := by
      unfold HessianMatrix
      rw [←hx,LinearMap.toMatrix_mulVec_repr]
    have hI : (1:Matrix (Fin n) (Fin n) ℝ) *ᵥ x=x := Matrix.one_mulVec x
    have hr (w : Spatial n) : (⇑((spaceBasis n).toBasis.repr w))=WithLp.ofLp w := by
      funext i
      rw [OrthonormalBasis.coe_toBasis_repr_apply]
      exact EuclideanSpace.basisFun_repr (Fin n) ℝ w i
    have hform : star x ⬝ᵥ (HessianMatrix v z *ᵥ x)=⟪spatialHessian v z u,u⟫_ℝ := by
      rw [hAx,←hx,hr,hr,EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct,A,mul_comm]
    have hnorm : star x ⬝ᵥ x=‖u‖^2 := by
      rw [←hx,hr,←real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct,mul_comm]
    unfold contactSpatialBlock
    rw [Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,hI,hform,hnorm]
    have hb := h u
    have hinv : 0≤a⁻¹ := inv_nonneg.mpr ha.le
    have hh := mul_le_mul_of_nonneg_left hb hinv
    rw [←mul_assoc,inv_mul_cancel₀ ha.ne',one_mul] at hh
    change 0≤‖u‖^2-a⁻¹*⟪spatialHessian v z u,u⟫_ℝ
    linarith

end Caloric.Actual
