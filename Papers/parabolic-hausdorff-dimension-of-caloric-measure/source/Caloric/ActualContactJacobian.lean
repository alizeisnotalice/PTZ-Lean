import Caloric.ActualSpatialHessian
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! The literal differential and determinant of P_a from the physical
C² graph. All spatial, time and mixed entries come from actual
derivatives. Draft. -/
noncomputable section
open scoped Topology InnerProductSpace BigOperators
namespace Caloric.Actual
open Set Filter Real Matrix ContinuousLinearMap

def contactSpatialDerivative {n : ℕ} (v : OrdinaryST n→ℝ) (a : ℝ) (z : OrdinaryST n) :
    OrdinaryST n→L[ℝ] Spatial n :=
  ContinuousLinearMap.fst ℝ (Spatial n) ℝ-a⁻¹ • fullGradientDerivative v z

def contactTimeDerivative {n : ℕ} (v : OrdinaryST n→ℝ) (a : ℝ) (z : OrdinaryST n) :
    OrdinaryST n→L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ (Spatial n) ℝ+a⁻¹ • fderiv ℝ v z-
    (a^2)⁻¹ • (innerSL ℝ (spatialGradient v z)).comp (fullGradientDerivative v z)

theorem contactMap_hasFDerivAt {n : ℕ} {v : OrdinaryST n→ℝ}
    (hv : ContDiff ℝ 2 v) (a : ℝ) (z : OrdinaryST n) :
    HasFDerivAt (contactMap v a)
      ((contactSpatialDerivative v a z).prod (contactTimeDerivative v a z)) z := by
  have hg := ((smooth_spatialGradient hv).differentiable (by norm_num) z).hasFDerivAt
  have hV := (hv.differentiable (by norm_num) z).hasFDerivAt
  have h1 := (hasFDerivAt_fst (𝕜:=ℝ) (p:=z)).sub (hg.const_smul a⁻¹)
  have h2 := ((hasFDerivAt_snd (𝕜:=ℝ) (p:=z)).add
    (hV.const_mul a⁻¹)).sub (hg.norm_sq.const_mul ((2*a^2)⁻¹))
  convert h1.prodMk h2 using 1
  · ext w <;> simp [contactMap,div_eq_mul_inv,mul_comm]
  · apply ContinuousLinearMap.ext
    intro w
    apply Prod.ext
    · simp [contactSpatialDerivative,fullGradientDerivative]
    · simp [contactTimeDerivative,fullGradientDerivative]
      by_cases ha : a=0
      · simp [ha]
      · field_simp [ha]

theorem fderiv_spaceTime_split {n : ℕ} {v : OrdinaryST n→ℝ} {z : OrdinaryST n}
    (hv : DifferentiableAt ℝ v z) (w : OrdinaryST n) :
    fderiv ℝ v z w=
      ⟪spatialGradient v z,w.1⟫_ℝ+timeDerivative v z*w.2 := by
  have hw : spaceIn n w.1+timeIn n w.2=w := by simp
  conv_lhs => rw [←hw,map_add]
  rw [←gradientRestriction_inner (fderiv ℝ v z) w.1,
    ←spatialGradient_eq_restriction hv]
  have ht : timeIn n w.2=w.2 • timeIn n 1 := by simp
  rw [ht,map_smul]
  simp [timeDerivative,mul_comm]

theorem contactTimeDerivative_factor {n : ℕ} {v : OrdinaryST n→ℝ}
    {a : ℝ} (ha : a≠0) {z : OrdinaryST n} (hv : DifferentiableAt ℝ v z)
    (w : OrdinaryST n) :
    contactTimeDerivative v a z w=
      (1+timeDerivative v z/a)*w.2+
        ⟪spatialGradient v z,contactSpatialDerivative v a z w⟫_ℝ/a := by
  unfold contactTimeDerivative contactSpatialDerivative
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    smul_eq_mul,
    innerSL_apply_apply,inner_sub_right,real_inner_smul_right]
  change w.2+a⁻¹*fderiv ℝ v z w-(a^2)⁻¹*⟪spatialGradient v z,fullGradientDerivative v z w⟫_ℝ=_
  rw [fderiv_spaceTime_split hv]
  change _=(1+timeDerivative v z/a)*w.2+
    (⟪spatialGradient v z,w.1⟫_ℝ-a⁻¹*⟪spatialGradient v z,fullGradientDerivative v z w⟫_ℝ)/a
  field_simp [ha]
  ring

def contactRow {n : ℕ} (v : OrdinaryST n→ℝ) (z : OrdinaryST n) :
    Matrix (Fin 1) (Fin n) ℝ :=
  fun _ j=>spatialGradient v z j

def contactMixedColumn {n : ℕ} (v : OrdinaryST n→ℝ) (z : OrdinaryST n) :
    Matrix (Fin n) (Fin 1) ℝ :=
  fun i _=>mixedGradient v z i

abbrev stBasis (n : ℕ) :=
  (spaceBasis n).toBasis.prod (Module.Basis.singleton (Fin 1) ℝ)

theorem spatialBasis_coord {n : ℕ} (w : Spatial n) (i : Fin n) :
    (spaceBasis n).toBasis.repr w i=w i := by
  rw [OrthonormalBasis.coe_toBasis_repr_apply]
  exact EuclideanSpace.basisFun_repr (Fin n) ℝ w i

theorem contactSpatial_left_coord {n : ℕ} (v : OrdinaryST n→ℝ)
    (a : ℝ) (z : OrdinaryST n) (i j : Fin n) :
    contactSpatialDerivative v a z (spaceIn n (spaceBasis n j)) i=
      contactSpatialBlock v a z i j := by
  unfold contactSpatialDerivative contactSpatialBlock
  rw [Matrix.sub_apply,Matrix.smul_apply,HessianMatrix_apply,EuclideanSpace.inner_basisFun_real]
  simp [spatialHessian,spaceBasis,EuclideanSpace.basisFun_apply,Matrix.one_apply,
    PiLp.single_apply,eq_comm]

theorem contactSpatial_right_coord {n : ℕ} (v : OrdinaryST n→ℝ)
    (a : ℝ) (z : OrdinaryST n) (i : Fin n) (j : Fin 1) :
    contactSpatialDerivative v a z (timeIn n 1) i=
      ((-a⁻¹) • contactMixedColumn v z) i j := by
  rw [Matrix.smul_apply]
  unfold contactSpatialDerivative contactMixedColumn mixedGradient
  simp

/-- Row multiplication is exactly the actual spatial scalar product. -/
theorem contactRow_dot {n : ℕ} (v : OrdinaryST n→ℝ) (a : ℝ) (z : OrdinaryST n)
    (w : Spatial n) (i : Fin 1) :
    (∑ j, (a⁻¹ • contactRow v z) i j * w j)=⟪spatialGradient v z,w⟫_ℝ/a := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Matrix.smul_apply]
  unfold contactRow
  simp
  ring

theorem contactMap_actual_matrix {n : ℕ} {v : OrdinaryST n→ℝ} (hv : ContDiff ℝ 2 v)
    {a : ℝ} (ha : a≠0) (z : OrdinaryST n) :
    LinearMap.toMatrix (stBasis n) (stBasis n) (fderiv ℝ (contactMap v a) z).toLinearMap=
      Matrix.fromBlocks (contactSpatialBlock v a z)
        ((-a⁻¹) • contactMixedColumn v z)
        ((a⁻¹ • contactRow v z)*contactSpatialBlock v a z)
        ((a⁻¹ • contactRow v z)*((-a⁻¹) • contactMixedColumn v z)+
          Matrix.diagonal (fun _=>1+timeDerivative v z/a)) := by
  have hV := hv.differentiable (by norm_num) z
  rw [(contactMap_hasFDerivAt hv a z).fderiv]
  ext i j
  cases i <;> cases j
  · simp only [LinearMap.toMatrix_apply,stBasis,Module.Basis.prod_apply,
      Sum.elim_inl,Function.comp_apply,LinearMap.inl_apply,
      Module.Basis.prod_repr_inl,ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.prod_apply,Matrix.fromBlocks_apply₁₁]
    rw [spatialBasis_coord]
    exact contactSpatial_left_coord v a z _ _
  · simp only [LinearMap.toMatrix_apply,stBasis,Module.Basis.prod_apply,
      Sum.elim_inr,Function.comp_apply,LinearMap.inr_apply,Module.Basis.singleton_apply,
      Module.Basis.prod_repr_inl,ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.prod_apply,Matrix.fromBlocks_apply₁₂]
    rw [spatialBasis_coord]
    exact contactSpatial_right_coord v a z _ _
  · simp only [LinearMap.toMatrix_apply,stBasis,Module.Basis.prod_apply,
      Sum.elim_inl,Function.comp_apply,LinearMap.inl_apply,
      Module.Basis.prod_repr_inr,Module.Basis.singleton_repr,ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.prod_apply,Matrix.fromBlocks_apply₂₁]
    rw [contactTimeDerivative_factor ha hV,Matrix.mul_apply]
    simp only [mul_zero,zero_add]
    rename_i ii jj
    change ⟪spatialGradient v z,contactSpatialDerivative v a z (spaceIn n (spaceBasis n jj))⟫_ℝ/a=
      ∑ j,(a⁻¹ • contactRow v z) ii j*contactSpatialBlock v a z j jj
    rw [←contactRow_dot v a z (contactSpatialDerivative v a z (spaceIn n (spaceBasis n jj))) ii]
    apply Finset.sum_congr rfl
    intro k hk
    rw [contactSpatial_left_coord]
  · rename_i i j
    have hj : j=i := Subsingleton.elim _ _
    subst j
    simp only [LinearMap.toMatrix_apply,stBasis,Module.Basis.prod_apply,
      Sum.elim_inr,Function.comp_apply,LinearMap.inr_apply,Module.Basis.singleton_apply,
      Module.Basis.prod_repr_inr,Module.Basis.singleton_repr,ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.prod_apply,Matrix.fromBlocks_apply₂₂]
    rw [contactTimeDerivative_factor ha hV,Matrix.add_apply,Matrix.mul_apply]
    simp only [mul_one]
    rw [Matrix.diagonal_apply_eq]
    change 1+timeDerivative v z/a+⟪spatialGradient v z,contactSpatialDerivative v a z (timeIn n 1)⟫_ℝ/a=
      (∑ j,(a⁻¹ • contactRow v z) i j*((-a⁻¹) • contactMixedColumn v z) j i)+(1+timeDerivative v z/a)
    rw [←contactRow_dot v a z (contactSpatialDerivative v a z (timeIn n 1)) i]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [contactSpatial_right_coord]

def contactJacobian {n : ℕ} (v : OrdinaryST n→ℝ) (a : ℝ) (z : OrdinaryST n) :=
  LinearMap.det (fderiv ℝ (contactMap v a) z).toLinearMap

def heatDefect {n : ℕ} (v : OrdinaryST n→ℝ) (z : OrdinaryST n) :=
  (HessianMatrix v z).trace-timeDerivative v z

theorem actual_contactJacobian_eq {n : ℕ} {v : OrdinaryST n→ℝ} (hv : ContDiff ℝ 2 v)
    {a : ℝ} (ha : a≠0) (z : OrdinaryST n) :
    contactJacobian v a z=(1+timeDerivative v z/a)*(contactSpatialBlock v a z).det := by
  unfold contactJacobian
  rw [←LinearMap.det_toMatrix (stBasis n),contactMap_actual_matrix hv ha]
  exact Caloric.contact_block_jacobian _ _ _ _

theorem contact_trace_heatDefect {n : ℕ} (v : OrdinaryST n→ℝ) {a : ℝ}
    (ha : a≠0) (z : OrdinaryST n) :
    1+timeDerivative v z/a+(contactSpatialBlock v a z).trace=(n:ℝ)+1-heatDefect v z/a := by
  unfold contactSpatialBlock heatDefect
  rw [Matrix.trace_sub,Matrix.trace_one,Matrix.trace_smul]
  simp
  field_simp [ha]
  ring

/-- Actual contact determinant inequality from Lemma 3. -/
theorem actual_contactJacobian_bounds {n : ℕ} {v : OrdinaryST n→ℝ} (hv : ContDiff ℝ 2 v)
    {a : ℝ} (ha : 0<a) (z : OrdinaryST n)
    (hH : ∀e : Spatial n,⟪spatialHessian v z e,e⟫_ℝ≤a*‖e‖^2)
    (ht : -a≤timeDerivative v z) :
    0≤contactJacobian v a z ∧
    contactJacobian v a z≤(1-heatDefect v z/((n+1:ℕ):ℝ)/a)^(n+1) ∧
    (1-heatDefect v z/((n+1:ℕ):ℝ)/a)^(n+1)≤exp (-heatDefect v z/a) := by
  rw [actual_contactJacobian_eq hv ha.ne']
  apply contact_psd_product_bound
  · exact contactSpatialBlock_posSemidef ha hv z hH
  · exact (by
      have H : -1≤timeDerivative v z/a := (le_div_iff₀ ha).2 (by simpa using ht)
      linarith)
  · exact ha
  · exact contact_trace_heatDefect v ha.ne' z

end Caloric.Actual
