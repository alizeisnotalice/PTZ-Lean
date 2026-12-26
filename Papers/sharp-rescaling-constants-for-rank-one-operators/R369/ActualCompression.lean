import R369.ActualConstants
namespace R369.Actual
open MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000
variable {𝕜:Type*} [RCLike 𝕜] {ι:Type*} [Fintype ι]
variable {E F G H:Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Explicit norm-nonincreasing transports in both directions preserving
all actual tested coefficients. Constructed below using true orthogonal
projection and a genuine orthonormal basis. -/
structure FamilyBridge (f:ι→E) (g:ι→F) where
  toFun:E→F
  invFun:F→E
  to_norm:∀ x,‖toFun x‖≤‖x‖
  inv_norm:∀ y,‖invFun y‖≤‖y‖
  to_inner:∀ (i:ι) x,inner 𝕜 (g i) (toFun x)=inner 𝕜 (f i) x
  inv_inner:∀ (i:ι) y,inner 𝕜 (f i) (invFun y)=inner 𝕜 (g i) y

def bridgeSymm {f:ι→E} {g:ι→F} (B:FamilyBridge (𝕜:=𝕜) f g):FamilyBridge (𝕜:=𝕜) g f:=
  ⟨B.invFun,B.toFun,B.inv_norm,B.to_norm,B.inv_inner,B.to_inner⟩

def bridgeScale {f:ι→E} {g:ι→F} (B:FamilyBridge (𝕜:=𝕜) f g) (a:ι→𝕜):
    FamilyBridge (𝕜:=𝕜) (fun i=>a i • f i) (fun i=>a i • g i):=
  ⟨B.toFun,B.invFun,B.to_norm,B.inv_norm,fun i x=>by rw [inner_smul_left,inner_smul_left,B.to_inner],
    fun i y=>by rw [inner_smul_left,inner_smul_left,B.inv_inner]⟩

lemma bridgeBessel_le {f:ι→E} {g:ι→F} (B:FamilyBridge (𝕜:=𝕜) f g):
    besselBound (𝕜:=𝕜) f≤besselBound (𝕜:=𝕜) g:=by
  apply besselBound_le
  intro x hx
  have H:=besselSum_le_bound (𝕜:=𝕜) g ((B.to_norm x).trans hx)
  simpa only [besselSum,momentVector,B.to_inner] using H

lemma bridgeBessel {f:ι→E} {g:ι→F} (B:FamilyBridge (𝕜:=𝕜) f g):
    besselBound (𝕜:=𝕜) f=besselBound (𝕜:=𝕜) g:=
  le_antisymm (bridgeBessel_le B) (bridgeBessel_le (bridgeSymm B))

lemma bridgeUncond (m:ι→𝕜) {ψ:ι→E} {ψ':ι→G} {φ:ι→F} {φ':ι→H}
    (A:FamilyBridge (𝕜:=𝕜) ψ ψ') (B:FamilyBridge (𝕜:=𝕜) φ φ'):
    uncondNorm m ψ φ=uncondNorm m ψ' φ':=by
  apply le_antisymm
  · apply uncondNorm_le
    intro x y hx hy
    have HH:=uncondSum_le_norm m ψ' φ' ((A.to_norm x).trans hx) ((B.to_norm y).trans hy)
    simpa only [uncondSum,A.to_inner,B.to_inner] using HH
  · apply uncondNorm_le
    intro x y hx hy
    have HH:=uncondSum_le_norm m ψ φ ((A.inv_norm x).trans hx) ((B.inv_norm y).trans hy)
    simpa only [uncondSum,A.inv_inner,B.inv_inner] using HH

lemma bridgeCost (m:ι→𝕜) {ψ:ι→E} {ψ':ι→G} {φ:ι→F} {φ':ι→H}
    (A:FamilyBridge (𝕜:=𝕜) ψ ψ') (B:FamilyBridge (𝕜:=𝕜) φ φ'):
    rescalingCost m ψ φ=rescalingCost m ψ' φ':=by
  unfold rescalingCost
  congr 1
  ext z
  simp only [mem_setOf_eq]
  constructor
  · rintro ⟨α,β,h,hz⟩
    exact ⟨α,β,h,by rw [←bridgeBessel (bridgeScale B α),←bridgeBessel (bridgeScale A β)];exact hz⟩
  · rintro ⟨α,β,h,hz⟩
    exact ⟨α,β,h,by rw [bridgeBessel (bridgeScale B α),bridgeBessel (bridgeScale A β)];exact hz⟩

def isometricBridge (f:ι→E) (U:E≃ₗᵢ[𝕜]F):FamilyBridge (𝕜:=𝕜) f (fun i=>U (f i)):=
  ⟨U,U.symm,fun x=>(U.norm_map x).le,fun y=>(U.symm.norm_map y).le,
    fun i x=>U.inner_map_map _ _,fun i y=>by
      rw [←U.inner_map_map (f i) (U.symm y),U.apply_symm_apply]⟩

theorem finiteCompression (f:ι→E) (h:∃ i,f i≠0):
    ∃ d:ℕ,0<d ∧ ∃ g:ι→Euc 𝕜 d,Nonempty (FamilyBridge (𝕜:=𝕜) f g):=by
  let S:=Submodule.span 𝕜 (Set.range f)
  letI:FiniteDimensional 𝕜 S:=FiniteDimensional.span_of_finite 𝕜 (Set.finite_range f)
  letI:CompleteSpace S:=FiniteDimensional.complete 𝕜 S
  let n:=Module.finrank 𝕜 S
  let b:=stdOrthonormalBasis 𝕜 S
  let U:=b.repr
  let fS:=fun i:ι=>(⟨f i,Submodule.subset_span (mem_range_self i)⟩:S)
  let g:=fun i=>U (fS i)
  have hn:0<n:=Module.finrank_pos_iff_exists_ne_zero.mpr (by
    obtain ⟨i,hi⟩:=h
    exact ⟨fS i,fun hz=>hi (congrArg Subtype.val hz)⟩)
  refine ⟨n,hn,g,⟨⟨fun x=>U (S.orthogonalProjection x),fun y=>(U.symm y:S).1,?_,?_,?_,?_⟩⟩⟩
  · intro x
    rw [U.norm_map]
    exact (S.orthogonalProjection.le_opNorm x).trans (by simpa using mul_le_mul_of_nonneg_right S.orthogonalProjection_norm_le (norm_nonneg x))
  · intro y
    change ‖U.symm y‖≤‖y‖
    rw [U.symm.norm_map]
  · intro i x
    change inner 𝕜 (U (fS i)) (U (S.orthogonalProjection x))=_
    rw [U.inner_map_map,S.inner_orthogonalProjection_eq_of_mem_left]
  · intro i y
    change inner 𝕜 (f i) ((U.symm y:S):E)=inner 𝕜 (U (fS i)) y
    change inner 𝕜 (fS i) (U.symm y)=_
    rw [←U.inner_map_map (fS i) (U.symm y),U.apply_symm_apply]

lemma vanishing_side_cost (m:ι→𝕜) (ψ:ι→E) (φ:ι→F) (h:(∀ i,ψ i=0)∨(∀ i,φ i=0)):
    rescalingCost m ψ φ=0:=by
  obtain ⟨u,hu,v,hv,hEq,_⟩:=actual_dual m ψ φ
  rw [hEq]
  rcases h with hp|hq
  · have hv0:∀ i,0≤v i:=momentHull_nonneg (𝕜:=𝕜) ψ hv
    have hv1:∀ i,v i≤0:=fun i=>by simpa [hp i] using momentHull_coord_bound (𝕜:=𝕜) ψ hv i
    have hv':v=0:=funext fun i=>le_antisymm (hv1 i) (hv0 i)
    simp [dualMass,geoMass,hv']
  · have hu0:∀ i,0≤u i:=momentHull_nonneg (𝕜:=𝕜) φ hu
    have hu1:∀ i,u i≤0:=fun i=>by simpa [hq i] using momentHull_coord_bound (𝕜:=𝕜) φ hu i
    have hu':u=0:=funext fun i=>le_antisymm (hu1 i) (hu0 i)
    simp [dualMass,geoMass,hu']

theorem finite_real_upper_universal {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (m:ι→ℝ) (ψ:ι→E) (φ:ι→F):
    rescalingCost m ψ φ≤R369.KReal*uncondNorm m ψ φ:=by
  by_cases hz:(∀ i,ψ i=0)∨(∀ i,φ i=0)
  · rw [vanishing_side_cost m ψ φ hz]
    exact mul_nonneg R369.KReal_pos.le (uncondNorm_nonneg m ψ φ)
  push_neg at hz
  obtain ⟨p,hp,ψ',⟨A⟩⟩:=finiteCompression (𝕜:=ℝ) ψ hz.1
  obtain ⟨q,hq,φ',⟨B⟩⟩:=finiteCompression (𝕜:=ℝ) φ hz.2
  rw [bridgeCost m A B,bridgeUncond m A B]
  have h:=actual_finite_upper hp hq (realLaw p hp) (realLaw q hq) m ψ' φ'
  have h':rescalingCost m ψ' φ'≤sharpConstant (realLaw p hp) (realLaw q hq)*uncondNorm m ψ' φ':=by unfold sharpConstant;convert h using 1;ring
  exact h'.trans (mul_le_mul_of_nonneg_right (realDimension_le_universal hp hq) (uncondNorm_nonneg m ψ' φ'))

theorem finite_complex_upper_universal {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] (m:ι→ℂ) (ψ:ι→E) (φ:ι→F):
    rescalingCost m ψ φ≤R369.KComplex*uncondNorm m ψ φ:=by
  by_cases hz:(∀ i,ψ i=0)∨(∀ i,φ i=0)
  · rw [vanishing_side_cost m ψ φ hz]
    exact mul_nonneg R369.KComplex_pos.le (uncondNorm_nonneg m ψ φ)
  push_neg at hz
  obtain ⟨p,hp,ψ',⟨A⟩⟩:=finiteCompression (𝕜:=ℂ) ψ hz.1
  obtain ⟨q,hq,φ',⟨B⟩⟩:=finiteCompression (𝕜:=ℂ) φ hz.2
  rw [bridgeCost m A B,bridgeUncond m A B]
  have h:=actual_finite_upper hp hq (complexLaw p hp) (complexLaw q hq) m ψ' φ'
  have h':rescalingCost m ψ' φ'≤sharpConstant (complexLaw p hp) (complexLaw q hq)*uncondNorm m ψ' φ':=by unfold sharpConstant;convert h using 1;ring
  exact h'.trans (mul_le_mul_of_nonneg_right (complexDimension_le_universal hp hq) (uncondNorm_nonneg m ψ' φ'))

end
end R369.Actual
