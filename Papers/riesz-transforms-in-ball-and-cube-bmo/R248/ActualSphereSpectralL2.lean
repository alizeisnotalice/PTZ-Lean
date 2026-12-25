import R248.ActualSphereKernelLp
import R248.ActualSphereScalarBounds
namespace R248.Actual
open Set Filter MeasureTheory Finset
open R248.SphereBetaAlgebra R248.ActualSphereScalar
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 1200000
local instance specCompact (d:ℕ):CompactSpace (UnitSphere d):=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
local instance specProb (d:ℕ) [Fact (0<d)]:IsProbabilityMeasure (sphereProb d):=sphereProb_probability Fact.out

abbrev SphereRho := Ico (0:ℝ) 1
def sphereRhoKernelFun {d:ℕ} (p:SphereRho×(UnitSphere d×UnitSphere d)):Space d:=
  sphereDerivativeKernel (p.1:ℝ) p.2.1 p.2.2
lemma sphereRhoKernelFun_cont (d:ℕ):Continuous (@sphereRhoKernelFun d) :=by
  unfold sphereRhoKernelFun sphereDerivativeKernel D_rho
  have hρ:Continuous (fun p:SphereRho×(UnitSphere d×UnitSphere d)=>(p.1:ℝ)):=continuous_subtype_val.comp continuous_fst
  have hu:Continuous (fun p:SphereRho×(UnitSphere d×UnitSphere d)=>p.2.1.1):=continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hv:Continuous (fun p:SphereRho×(UnitSphere d×UnitSphere d)=>p.2.2.1):=continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hD:Continuous (fun p:SphereRho×(UnitSphere d×UnitSphere d)=>1-2*(p.1:ℝ)*⟪p.2.1.1,p.2.2.1⟫_ℝ+(p.1:ℝ)^2):=
    (continuous_const.sub ((continuous_const.mul hρ).mul (hu.inner hv))).add (hρ.pow 2)
  have hDp:∀ p:SphereRho×(UnitSphere d×UnitSphere d),0<1-2*(p.1:ℝ)*⟪p.2.1.1,p.2.2.1⟫_ℝ+(p.1:ℝ)^2:=by
    intro p
    exact D_rho_pos p.1.2.1 p.1.2.2 (sphereInner_abs_le p.2.1 p.2.2)
  exact (continuous_const.mul (hD.rpow_const (fun p=>Or.inl (hDp p).ne'))).smul (hu.sub (hρ.smul hv))

def sphereDMap {d:ℕ} (r:SphereRho):C(UnitSphere d×UnitSphere d,Space d):=
  ⟨fun p=>sphereRhoKernelFun (r,p),(sphereRhoKernelFun_cont d).comp (continuous_const.prodMk continuous_id)⟩
lemma sphereDMap_cont (d:ℕ):Continuous (@sphereDMap d):=
  ContinuousMap.continuous_of_continuous_uncurry _ (sphereRhoKernelFun_cont d)

def sphereRadialFun {d:ℕ} (p:SphereRho×(UnitSphere d×UnitSphere d)):Space d:=
  ⟪p.2.2.1,sphereRhoKernelFun p⟫_ℝ • p.2.2.1
lemma sphereRadialFun_cont (d:ℕ):Continuous (@sphereRadialFun d):=by
  have h:Continuous (fun p:SphereRho×(UnitSphere d×UnitSphere d)=>p.2.2.1):=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  exact (h.inner (sphereRhoKernelFun_cont d)).smul h
def sphereRadialMap {d:ℕ} (r:SphereRho):C(UnitSphere d×UnitSphere d,Space d):=
  ⟨fun p=>sphereRadialFun (r,p),(sphereRadialFun_cont d).comp (continuous_const.prodMk continuous_id)⟩
def sphereTangentMap {d:ℕ} (r:SphereRho):C(UnitSphere d×UnitSphere d,Space d):=sphereDMap r-sphereRadialMap r
lemma sphereRadialMap_cont (d:ℕ):Continuous (@sphereRadialMap d):=
  ContinuousMap.continuous_of_continuous_uncurry _ (sphereRadialFun_cont d)
lemma sphereTangentMap_cont (d:ℕ):Continuous (@sphereTangentMap d):=(sphereDMap_cont d).sub (sphereRadialMap_cont d)

def sphereBasisFun (d:ℕ) [Fact (0<d)] (k:SphereHarmonicIndex d):Space d→ℝ:=
  (sphereHarmonicBasisFunction d k).1.1
lemma sphereBasisFun_harm (d:ℕ) [Fact (0<d)] (k:SphereHarmonicIndex d):
    SphereHarmonic k.1 (sphereBasisFun d k):=sphereHarmonicSubspace_harmonic _
def sphereBasisCont (d:ℕ) [Fact (0<d)] (k:SphereHarmonicIndex d):C(UnitSphere d,ℝ):=
  sphereHarmonicContinuous d k.1 (sphereHarmonicBasisFunction d k)
lemma sphereBasisCont_toLp (d:ℕ) [Fact (0<d)] (k:SphereHarmonicIndex d):
    sphereScalToLp d (sphereBasisCont d k)=sphereHilbertBasis d k:=by
  rw [sphereHilbertBasis_apply]
  exact sphereHarmonicBasisFunction_eq d k
lemma sphereBasis_prod_integral (d:ℕ) [Fact (0<d)] (k j:SphereHarmonicIndex d):
    (∫ u:UnitSphere d,sphereBasisFun d k u.1*sphereBasisFun d j u.1 ∂sphereProb d)=if k=j then 1 else 0:=by
  classical
  have h:=sphereScalToLp_inner (sphereBasisCont d k) (sphereBasisCont d j)
  rw [sphereBasisCont_toLp,sphereBasisCont_toLp,orthonormal_iff_ite.mp (sphereHilbertBasis d).orthonormal] at h
  exact h.symm

def sphereBasisRadialC (d:ℕ) [Fact (0<d)] (k:SphereHarmonicIndex d):C(UnitSphere d,Space d):=
  ⟨fun u=>sphereBasisFun d k u.1 • u.1,(sphereBasisCont d k).continuous.smul continuous_subtype_val⟩
def sphereBasisTangentC (d:ℕ) [Fact (0<d)] (k:SphereHarmonicIndex d):C(UnitSphere d,Space d):=
  ⟨fun u=>sphereTangentGradient (sphereBasisFun d k) u,by
    unfold sphereTangentGradient
    exact ((sphereHarmonic_gradient_cont (sphereBasisFun_harm d k)).comp continuous_subtype_val).sub
      ((((sphereHarmonic_gradient_cont (sphereBasisFun_harm d k)).comp continuous_subtype_val).inner continuous_subtype_val).smul continuous_subtype_val)⟩
def sphereBasisRadial (d:ℕ) [Fact (0<d)] (k:SphereHarmonicIndex d):SphereVectorL2 d:=sphereVecToLp d (sphereBasisRadialC d k)
def sphereBasisTangent (d:ℕ) [Fact (0<d)] (k:SphereHarmonicIndex d):SphereVectorL2 d:=sphereVecToLp d (sphereBasisTangentC d k)
abbrev SpherePosIndex (d:ℕ) [Fact (0<d)]:= {k:SphereHarmonicIndex d // 0<k.1}
def sphereBasisGrad (d:ℕ) [Fact (0<d)] (j:SpherePosIndex d):SphereVectorL2 d:=
  (Real.sqrt (tangentialLambda d j.1.1))⁻¹ • sphereBasisTangent d j.1

lemma sphereBasisRadial_ortho (d:ℕ) [Fact (0<d)]:Orthonormal ℝ (sphereBasisRadial d):=by
  classical
  rw [orthonormal_iff_ite]
  intro k j
  unfold sphereBasisRadial
  rw [sphereVecToLp_inner_cont]
  have he:∀ u:UnitSphere d,⟪sphereBasisRadialC d k u,sphereBasisRadialC d j u⟫_ℝ=
    sphereBasisFun d k u.1*sphereBasisFun d j u.1:=by
    intro u
    change ⟪sphereBasisFun d k u.1 • u.1,sphereBasisFun d j u.1 • u.1⟫_ℝ=_
    rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,sphere_unit_norm u]
    ring
  simp_rw [he]
  exact sphereBasis_prod_integral d k j

lemma sphereBasisTangent_pair {d:ℕ} [Fact (0<d)] (hd:2≤d) (k j:SphereHarmonicIndex d):
    ⟪sphereBasisTangent d k,sphereBasisTangent d j⟫_ℝ=
    tangentialLambda d j.1 * (if k=j then 1 else 0):=by
  classical
  have h:=sphereHarmonic_tangent_energy hd (sphereBasisFun_harm d k) (sphereBasisFun_harm d j)
  rw [sphereSurface_integral_eq Fact.out,sphereSurface_integral_eq Fact.out,sphereBasis_prod_integral] at h
  unfold sphereBasisTangent tangentialLambda
  rw [sphereVecToLp_inner_cont]
  change (∫ u:UnitSphere d,⟪sphereTangentGradient (sphereBasisFun d k) u,sphereTangentGradient (sphereBasisFun d j) u⟫_ℝ ∂sphereProb d)=_
  apply mul_left_cancel₀ (sphereArea_pos (d:=d) Fact.out).ne'
  linarith

lemma sphereLambda_pos {d l:ℕ} (hd:2≤d) (hl:0<l):0<tangentialLambda d l:=by
  unfold tangentialLambda
  have hlR:0<(l:ℝ):=by exact_mod_cast hl
  have hdR:2≤(d:ℝ):=by exact_mod_cast hd
  exact mul_pos hlR (by linarith)

lemma sphereBasisGrad_ortho {d:ℕ} [Fact (0<d)] (hd:2≤d):Orthonormal ℝ (sphereBasisGrad d):=by
  classical
  rw [orthonormal_iff_ite]
  intro k j
  unfold sphereBasisGrad
  rw [real_inner_smul_left,real_inner_smul_right,sphereBasisTangent_pair hd]
  by_cases h:k=j
  · subst j
    rw [if_pos rfl,if_pos rfl,mul_one]
    have hp:=sphereLambda_pos hd k.2
    have hs:=Real.sqrt_pos.mpr hp
    field_simp [hs.ne'] <;> nlinarith [Real.sq_sqrt hp.le]
  · have he:k.1≠j.1:=fun h'=>h (Subtype.ext h')
    simp [he,h]

lemma sphereTangent_zero {d:ℕ} [Fact (0<d)] (k:SphereHarmonicIndex d) (hk:k.1=0):
    sphereBasisTangent d k=0:=by
  have hf:SphereHarmonic 0 (sphereBasisFun d k):=hk ▸ sphereBasisFun_harm d k
  have hh:=sphereHarmonic_gradient_zero hf
  have he:sphereBasisTangentC d k=0:=by
    apply ContinuousMap.ext
    intro u
    change sphereTangentGradient (sphereBasisFun d k) u=0
    simp [sphereTangentGradient,hh]
  simp [sphereBasisTangent,sphereVecToLp,he]

lemma sphereTangent_inner_radialzero {d:ℕ} [Fact (0<d)] (k:SphereHarmonicIndex d) (v:UnitSphere d):
    ⟪v.1,sphereTangentGradient (sphereBasisFun d k) v⟫_ℝ=0:=by
  unfold sphereTangentGradient
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,sphere_unit_norm v,real_inner_comm v.1]
  ring

lemma sphereKernel_radial_inner {d:ℕ} [Fact (0<d)] (hd:3≤d) (r:SphereRho) (hr:0<(r:ℝ))
    (q:SphereVectorL2 d) (k:SphereHarmonicIndex d):
    ⟪sphereKernelLp (sphereRadialMap r) q,sphereHilbertBasis d k⟫_ℝ=
      sphereTauDr d k.1 r*⟪q,sphereBasisRadial d k⟫_ℝ :=by
  rw [←sphereBasisCont_toLp,sphereKernelLp_pair,sphereBasisRadial,sphereVecToLp_inner,←integral_const_mul]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro v
  have he:∀ u:UnitSphere d,sphereBasisCont d k u*⟪q v,sphereRadialMap r (u,v)⟫_ℝ=
      sphereBasisFun d k u.1*⟪(⟪q v,v.1⟫_ℝ • v.1),sphereDerivativeKernel r u v⟫_ℝ:=by
    intro u
    change sphereBasisFun d k u.1*⟪q v,⟪v.1,sphereDerivativeKernel r u v⟫_ℝ • v.1⟫_ℝ=_
    rw [real_inner_smul_right,real_inner_smul_left]
    ring
  simp_rw [he]
  rw [sphereDerivativeKernel_harmonic hd (sphereBasisFun_harm d k) hr r.2.2]
  rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sphere_unit_norm v,real_inner_smul_left,
    sphereTangent_inner_radialzero,mul_zero,mul_zero,add_zero]
  change _=sphereTauDr d k.1 r*⟪q v,sphereBasisFun d k v.1 • v.1⟫_ℝ
  rw [real_inner_smul_right]
  ring

lemma sphereVec_inner_integrable {d:ℕ} [Fact (0<d)] (q:SphereVectorL2 d) (f:C(UnitSphere d,Space d)):
    Integrable (fun u=>⟪q u,f u⟫_ℝ) (sphereProb d):=by
  apply (L2.integrable_inner (𝕜:=ℝ) q (sphereVecToLp d f)).congr
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) (sphereProb d) f] with u hu
  change (sphereVecToLp d f) u=f u at hu
  rw [hu]

lemma sphereKernel_full_inner {d:ℕ} [Fact (0<d)] (hd:3≤d) (r:SphereRho) (hr:0<(r:ℝ))
    (q:SphereVectorL2 d) (k:SphereHarmonicIndex d):
    ⟪sphereKernelLp (sphereDMap r) q,sphereHilbertBasis d k⟫_ℝ=
      sphereTauDr d k.1 r*⟪q,sphereBasisRadial d k⟫_ℝ+
      (sphereTau d k.1 r/(r:ℝ))*⟪q,sphereBasisTangent d k⟫_ℝ :=by
  rw [←sphereBasisCont_toLp,sphereKernelLp_pair,sphereBasisRadial,sphereBasisTangent,
    sphereVecToLp_inner,sphereVecToLp_inner,←integral_const_mul,←integral_const_mul]
  rw [←integral_add]
  · apply integral_congr_ae
    apply Eventually.of_forall
    intro v
    change (∫ u:UnitSphere d,sphereBasisFun d k u.1*⟪q v,sphereDerivativeKernel r u v⟫_ℝ ∂sphereProb d)=_
    rw [sphereDerivativeKernel_harmonic hd (sphereBasisFun_harm d k) hr r.2.2]
    change _=sphereTauDr d k.1 r*⟪q v,sphereBasisFun d k v.1 • v.1⟫_ℝ+
      (sphereTau d k.1 r/(r:ℝ))*⟪q v,sphereTangentGradient (sphereBasisFun d k) v⟫_ℝ
    rw [real_inner_smul_right]
    ring
  · exact (sphereVec_inner_integrable q (sphereBasisRadialC d k)).const_mul _
  · exact (sphereVec_inner_integrable q (sphereBasisTangentC d k)).const_mul _

lemma sphereKernelLp_sub {d:ℕ} [Fact (0<d)] (K L:C(UnitSphere d×UnitSphere d,Space d))
    (q:SphereVectorL2 d):sphereKernelLp (K-L) q=sphereKernelLp K q-sphereKernelLp L q:=by
  unfold sphereKernelLp sphereScalToLp
  rw [←map_sub]
  congr 1
  ext u
  unfold sphereKernelOutput sphereKernelMap sphereVecToLp
  change ⟪q,ContinuousMap.toLp 2 (sphereProb d) ℝ ((K-L).curry u)⟫_ℝ=
    ⟪q,ContinuousMap.toLp 2 (sphereProb d) ℝ (K.curry u)⟫_ℝ-
      ⟪q,ContinuousMap.toLp 2 (sphereProb d) ℝ (L.curry u)⟫_ℝ
  have he:(K-L).curry u=K.curry u-L.curry u:=by ext v;rfl
  rw [he,map_sub,inner_sub_right]

lemma sphereKernel_tangent_inner {d:ℕ} [Fact (0<d)] (hd:3≤d) (r:SphereRho) (hr:0<(r:ℝ))
    (q:SphereVectorL2 d) (k:SphereHarmonicIndex d):
    ⟪sphereKernelLp (sphereTangentMap r) q,sphereHilbertBasis d k⟫_ℝ=
      (sphereTau d k.1 r/(r:ℝ))*⟪q,sphereBasisTangent d k⟫_ℝ:=by
  rw [sphereTangentMap,sphereKernelLp_sub,inner_sub_left,sphereKernel_full_inner hd r hr,sphereKernel_radial_inner hd r hr]
  ring

#print axioms sphereBasisGrad_ortho
#print axioms sphereKernel_radial_inner
#print axioms sphereKernel_tangent_inner
end
end R248.Actual
