import R356.ActualHarmonicNonzero
import R356.ActualHarmonicRotation
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 2900000

local instance addSphereCompact (d:ℕ):CompactSpace (UnitSphere d):=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
local instance addSphereProbability (d:ℕ) [Fact (0<d)]:IsProbabilityMeasure (sphereProb d):=
  sphereProb_probability Fact.out

def harmEquiv (d k:ℕ) [Fact (0<d)]:
    sphereHarmonicSubspace d k ≃ₗ[ℝ] sphereHarmonicImage d k:=
  LinearEquiv.ofInjective _ (harmonicToLp_injective d k)

def harmEval (d k:ℕ) [Fact (0<d)] (u:Space d):sphereHarmonicImage d k→ₗ[ℝ]ℝ where
  toFun f:=((harmEquiv d k).symm f).1.1 u
  map_add':=by intro f g;rw [map_add];rfl
  map_smul':=by intro c f;rw [map_smul];rfl

lemma harmEval_harmonic {d k:ℕ} [Fact (0<d)] (f:sphereHarmonicImage d k):
    SphereHarmonic k (fun u=>harmEval d k u f):=
  sphereHarmonicSubspace_harmonic ((harmEquiv d k).symm f)

lemma harmEval_inner {d k:ℕ} [Fact (0<d)] (f g:sphereHarmonicImage d k):
    ⟪f,g⟫_ℝ=∫ u:UnitSphere d,harmEval d k u.1 f*harmEval d k u.1 g ∂sphereProb d:=by
  have hf:(sphereHarmonicToLp d k ((harmEquiv d k).symm f))=f.1:=
    congrArg Subtype.val ((harmEquiv d k).apply_symm_apply f)
  have hg:(sphereHarmonicToLp d k ((harmEquiv d k).symm g))=g.1:=
    congrArg Subtype.val ((harmEquiv d k).apply_symm_apply g)
  change ⟪f.1,g.1⟫_ℝ=_
  rw [←hf,←hg,sphereHarmonicToLp_inner]
  rfl

def harmonicRotate {d k:ℕ} [Fact (0<d)] (U:Space d≃ₗᵢ[ℝ] Space d)
    (f:sphereHarmonicImage d k):sphereHarmonicImage d k:=
  harmEquiv d k ⟨⟨fun x=>harmEval d k (U x) f,(sphereHarmonic_comp_isometry (harmEval_harmonic f) U).1⟩,
      (sphereHarmonic_comp_isometry (harmEval_harmonic f) U).2⟩

lemma harmonicRotate_eval {d k:ℕ} [Fact (0<d)] (U:Space d≃ₗᵢ[ℝ] Space d)
    (f:sphereHarmonicImage d k) (x:Space d):
    harmEval d k x (harmonicRotate U f)=harmEval d k (U x) f:=by
  unfold harmEval harmonicRotate
  rw [LinearMap.coe_mk,AddHom.coe_mk]
  rw [LinearEquiv.symm_apply_apply]
  rfl

lemma harmEval_ext {d k:ℕ} [Fact (0<d)] {f g:sphereHarmonicImage d k}
    (h:∀ x,harmEval d k x f=harmEval d k x g):f=g:=by
  apply (harmEquiv d k).symm.injective
  apply Subtype.ext
  apply Subtype.ext
  exact funext h

def harmonicRotationEquiv {d k:ℕ} [Fact (0<d)] (U:Space d≃ₗᵢ[ℝ] Space d):
    sphereHarmonicImage d k ≃ₗ[ℝ] sphereHarmonicImage d k where
  toFun:=harmonicRotate U
  invFun:=harmonicRotate U.symm
  left_inv f:=by apply harmEval_ext;intro x;rw [harmonicRotate_eval,harmonicRotate_eval,U.apply_symm_apply]
  right_inv f:=by apply harmEval_ext;intro x;rw [harmonicRotate_eval,harmonicRotate_eval,U.symm_apply_apply]
  map_add' f g:=by apply harmEval_ext;intro x;simp only [harmonicRotate_eval,map_add]
  map_smul' c f:=by apply harmEval_ext;intro x;simp only [harmonicRotate_eval,map_smul];rfl

lemma harmonicRotate_inner {d k:ℕ} [Fact (0<d)] (U:Space d≃ₗᵢ[ℝ] Space d)
    (f g:sphereHarmonicImage d k):⟪harmonicRotate U f,harmonicRotate U g⟫_ℝ=⟪f,g⟫_ℝ:=by
  rw [harmEval_inner,harmEval_inner]
  simp_rw [harmonicRotate_eval]
  exact (sphereProb_invariant U).integral_comp (sphereIsometry U).measurableEmbedding (fun u:UnitSphere d=>harmEval d k u.1 f*harmEval d k u.1 g)

def harmonicRotation {d k:ℕ} [Fact (0<d)] (U:Space d≃ₗᵢ[ℝ] Space d):
    sphereHarmonicImage d k ≃ₗᵢ[ℝ] sphereHarmonicImage d k where
  toLinearEquiv:=harmonicRotationEquiv U
  norm_map' f:=by
    change ‖harmonicRotate U f‖=‖f‖
    rw [norm_eq_sqrt_real_inner,norm_eq_sqrt_real_inner f,harmonicRotate_inner]

lemma sphere_axis_to_point {d:ℕ} (i:Fin d) (u:UnitSphere d):
    ∃ U:Space d≃ₗᵢ[ℝ]Space d,U (sphereAxis i)=u.1:=by
  let w:Fin d→Space d:=fun _=>u.1
  let S:Set (Fin d):={i}
  have hW:Orthonormal ℝ (S.restrict w):=by
    rw [orthonormal_iff_ite]
    intro a b
    have ha:a.1=i:=a.2
    have hb:b.1=i:=b.2
    have h:a=b:=Subtype.ext (ha.trans hb.symm)
    subst b
    change ⟪u.1,u.1⟫_ℝ=(if a=a then 1 else 0)
    rw [if_pos rfl,real_inner_self_eq_norm_sq,sphere_unit_norm,one_pow]
  obtain ⟨B,hB⟩:=hW.exists_orthonormalBasis_extension_of_card_eq
    (by simp [finrank_euclideanSpace_fin] : Module.finrank ℝ (Space d)=Fintype.card (Fin d))
  refine ⟨B.repr.symm,?_⟩
  unfold sphereAxis
  rw [B.repr_symm_single,hB i (by simp [S])]

lemma sphere_isometry_transitive {d:ℕ} (hd:0<d) (u v:UnitSphere d):
    ∃ U:Space d≃ₗᵢ[ℝ]Space d,U u.1=v.1:=by
  obtain ⟨U,hU⟩:=sphere_axis_to_point ⟨0,hd⟩ u
  obtain ⟨V,hV⟩:=sphere_axis_to_point ⟨0,hd⟩ v
  exact ⟨U.symm.trans V,by rw [LinearIsometryEquiv.trans_apply,←hU,U.symm_apply_apply,hV]⟩

/-- Actual diagonal of the harmonic reproducing kernel is basis-independent. -/
lemma harmEval_diag_basis {d k:ℕ} [Fact (0<d)] {ι κ:Type*} [Fintype ι] [Fintype κ]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k))
    (c:OrthonormalBasis κ ℝ (sphereHarmonicImage d k)) (u:Space d):
    (∑ i,harmEval d k u (b i)^2)=∑ j,harmEval d k u (c j)^2:=by
  let F:=harmEval d k u
  let v:=∑ i,F (b i) • b i
  have hRepr (x:sphereHarmonicImage d k):⟪v,x⟫_ℝ=F x:=by
    unfold v
    simp only [sum_inner,real_inner_smul_left]
    have hF:=congrArg F (b.sum_repr' x)
    rw [map_sum] at hF
    simp only [map_smul,smul_eq_mul] at hF
    rw [←hF]
    apply sum_congr rfl;intro i _;ring
  change (∑ i,F (b i)^2)=∑ i,F (c i)^2
  simp_rw [←hRepr,pow_two]
  have hb:=b.sum_inner_mul_inner v v
  have hc:=c.sum_inner_mul_inner v v
  calc
    _=∑ i,⟪v,b i⟫_ℝ *⟪b i,v⟫_ℝ:=by
      apply sum_congr rfl;intro i _;rw [real_inner_comm (b i) v]
    _=⟪v,v⟫_ℝ:=hb
    _=∑ i,⟪v,c i⟫_ℝ *⟪c i,v⟫_ℝ:=hc.symm
    _=_:=by apply sum_congr rfl;intro i _;rw [real_inner_comm (c i) v]

lemma harmEval_diag_const {d k:ℕ} [Fact (0<d)] {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (u v:UnitSphere d):
    (∑ i,harmEval d k u.1 (b i)^2)=∑ i,harmEval d k v.1 (b i)^2:=by
  obtain ⟨U,hU⟩:=sphere_isometry_transitive Fact.out u v
  rw [←hU]
  have h:=harmEval_diag_basis b (b.map (harmonicRotation U)) u.1
  simp only [OrthonormalBasis.map_apply] at h
  have hEval (i:ι):harmEval d k u.1 ((harmonicRotation U) (b i))=harmEval d k (U u.1) (b i):=harmonicRotate_eval U (b i) u.1
  simp_rw [hEval] at h
  exact h

theorem harmEval_addition {d k:ℕ} [Fact (0<d)] {ι:Type*} [Fintype ι]
    (b:OrthonormalBasis ι ℝ (sphereHarmonicImage d k)) (u:UnitSphere d):
    ∑ i,harmEval d k u.1 (b i)^2=Fintype.card ι:=by
  let A:=fun v:UnitSphere d=>∑ i,harmEval d k v.1 (b i)^2
  have hconst:A=fun _=>A u:=funext (fun v=>harmEval_diag_const b v u)
  have hInt:∀ i:ι,Integrable (fun v:UnitSphere d=>harmEval d k v.1 (b i)^2) (sphereProb d):=by
    intro i
    exact ((harmEval_harmonic (b i)).1.smooth.continuous.comp continuous_subtype_val).pow 2 |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hI: (∫ v,A v ∂sphereProb d)=(Fintype.card ι:ℝ):=by
    unfold A
    rw [integral_finset_sum _ (fun i _=>hInt i)]
    have hEach (i:ι): (∫ v:UnitSphere d,harmEval d k v.1 (b i)^2 ∂sphereProb d)=1:=by
      rw [←show ⟪b i,b i⟫_ℝ=(∫ v:UnitSphere d,harmEval d k v.1 (b i)^2 ∂sphereProb d) from by
        rw [harmEval_inner];simp [pow_two]]
      rw [real_inner_self_eq_norm_sq,b.orthonormal.1 i,one_pow]
    simp [hEach]
  rw [hconst,integral_const,Measure.real,sphereProb_univ (d:=d) Fact.out,ENNReal.toReal_one,one_smul] at hI
  exact hI

end
end R356.Actual
