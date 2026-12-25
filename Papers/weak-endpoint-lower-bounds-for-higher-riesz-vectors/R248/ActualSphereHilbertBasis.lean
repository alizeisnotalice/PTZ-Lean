import R248.ActualSphereHarmonicFinite
import R248.ActualSphereHarmonicDensity
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.l2Space
namespace R248.Actual
open Set Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 1000000

local instance sphereCompact (d:ℕ):CompactSpace (UnitSphere d):=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
local instance sphereProbability (d:ℕ) [Fact (0<d)]:IsProbabilityMeasure (sphereProb d):=
  sphereProb_probability Fact.out

abbrev SphereL2 (d:ℕ):=Lp ℝ 2 (sphereProb d)
def sphereHarmonicContinuous (d l:ℕ):sphereHarmonicSubspace d l→ₗ[ℝ] C(UnitSphere d,ℝ) where
  toFun f:=⟨fun u=>f.1.1 u.1,f.1.2.smooth.continuous.comp continuous_subtype_val⟩
  map_add':=by intro f g;ext u;rfl
  map_smul':=by intro c f;ext u;rfl

def sphereHarmonicToLp (d l:ℕ) [Fact (0<d)]:
    sphereHarmonicSubspace d l→ₗ[ℝ] SphereL2 d :=
  (ContinuousMap.toLp 2 (sphereProb d) ℝ).toLinearMap.comp (sphereHarmonicContinuous d l)

def sphereHarmonicImage (d l:ℕ) [Fact (0<d)]:Submodule ℝ (SphereL2 d):=
  LinearMap.range (sphereHarmonicToLp d l)

local instance sphereHarmonicImageFinite (d l:ℕ) [Fact (0<d)]:
    FiniteDimensional ℝ (sphereHarmonicImage d l):=by
  letI:=sphereHarmonicSubspace_finiteDimensional d l
  unfold sphereHarmonicImage
  infer_instance

abbrev SphereHarmonicIndex (d:ℕ) [Fact (0<d)] :=
  Σ l:ℕ,Fin (Module.finrank ℝ (sphereHarmonicImage d l))

def sphereDegreeBasis (d l:ℕ) [Fact (0<d)] :
    OrthonormalBasis (Fin (Module.finrank ℝ (sphereHarmonicImage d l))) ℝ (sphereHarmonicImage d l):=
  stdOrthonormalBasis ℝ _

def sphereHarmonicBasisVector (d:ℕ) [Fact (0<d)] (k:SphereHarmonicIndex d):SphereL2 d :=
  (sphereDegreeBasis d k.1 k.2).1

lemma sphereHarmonicBasisVector_mem (d:ℕ) [Fact (0<d)] (k:SphereHarmonicIndex d):
    sphereHarmonicBasisVector d k∈sphereHarmonicImage d k.1:=(sphereDegreeBasis d k.1 k.2).2

def sphereHarmonicBasisFunction (d:ℕ) [Fact (0<d)] (k:SphereHarmonicIndex d):sphereHarmonicSubspace d k.1:=
  Classical.choose (sphereHarmonicBasisVector_mem d k)
lemma sphereHarmonicBasisFunction_eq (d:ℕ) [Fact (0<d)] (k:SphereHarmonicIndex d):
    sphereHarmonicToLp d k.1 (sphereHarmonicBasisFunction d k)=sphereHarmonicBasisVector d k :=
  Classical.choose_spec (sphereHarmonicBasisVector_mem d k)

lemma sphereHarmonicToLp_inner {d l m:ℕ} [Fact (0<d)] (f:sphereHarmonicSubspace d l)
    (g:sphereHarmonicSubspace d m):
    ⟪sphereHarmonicToLp d l f,sphereHarmonicToLp d m g⟫_ℝ =
      ∫ u:UnitSphere d,f.1.1 u.1*g.1.1 u.1 ∂sphereProb d :=by
  unfold sphereHarmonicToLp
  rw [LinearMap.comp_apply,LinearMap.comp_apply,ContinuousLinearMap.coe_coe,
    ContinuousMap.inner_toLp]
  simp [sphereHarmonicContinuous,mul_comm]

lemma sphereHarmonicToLp_orthogonal {d l m:ℕ} [Fact (0<d)] (hlm:l≠m)
    (f:sphereHarmonicSubspace d l) (g:sphereHarmonicSubspace d m):
    ⟪sphereHarmonicToLp d l f,sphereHarmonicToLp d m g⟫_ℝ=0 :=by
  rw [sphereHarmonicToLp_inner]
  have hd:0<d:=Fact.out
  have h:=sphereHarmonic_orthogonal hd hlm (sphereHarmonicSubspace_harmonic f) (sphereHarmonicSubspace_harmonic g)
  rw [sphereSurface_integral_eq hd] at h
  exact (mul_eq_zero.mp h).resolve_left (sphereArea_pos hd).ne'

theorem sphereHarmonicBasis_orthonormal (d:ℕ) [Fact (0<d)]:
    Orthonormal ℝ (sphereHarmonicBasisVector d) :=by
  classical
  rw [orthonormal_iff_ite]
  rintro ⟨l,i⟩ ⟨m,j⟩
  by_cases he:l=m
  · subst m
    have h:=orthonormal_iff_ite.mp (sphereDegreeBasis d l).orthonormal i j
    simpa [sphereHarmonicBasisVector] using h
  · have h:=sphereHarmonicToLp_orthogonal he (sphereHarmonicBasisFunction d ⟨l,i⟩)
      (sphereHarmonicBasisFunction d ⟨m,j⟩)
    have h1:=sphereHarmonicBasisFunction_eq d ⟨l,i⟩
    have h2:=sphereHarmonicBasisFunction_eq d ⟨m,j⟩
    dsimp only at h1 h2
    rw [h1,h2] at h
    rw [h,if_neg]
    intro hh
    exact he (congrArg Sigma.fst hh)

lemma sphereHarmonicImage_mem_span (d l:ℕ) [Fact (0<d)] (x:sphereHarmonicImage d l):
    x.1∈Submodule.span ℝ (range (sphereHarmonicBasisVector d)) :=by
  have he:(∑ i,(sphereDegreeBasis d l).repr x i • sphereHarmonicBasisVector d ⟨l,i⟩)=x.1:=by
    have h:=congrArg Subtype.val ((sphereDegreeBasis d l).sum_repr x)
    simpa [sphereHarmonicBasisVector] using h
  rw [←he]
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨l,i⟩,rfl⟩)

lemma sphereHarmSum_continuous {d:ℕ} {f:UnitSphere d→ℝ} (hf:SphereHarmSum d f):
    Continuous f :=by
  induction hf with
  | zero=>exact continuous_const
  | add _ _ h1 h2=>exact h1.add h2
  | term l h=>exact h.1.smooth.continuous.comp continuous_subtype_val

lemma sphereHarmSum_toLp_span {d:ℕ} [Fact (0<d)] {f:UnitSphere d→ℝ} (hf:SphereHarmSum d f):
    ContinuousMap.toLp 2 (sphereProb d) ℝ ⟨f,sphereHarmSum_continuous hf⟩∈
      Submodule.span ℝ (range (sphereHarmonicBasisVector d)) :=by
  induction hf with
  | zero=>
    have h:(⟨fun _:UnitSphere d=>0,continuous_const⟩:C(UnitSphere d,ℝ))=0:=by ext; rfl
    rw [h,map_zero]
    exact Submodule.zero_mem _
  | @add f g hf hg h1 h2=>
    have he:(⟨fun u=>f u+g u,(sphereHarmSum_continuous hf).add (sphereHarmSum_continuous hg)⟩:C(UnitSphere d,ℝ))=
      (⟨f,sphereHarmSum_continuous hf⟩:C(UnitSphere d,ℝ))+⟨g,sphereHarmSum_continuous hg⟩:=by ext; rfl
    rw [he,map_add]
    exact Submodule.add_mem _ h1 h2
  | @term l f hf=>
    let F:sphereHarmonicSubspace d l:=⟨⟨f,hf.1⟩,hf.2⟩
    let x:sphereHarmonicImage d l:=⟨sphereHarmonicToLp d l F,⟨F,rfl⟩⟩
    exact sphereHarmonicImage_mem_span d l x

/-- The entire genuine L² sphere is generated by the countable collection of
orthonormal bases of actual finite-dimensional harmonic subspaces. -/
theorem sphereHarmonicBasis_dense (d:ℕ) [Fact (0<d)]:
    ⊤≤(Submodule.span ℝ (range (sphereHarmonicBasisVector d))).topologicalClosure :=by
  let M:=Submodule.span ℝ (range (sphereHarmonicBasisVector d))
  have hd:0<d:=Fact.out
  have hDense: DenseRange (ContinuousMap.toLp 2 (sphereProb d) ℝ : C(UnitSphere d,ℝ)→L[ℝ] SphereL2 d):=
    ContinuousMap.toLp_denseRange _ _ ℝ (by norm_num)
  have hmem:∀ f:C(UnitSphere d,ℝ),ContinuousMap.toLp 2 (sphereProb d) ℝ f∈M.topologicalClosure :=by
    intro f
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨g,hg,hnear⟩:=sphereHarmSum_uniform_dense hd f.continuous (ε:=ε/2) (by positivity)
    let gc:C(UnitSphere d,ℝ):=⟨g,sphereHarmSum_continuous hg⟩
    refine ⟨ContinuousMap.toLp 2 (sphereProb d) ℝ gc,sphereHarmSum_toLp_span hg,?_⟩
    rw [dist_comm,dist_eq_norm,←map_sub]
    have hnorm:‖gc-f‖<ε/2:=(ContinuousMap.norm_lt_iff _ (by positivity)).mpr (fun u=>by
      simpa only [ContinuousMap.sub_apply,Real.norm_eq_abs] using hnear u)
    have hOp:‖(ContinuousMap.toLp 2 (sphereProb d) ℝ : C(UnitSphere d,ℝ)→L[ℝ] SphereL2 d)‖≤1:=by
      have h:=ContinuousMap.toLp_norm_le (μ:=sphereProb d) (p:=2) (𝕜:=ℝ) (E:=ℝ)
      simpa [measureUnivNNReal,sphereProb_univ hd] using h
    calc
      _≤‖(ContinuousMap.toLp 2 (sphereProb d) ℝ : C(UnitSphere d,ℝ)→L[ℝ] SphereL2 d)‖*‖gc-f‖:=
        ContinuousLinearMap.le_opNorm _ _
      _≤‖gc-f‖:=by simpa using mul_le_mul_of_nonneg_right hOp (norm_nonneg (gc-f))
      _<ε:=hnorm.trans_le (by linarith)
  intro x _
  exact (closure_minimal (Set.range_subset_iff.mpr hmem) M.isClosed_topologicalClosure) (hDense x)

def sphereHilbertBasis (d:ℕ) [Fact (0<d)]:HilbertBasis (SphereHarmonicIndex d) ℝ (SphereL2 d) :=
  HilbertBasis.mk (sphereHarmonicBasis_orthonormal d) (sphereHarmonicBasis_dense d)

lemma sphereHilbertBasis_apply (d:ℕ) [Fact (0<d)] (k:SphereHarmonicIndex d):
    sphereHilbertBasis d k=sphereHarmonicBasisVector d k:=by
  change (HilbertBasis.mk (sphereHarmonicBasis_orthonormal d) (sphereHarmonicBasis_dense d)) k=_
  rw [HilbertBasis.coe_mk]

#print axioms sphereHarmonicBasis_dense
#print axioms sphereHilbertBasis
end
end R248.Actual
