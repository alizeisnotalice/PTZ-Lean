import R248.ActualSphereHilbertBasis
import R248.ActualSphereSpectralGradient
import Mathlib.Topology.CompactOpen
namespace R248.Actual
open Set Filter MeasureTheory Finset
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 1000000

local instance sphereKernelCompact (d:ℕ):CompactSpace (UnitSphere d):=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
local instance sphereKernelProbability (d:ℕ) [Fact (0<d)]:IsProbabilityMeasure (sphereProb d):=
  sphereProb_probability Fact.out

abbrev SphereVectorL2 (d:ℕ):=Lp (Space d) 2 (sphereProb d)
def sphereVecToLp (d:ℕ) [Fact (0<d)] (f:C(UnitSphere d,Space d)):SphereVectorL2 d:=
  ContinuousMap.toLp 2 (sphereProb d) ℝ f
def sphereScalToLp (d:ℕ) [Fact (0<d)] (f:C(UnitSphere d,ℝ)):SphereL2 d:=
  ContinuousMap.toLp 2 (sphereProb d) ℝ f

lemma sphereVecToLp_inner {d:ℕ} [Fact (0<d)] (q:SphereVectorL2 d) (f:C(UnitSphere d,Space d)):
    ⟪q,sphereVecToLp d f⟫_ℝ=∫ u:UnitSphere d,⟪q u,f u⟫_ℝ ∂sphereProb d :=by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) (sphereProb d) f] with u hu
  change (sphereVecToLp d f) u=f u at hu
  rw [hu]
lemma sphereScalToLp_inner {d:ℕ} [Fact (0<d)] (f g:C(UnitSphere d,ℝ)):
    ⟪sphereScalToLp d f,sphereScalToLp d g⟫_ℝ=∫ u:UnitSphere d,f u*g u ∂sphereProb d :=by
  simp [sphereScalToLp,ContinuousMap.inner_toLp,mul_comm]

lemma sphereVecToLp_inner_cont {d:ℕ} [Fact (0<d)] (f g:C(UnitSphere d,Space d)):
    ⟪sphereVecToLp d f,sphereVecToLp d g⟫_ℝ=∫ u:UnitSphere d,⟪f u,g u⟫_ℝ ∂sphereProb d :=by
  rw [sphereVecToLp_inner]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) (sphereProb d) f] with u hu
  change (sphereVecToLp d f) u=f u at hu
  rw [hu]

def sphereKernelMap {d:ℕ} [Fact (0<d)] (K:C(UnitSphere d×UnitSphere d,Space d)) (u:UnitSphere d):
    SphereVectorL2 d:=sphereVecToLp d (K.curry u)
lemma sphereKernelMap_cont {d:ℕ} [Fact (0<d)] (K:C(UnitSphere d×UnitSphere d,Space d)):
    Continuous (sphereKernelMap K):=
  (ContinuousMap.toLp 2 (sphereProb d) ℝ : C(UnitSphere d,Space d)→L[ℝ]SphereVectorL2 d).continuous.comp K.curry.continuous

def sphereKernelOutput {d:ℕ} [Fact (0<d)] (K:C(UnitSphere d×UnitSphere d,Space d))
    (q:SphereVectorL2 d):C(UnitSphere d,ℝ):=
  ⟨fun u=>⟪q,sphereKernelMap K u⟫_ℝ,continuous_const.inner (sphereKernelMap_cont K)⟩
def sphereKernelLp {d:ℕ} [Fact (0<d)] (K:C(UnitSphere d×UnitSphere d,Space d))
    (q:SphereVectorL2 d):SphereL2 d:=sphereScalToLp d (sphereKernelOutput K q)

lemma sphereKernelOutput_eq {d:ℕ} [Fact (0<d)] (K:C(UnitSphere d×UnitSphere d,Space d))
    (q:SphereVectorL2 d) (u:UnitSphere d):
    sphereKernelOutput K q u=∫ v:UnitSphere d,⟪q v,K (u,v)⟫_ℝ ∂sphereProb d :=
  sphereVecToLp_inner q (K.curry u)

lemma sphereKernel_product_integrable {d:ℕ} [Fact (0<d)] (K:C(UnitSphere d×UnitSphere d,Space d))
    (q:SphereVectorL2 d) (f:C(UnitSphere d,ℝ)):
    Integrable (fun p:UnitSphere d×UnitSphere d=>f p.1*⟪q p.2,K p⟫_ℝ)
      ((sphereProb d).prod (sphereProb d)) :=by
  have hq:Integrable (fun u:UnitSphere d=>q u) (sphereProb d):=
    (Lp.memLp q).integrable (by norm_num)
  have hqN:=hq.norm
  let M:ℝ:=‖K‖*‖f‖
  have hB:Integrable (fun p:UnitSphere d×UnitSphere d=>M*‖q p.2‖)
      ((sphereProb d).prod (sphereProb d)):=(integrable_const M).mul_prod hqN
  have hmeas:Measurable (fun p:UnitSphere d×UnitSphere d=>f p.1*⟪q p.2,K p⟫_ℝ):=
    (f.continuous.measurable.comp measurable_fst).mul
      (((Lp.stronglyMeasurable q).measurable.comp measurable_snd).inner K.continuous.measurable)
  apply hB.mono' hmeas.aestronglyMeasurable
  apply Eventually.of_forall
  intro p
  rw [norm_mul]
  have hf:=ContinuousMap.norm_coe_le_norm f p.1
  have hk:=ContinuousMap.norm_coe_le_norm K p
  have hinner:=norm_inner_le_norm (𝕜:=ℝ) (q p.2) (K p)
  have h1:‖f p.1‖*‖⟪q p.2,K p⟫_ℝ‖≤‖f‖*(‖q p.2‖*‖K‖):=
    mul_le_mul hf (hinner.trans (mul_le_mul_of_nonneg_left hk (norm_nonneg _)))
      (norm_nonneg _) (norm_nonneg _)
  exact h1.trans_eq (by unfold M;ring)

lemma sphereKernelLp_pair {d:ℕ} [Fact (0<d)] (K:C(UnitSphere d×UnitSphere d,Space d))
    (q:SphereVectorL2 d) (f:C(UnitSphere d,ℝ)):
    ⟪sphereKernelLp K q,sphereScalToLp d f⟫_ℝ =
      ∫ v:UnitSphere d,∫ u:UnitSphere d,f u*⟪q v,K (u,v)⟫_ℝ ∂sphereProb d ∂sphereProb d :=by
  unfold sphereKernelLp
  rw [sphereScalToLp_inner]
  simp_rw [sphereKernelOutput_eq,mul_comm (∫ v:UnitSphere d,⟪q v,K (_,v)⟫_ℝ ∂sphereProb d),
    ←integral_const_mul]
  exact integral_integral_swap (sphereKernel_product_integrable K q f)

/-- Boundedness and continuity in an additional parameter follow directly
from the compact-open kernel, not from any spectral estimates. -/
lemma sphereKernelLp_param_cont {d:ℕ} [Fact (0<d)] {X:Type*} [TopologicalSpace X]
    {K:X→C(UnitSphere d×UnitSphere d,Space d)} (hK:Continuous K) (q:SphereVectorL2 d):
    Continuous (fun x=>sphereKernelLp (K x) q) :=by
  have h:Continuous (fun p:X×UnitSphere d=>sphereKernelMap (K p.1) p.2):=by
    unfold sphereKernelMap sphereVecToLp
    exact (ContinuousMap.toLp 2 (sphereProb d) ℝ : C(UnitSphere d,Space d)→L[ℝ]SphereVectorL2 d).continuous.comp
      (continuous_eval.comp ((ContinuousMap.continuous_curry.comp (hK.comp continuous_fst)).prodMk continuous_snd))
  have hc:Continuous (fun x=>sphereKernelOutput (K x) q):=
    ContinuousMap.continuous_of_continuous_uncurry _ (continuous_const.inner h)
  exact (ContinuousMap.toLp 2 (sphereProb d) ℝ : C(UnitSphere d,ℝ)→L[ℝ]SphereL2 d).continuous.comp hc

#print axioms sphereKernelLp_pair
#print axioms sphereKernelLp_param_cont
end
end R248.Actual
