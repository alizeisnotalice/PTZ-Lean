import R407.GPPWKestenPoly
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
namespace R407
open scoped BigOperators InnerProductSpace
open MeasureTheory Polynomial Filter Topology
noncomputable section

def gppwSpectrumInterval : Set ℝ := Set.Icc (-4) 4
instance : CompactSpace gppwSpectrumInterval := isCompact_iff_compactSpace.mp isCompact_Icc
lemma gppw_spectrum_subset : spectrum ℝ gppwAdjacency ⊆ gppwSpectrumInterval := by
  intro x hx
  have ho : ‖(1:GPPWOp)‖≤1 := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (by intro x; simp)
  have h := spectrum.norm_le_norm_mul_of_mem hx
  have h' : ‖x‖≤4 := h.trans (by nlinarith [mul_nonneg (norm_nonneg gppwAdjacency) (sub_nonneg.mpr ho),gppw_adj_norm_le])
  rw [Real.norm_eq_abs,abs_le] at h'
  exact h'

def gppwCFC : C(gppwSpectrumInterval,ℝ) →⋆ₐ[ℝ] GPPWOp :=
  cfcHomSuperset (show IsSelfAdjoint gppwAdjacency from gppw_adjacency_star) gppw_spectrum_subset

lemma gppwCFC_cont : Continuous gppwCFC := cfcHomSuperset_continuous _ _
lemma gppwCFC_polynomial (q:ℝ[X]) :
    gppwCFC (Polynomial.toContinuousMapOnAlgHom gppwSpectrumInterval q) =
      aeval gppwAdjacency q := by
  rw [← cfc_polynomial q gppwAdjacency (show IsSelfAdjoint gppwAdjacency from gppw_adjacency_star),cfc_apply _ _ (show IsSelfAdjoint gppwAdjacency from gppw_adjacency_star) q.continuous.continuousOn]
  rfl

def gppwTraceLinear : GPPWOp →ₗ[ℝ] ℝ where
  toFun A := (groupVectorTrace A).re
  map_add' A B := by
    unfold groupVectorTrace
    simp [inner_add_right]
  map_smul' c A := by
    unfold groupVectorTrace
    rw [ContinuousLinearMap.smul_apply]
    change (⟪(deltaIdentity : GroupHilbert FreeRankTwo),(c:ℂ) • A deltaIdentity⟫_ℂ).re = c*(⟪(deltaIdentity : GroupHilbert FreeRankTwo), A deltaIdentity⟫_ℂ).re
    rw [inner_smul_right,Complex.mul_re]
    simp

lemma gppwTrace_cont : Continuous gppwTraceLinear := by
  change Continuous (fun A:GPPWOp => (groupVectorTrace A).re)
  unfold groupVectorTrace
  exact Complex.continuous_re.comp (continuous_const.inner
    ((ContinuousLinearMap.apply ℂ (GroupHilbert FreeRankTwo) deltaIdentity).continuous))

def gppwIntLinear (μ:Measure gppwSpectrumInterval) [IsFiniteMeasure μ] :
    C(gppwSpectrumInterval,ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ x,f x ∂μ
  map_add' f g := by
    exact integral_add
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  map_smul' c f := integral_smul c (fun x=>f x)

def gppwIntCLM (μ:Measure gppwSpectrumInterval) [IsFiniteMeasure μ] :
    C(gppwSpectrumInterval,ℝ) →L[ℝ] ℝ :=
  (gppwIntLinear μ).mkContinuous (μ.real Set.univ) (fun f=>by
    change ‖∫ x,f x ∂μ‖≤_
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall (ContinuousMap.norm_coe_le_norm f)))

/-- Moment identification for genuine CFC of the actual adjacency operator.
The scalar measure hypothesis will be discharged by the explicit Kesten density. -/
theorem gppw_trace_from_moments
    (μ:Measure gppwSpectrumInterval) [IsFiniteMeasure μ]
    (hm:∀ n:ℕ, (∫ x,(gppwQ n).eval (x:ℝ) ∂μ) = if n=0 then 1 else 0)
    (f:C(gppwSpectrumInterval,ℝ)) :
    (groupVectorTrace (gppwCFC f)).re = ∫ x,f x ∂μ := by
  let T : C(gppwSpectrumInterval,ℝ) →ₗ[ℝ] ℝ :=
    gppwTraceLinear.comp gppwCFC.toAlgHom.toLinearMap-gppwIntLinear μ
  let A := Polynomial.toContinuousMapOnAlgHom gppwSpectrumInterval
  let U := T.comp A.toLinearMap
  have hQ (n:ℕ):gppwQ n ∈ LinearMap.ker U := by
    change (groupVectorTrace (gppwCFC (A (gppwQ n)))).re - (∫ x,(gppwQ n).eval (x:ℝ) ∂μ)=0
    rw [gppwCFC_polynomial,gppwQ_aeval,gppwRadial_trace,hm]
    split_ifs <;> norm_num
  have hker : Submodule.span ℝ (Set.range gppwQ) ≤ LinearMap.ker U :=
    Submodule.span_le.mpr (by rintro _ ⟨n,rfl⟩; exact hQ n)
  rw [gppwQ_span] at hker
  have hc : IsClosed {f:C(gppwSpectrumInterval,ℝ)| T f=0} := by
    apply isClosed_eq _ continuous_const
    change Continuous (fun f:C(gppwSpectrumInterval,ℝ) =>
      gppwTraceLinear (gppwCFC f) - gppwIntCLM μ f)
    exact (gppwTrace_cont.comp gppwCFC_cont).sub (gppwIntCLM μ).continuous
  have hpoly : (polynomialFunctions gppwSpectrumInterval : Set C(gppwSpectrumInterval,ℝ)) ⊆
      {f:C(gppwSpectrumInterval,ℝ)| T f=0} := by
    rintro x ⟨q,hq,rfl⟩
    exact hker (show q ∈ (⊤:Submodule ℝ ℝ[X]) from trivial)
  have hd := closure_minimal hpoly hc
  have hf : f∈closure (polynomialFunctions gppwSpectrumInterval : Set C(gppwSpectrumInterval,ℝ)) := by
    change f ∈ (polynomialFunctions gppwSpectrumInterval).topologicalClosure
    rw [polynomialFunctions.topologicalClosure]
    trivial
  have hh:=hd hf
  exact sub_eq_zero.mp hh

#print axioms gppw_trace_from_moments
end
end R407
