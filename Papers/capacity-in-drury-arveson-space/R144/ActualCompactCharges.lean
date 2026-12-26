import R144.ActualRComparison

/-! Approximate any finite compact positive charge, including a restricted
charge, by genuine finite kernel convex combinations of the same mass.
This allows the already proved atomic maximum and box lemmas to pass to
all actual Borel measures without requiring a discrete-support hypothesis. -/
namespace R144.Actual
open MeasureTheory Set Filter Complex
open scoped BigOperators ComplexConjugate InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 2000000
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [MeasurableSpace H] [BorelSpace H] [TopologicalSpace.SeparableSpace H]
local instance druryRealCharge : InnerProductSpace ℝ (DruryHilbert H):=InnerProductSpace.rclikeToReal ℂ _

def chargeMass {F:Set (Ball H)} (μ:Measure F):ℝ:=μ.real univ
def chargeVector {F:Set (Ball H)} (μ:Measure F):DruryHilbert H:=∫ z:F,kernelVector z.val ∂μ
def chargePotential {F:Set (Ball H)} (μ:Measure F) (x:Ball H):ℝ:=∫ z:F,R x.val z.val.val ∂μ

lemma chargeKernel_integrable {F:Set (Ball H)} (hF:IsCompact F) (μ:Measure F) [IsFiniteMeasure μ]:
    Integrable (fun z:F=>kernelVector z.val) μ:=by
  letI:CompactSpace F:=isCompact_iff_compactSpace.mp hF
  exact (kernelVector_continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma chargePotential_eval {F:Set (Ball H)} (hF:IsCompact F) (μ:Measure F) [IsFiniteMeasure μ] (x:Ball H):
    chargePotential μ x=(druryEval (chargeVector μ) x).re:=by
  unfold chargePotential chargeVector
  have h:=integral_inner (𝕜:=ℝ) (chargeKernel_integrable hF μ) (kernelVector x)
  convert h using 1
  congr 1
  funext z
  change R x.val z.val.val=(⟪kernelVector x,kernelVector z.val⟫_ℂ).re
  rw [kernelVector_inner]
  rfl

lemma chargePotential_integrable {F:Set (Ball H)} (hF:IsCompact F) (μ:Measure F) [IsFiniteMeasure μ] (x:Ball H):
    Integrable (fun z:F=>R x.val z.val.val) μ:=by
  letI:CompactSpace F:=isCompact_iff_compactSpace.mp hF
  have hcont:Continuous (fun z:F=>R x.val z.val.val):=
    Complex.continuous_re.comp (continuous_K.comp (continuous_const.prodMk continuous_subtype_val))
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma chargePotential_mono {F:Set (Ball H)} (hF:IsCompact F)
    {lam μ:Measure F} [IsFiniteMeasure μ] (h:lam≤μ) (x:Ball H):
    chargePotential lam x≤chargePotential μ x:=
  integral_mono_measure h (ae_of_all _ fun z=>R_nonneg x.property z.val.property)
    (chargePotential_integrable hF μ x)

theorem compact_charge_approx {F:Set (Ball H)} (hF:IsCompact F)
    (μ:Measure F) [IsFiniteMeasure μ] (T:Set (Ball H)) (hT:∀ᵐ z∂μ,z.val∈T)
    {ε:ℝ} (hε:0<ε):
    ∃ (S:Finset (Ball H)) (w:Ball H→ℝ),
      (S:Set (Ball H))⊆T ∧ (∀ z∈S,0≤w z) ∧ atomicMass S w=chargeMass μ ∧
      ‖atomicVector S w-chargeVector μ‖<ε:=by
  classical
  by_cases hz:μ=0
  · subst μ
    exact ⟨∅,fun _=>0,by simp,by simp,by simp [atomicMass,chargeMass],by simpa [atomicVector,chargeVector] using hε⟩
  letI:NeZero μ:=⟨hz⟩
  let m:=chargeMass μ
  have hm : 0 < m :=ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top _ _)
  let ν : Measure F :=(μ univ)⁻¹•μ
  letI : IsProbabilityMeasure ν :=inferInstance
  let p:=chargeVector ν
  have hp:p∈closedKernelHull T:=by
    apply Convex.integral_mem (convex_convexHull _ _).closure isClosed_closure
    · have ha:∀ᵐ z∂ν,z.val∈T:=Measure.ae_smul_measure hT _
      exact ha.mono (fun z hz=>subset_closure (subset_convexHull ℝ _ ⟨z.val,hz,rfl⟩))
    · exact chargeKernel_integrable hF ν
  obtain ⟨q,hq,hd⟩:=Metric.mem_closure_iff.mp hp (ε/(m+1)) (by positivity)
  obtain ⟨S,hS,hq⟩:=convexHull_kernel_finite hq
  obtain ⟨w,hw,hs,hq⟩:=hull_iff_weights.mp hq
  refine ⟨S,fun z=>m*w z,hS,fun z hz=>mul_nonneg hm.le (hw z hz),?_,?_⟩
  · rw [atomicMass_scale,hs,mul_one]
  have hmp:m•p=chargeVector μ:=by
    unfold p chargeVector ν
    rw [integral_smul_measure,ENNReal.toReal_inv,←mul_smul]
    change (m*m⁻¹)•_ = _
    rw [mul_inv_cancel₀ hm.ne',one_smul]
  rw [atomicVector_scale,hq,←hmp]
  change ‖m•q-m•p‖<ε
  rw [←smul_sub,norm_smul,Real.norm_of_nonneg hm.le]
  have hd':‖q-p‖<ε/(m+1):=by rwa [dist_comm,dist_eq_norm] at hd
  have hmul:=mul_lt_mul_of_pos_left hd' hm
  apply hmul.trans_le
  rw [←mul_div_assoc,div_le_iff₀ (by positivity : 0 < m + 1)]
  nlinarith [mul_nonneg hε.le hm.le]

/-- True weak pointwise approximation bound, for every ball point. -/
lemma charge_approx_error {F:Set (Ball H)} (hF:IsCompact F) (μ:Measure F) [IsFiniteMeasure μ]
    {S:Finset (Ball H)} {w:Ball H→ℝ} {ε:ℝ}
    (h:‖atomicVector S w-chargeVector μ‖≤ε) (x:Ball H):
    |atomicPotential S w x-chargePotential μ x|≤‖kernelVector x‖*ε:=by
  rw [←atomicEval,chargePotential_eval hF μ x]
  change |(⟪kernelVector x,atomicVector S w⟫_ℂ).re-(⟪kernelVector x,chargeVector μ⟫_ℂ).re|≤_
  rw [←Complex.sub_re,←inner_sub_right]
  exact ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _))

lemma compact_kernel_bound {F:Set (Ball H)} (hF:IsCompact F):
    ∃ M:ℝ,0<M ∧ ∀ x∈F,‖kernelVector x‖≤M:=by
  obtain ⟨B,hB⟩:=hF.bddAbove_image kernelVector_continuous.norm.continuousOn
  exact ⟨max 1 B,lt_of_lt_of_le zero_lt_one (le_max_left _ _),fun x hx=>(hB ⟨x,hx,rfl⟩).trans (le_max_right _ _)⟩

end
end R144.Actual
