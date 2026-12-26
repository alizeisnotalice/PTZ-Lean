import R144.ActualComplexEnergy

namespace R144.Actual
open MeasureTheory Set Complex
open scoped BigOperators InnerProductSpace ENNReal ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [MeasurableSpace H] [BorelSpace H] [TopologicalSpace.SeparableSpace H]
local instance druryRealPos : InnerProductSpace ℝ (DruryHilbert H):=InnerProductSpace.rclikeToReal ℂ _

def rChargeVector {F:Set (Ball H)} (μ:Measure F):RealKernelHilbert H:=
  ∫ z:F,rKernelVector z.val ∂μ

lemma rChargeKernel_integrable {F:Set (Ball H)} (hF:IsCompact F)
    (μ:Measure F) [IsFiniteMeasure μ]:Integrable (fun z:F=>rKernelVector z.val) μ:=by
  letI:CompactSpace F:=isCompact_iff_compactSpace.mp hF
  exact (rKernelVector_continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma rChargeEval {F:Set (Ball H)} (hF:IsCompact F) (μ:Measure F) [IsFiniteMeasure μ] (x:Ball H):
    rKernelEval (rChargeVector μ) x=(chargePotential μ x:ℂ):=by
  unfold rKernelEval rChargeVector chargePotential
  rw [←integral_inner (rChargeKernel_integrable hF μ) (rKernelVector x)]
  simp_rw [rKernelVector_inner,RK,integral_complex_ofReal]

lemma chargeEnergy_identity {F:Set (Ball H)} (hF:IsCompact F) (μ:Measure F) [IsFiniteMeasure μ]:
    ‖chargeVector μ‖^2=∫ x:F,chargePotential μ x.val ∂μ:=by
  rw [←real_inner_self_eq_norm_sq]
  have h:∀ x:F,chargePotential μ x.val=⟪kernelVector x.val,chargeVector μ⟫_ℝ:=by
    intro x
    rw [chargePotential_eval hF μ]
    rfl
  simp_rw [h]
  rw [show (fun x:F=>⟪kernelVector x.val,chargeVector μ⟫_ℝ)=
      fun x=>⟪chargeVector μ,kernelVector x.val⟫_ℝ from funext (fun x=>real_inner_comm _ _)]
  rw [integral_inner (chargeKernel_integrable hF μ)]
  rfl

lemma rChargeEnergy_identity {F:Set (Ball H)} (hF:IsCompact F) (μ:Measure F) [IsFiniteMeasure μ]:
    ‖rChargeVector μ‖^2=∫ x:F,chargePotential μ x.val ∂μ:=by
  have h:=actual_double_inner_integral μ (fun z:F=>rKernelVector z.val) (rChargeKernel_integrable hF μ)
  simp_rw [rKernelVector_inner,RK,integral_complex_ofReal] at h
  unfold rChargeVector chargePotential
  exact_mod_cast h

theorem rChargeEnergy_eq_D {F:Set (Ball H)} (hF:IsCompact F) (μ:Measure F) [IsFiniteMeasure μ]:
    ‖rChargeVector μ‖^2=‖chargeVector μ‖^2:=by
  rw [rChargeEnergy_identity hF μ,chargeEnergy_identity hF μ]

theorem probabilityCapacity_le_two {F:Set (Ball H)} (hF:IsCompact F) (hne:F.Nonempty):
    0<probabilityCapacity F ∧ probabilityCapacity F≤2:=by
  obtain ⟨p,hp,hmin,hU,hp0,hcap⟩:=exists_hull_projection hne
  have hlow:=closedKernelHull_norm_lower hp
  rw [actual_capacity_eq_hull hF,hcap]
  exact ⟨inv_pos.mpr hp0,(inv_le_comm₀ hp0 (by norm_num)).mpr (by norm_num;exact hlow)⟩

/-- Every actual compact probability's energy, not only the infimum,
is approximated by actual finite-support probability energies. -/
theorem actual_atomic_probability_energy_approx {F:Set (Ball H)} (hF:IsCompact F)
    (ν:Measure F) [IsProbabilityMeasure ν] {ε:ℝ} (hε:0<ε):
    ∃ (S:Finset (Ball H)) (hS:(S:Set (Ball H))⊆F) (w:Ball H→ℝ),
      (∀ z∈S,0≤w z) ∧ atomicMass S w=1 ∧
      IsProbabilityMeasure (atomicLaw S hS w) ∧
      |probEnergy F (atomicLaw S hS w)-probEnergy F ν|<ε:=by
  let p:=chargeVector ν
  let δ:=min 1 (ε/(2*‖p‖+1))
  have hδ:0<δ:=lt_min one_pos (by positivity)
  obtain ⟨S,w,hS,hw,hm,happrox⟩:=compact_charge_approx hF ν F (ae_of_all _ fun z=>z.property) hδ
  have hm':atomicMass S w=1:=by simpa [chargeMass] using hm
  let τ:=atomicLaw S hS w
  letI:IsProbabilityMeasure τ:=atomicLaw_probability hS hw hm'
  refine ⟨S,hS,w,hw,hm',inferInstance,?_⟩
  let q:=atomicVector S w
  have heq:probEnergy F τ=‖q‖^2:=by rw [actual_probability_energy hF τ,show τ=atomicLaw S hS w from rfl,atomicLaw_barycenter hS hw]
  have hep:probEnergy F ν=‖p‖^2:=actual_probability_energy hF ν
  change ‖q-p‖<δ at happrox
  have h1:‖q‖≤‖p‖+1:=(norm_le_insert' q p).trans (by linarith [happrox.trans_le (min_le_left _ _)])
  have h2:|‖q‖-‖p‖|≤‖q-p‖:=abs_norm_sub_norm_le _ _
  change |probEnergy F τ-probEnergy F ν|<ε
  rw [heq,hep,show ‖q‖^2-‖p‖^2=(‖q‖-‖p‖)*(‖q‖+‖p‖) by ring,abs_mul,abs_of_nonneg (show 0≤‖q‖+‖p‖ by positivity)]
  calc
    _≤‖q-p‖*(‖q‖+‖p‖):=mul_le_mul_of_nonneg_right h2 (by positivity)
    _≤‖q-p‖*(2*‖p‖+1):=mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _<δ*(2*‖p‖+1):=mul_lt_mul_of_pos_right happrox (by positivity)
    _≤ε:=by
      have H:=mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (ε/(2*‖p‖+1))) (show 0≤2*‖p‖+1 by positivity)
      rw [div_mul_cancel₀ _ (by positivity : (2*‖p‖+1)≠0)] at H
      exact H

end
end R144.Actual
