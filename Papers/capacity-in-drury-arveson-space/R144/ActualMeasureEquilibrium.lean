import R144.ActualPositiveEnergy

namespace R144.Actual
open MeasureTheory Set Filter Complex
open scoped BigOperators InnerProductSpace ENNReal ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [MeasurableSpace H] [BorelSpace H] [TopologicalSpace.SeparableSpace H]
local instance druryRealEq : InnerProductSpace ℝ (DruryHilbert H):=InnerProductSpace.rclikeToReal ℂ _

/-- Every actual minimizing probability has the same nearest closed-hull
barycenter, hence the projection inequality, not just the selected minimizer. -/
theorem minimizing_probability_projection {E:Set (Ball H)} (hE:IsCompact E) (hne:E.Nonempty)
    (ν:Measure E) [IsProbabilityMeasure ν] (hmin:IsLeast (energySet E) (probEnergy E ν)):
    (∀ x∈E,‖barycenter E ν‖^2≤(druryEval (barycenter E ν) x).re) ∧
      0<‖barycenter E ν‖^2 ∧ probabilityCapacity E=(‖barycenter E ν‖^2)⁻¹:=by
  obtain ⟨p,hp,hpmin,hpU,hp0,hpcap⟩:=exists_hull_projection hne
  obtain ⟨τ,hτ,hbar⟩:=exists_probability_barycenter hE hp
  letI:=hτ
  let q:=barycenter E ν
  have hq:q∈closedKernelHull E:=barycenter_mem_closedHull hE ν
  have hle:‖q‖^2≤‖p‖^2:=by
    have hh:=hmin.2 (show probEnergy E τ∈energySet E from ⟨τ,hτ,rfl⟩)
    rw [actual_probability_energy hE ν,actual_probability_energy hE τ,hbar] at hh
    exact hh
  have hge:‖p‖^2≤‖q‖^2:=pow_le_pow_left₀ (norm_nonneg _) (hpmin q hq) 2
  have he:‖q‖^2=‖p‖^2:=le_antisymm hle hge
  have hi:‖p‖^2≤⟪p,q⟫_ℝ:=by
    have Hint:Integrable (fun x:E=>⟪p,kernelVector x.val⟫_ℝ) ν:=
      (kernel_integrable_compact hE ν).const_inner p
    have H:=integral_mono (integrable_const (‖p‖^2)) Hint
      (fun x:E=>by
        change ‖p‖^2≤(⟪p,kernelVector x.val⟫_ℂ).re
        change ‖p‖^2≤RCLike.re (⟪p,kernelVector x.val⟫_ℂ)
        rw [inner_re_symm (𝕜:=ℂ)]
        exact hpU x.val x.property)
    rw [integral_const,measureReal_univ_eq_one,one_smul,integral_inner (kernel_integrable_compact hE ν)] at H
    exact H
  have hpq:p=q:=by
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have H:=norm_sub_sq_real p q
    rw [he] at H
    nlinarith [sq_nonneg ‖p-q‖]
  change (∀ x∈E,‖q‖^2≤(druryEval q x).re) ∧ 0<‖q‖^2 ∧ probabilityCapacity E=(‖q‖^2)⁻¹
  rw [←hpq,actual_capacity_eq_hull hE,hpcap]
  exact ⟨hpU,hp0,rfl⟩

def equilibriumCharge {E:Set (Ball H)} (ν:Measure E):Measure E:=
  ENNReal.ofReal (probabilityCapacity E) • ν

/-- Topological support of a positive measure: every open neighborhood
has nonzero measure. This fixes the exact original meaning. -/
def actualMeasureSupport {X:Type*} [TopologicalSpace X] [MeasurableSpace X] (μ:Measure X):Set X:=
  {x|∀ U:Set X,IsOpen U→x∈U→μ U≠0}

def equilibriumAmbient {E:Set (Ball H)} (ν:Measure E):Measure (Ball H):=
  (equilibriumCharge ν).map ((↑):E→Ball H)

lemma chargePotential_scale {E:Set (Ball H)} (ν:Measure E) (c:ℝ) (hc:0≤c) (x:Ball H):
    chargePotential (ENNReal.ofReal c • ν) x=c*chargePotential ν x:=by
  unfold chargePotential
  rw [integral_smul_measure,ENNReal.toReal_ofReal hc,smul_eq_mul]

lemma chargePotential_continuous {E:Set (Ball H)} (hE:IsCompact E) (μ:Measure E) [IsFiniteMeasure μ]:
    Continuous (chargePotential μ):=by
  have he:chargePotential μ=(fun x=>(druryEval (chargeVector μ) x).re):=funext (chargePotential_eval hE μ)
  rw [he]
  exact Complex.continuous_re.comp (druryEval_continuous _)

lemma chargePotential_map {E:Set (Ball H)} (hE:IsCompact E) (μ:Measure E) (x:Ball H):
    ambientPotential (μ.map ((↑):E→Ball H)) x=chargePotential μ x:=by
  unfold ambientPotential chargePotential
  rw [(MeasurableEmbedding.subtype_coe hE.isClosed.measurableSet).integral_map]

/-- Literal Lemma 4.1 for every minimizing Borel probability, with the
actual R-kernel vector norm and ambient topological support. -/
theorem actual_equilibrium_measure {E:Set (Ball H)} (hE:IsCompact E) (hne:E.Nonempty)
    (ν:Measure E) [IsProbabilityMeasure ν] (hmin:IsLeast (energySet E) (probEnergy E ν)):
    let lam:=equilibriumCharge ν
    chargeMass lam=probabilityCapacity E ∧
    ‖rChargeVector lam‖^2=probabilityCapacity E ∧
    (∀ x∈E,1≤chargePotential lam x) ∧
    (∀ x∈actualMeasureSupport (equilibriumAmbient ν),chargePotential lam x=1) ∧
    (∀ x:Ball H,chargePotential lam x≤1440):=by
  dsimp only
  let c:=probabilityCapacity E
  let lam:=equilibriumCharge ν
  obtain ⟨hpU,hp0,hcap⟩:=minimizing_probability_projection hE hne ν hmin
  have hc:0<c:=by dsimp [c];rw [hcap];exact inv_pos.mpr hp0
  letI:IsFiniteMeasure lam:=by unfold lam equilibriumCharge; exact Measure.smul_finite ν ENNReal.ofReal_ne_top
  have hm:chargeMass lam=c:=by
    unfold lam equilibriumCharge chargeMass
    rw [measureReal_def,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one,ENNReal.toReal_ofReal hc.le]
  have hV:chargeVector lam=c•barycenter E ν:=by
    unfold lam equilibriumCharge chargeVector barycenter
    rw [integral_smul_measure,ENNReal.toReal_ofReal hc.le]
  have hN:‖chargeVector lam‖^2=c:=by
    rw [hV,norm_smul,Real.norm_of_nonneg hc.le,mul_pow]
    dsimp [c]
    rw [hcap]
    field_simp [hp0.ne'] <;> ring
  have hU:∀ x∈E,1≤chargePotential lam x:=by
    intro x hx
    change 1≤chargePotential (ENNReal.ofReal c•ν) x
    rw [chargePotential_scale ν c hc.le,chargePotential_eval hE ν]
    change 1≤c*(druryEval (barycenter E ν) x).re
    have h:=mul_le_mul_of_nonneg_left (hpU x hx) hc.le
    have he:c*‖barycenter E ν‖^2=1:=by dsimp [c];rw [hcap,inv_mul_cancel₀ hp0.ne']
    rwa [he] at h
  have hi:Integrable (fun x:E=>chargePotential lam x.val) lam:=by
    letI:CompactSpace E:=isCompact_iff_compactSpace.mp hE
    exact ((chargePotential_continuous hE lam).comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hae:∀ᵐ (x:E) ∂lam,chargePotential lam x.val=1:=by
    have he:(∫ x:E,chargePotential lam x.val ∂lam) = ∫ _x:E,(1:ℝ) ∂lam:=by
      rw [←chargeEnergy_identity hE lam,hN,integral_const,←chargeMass,hm,smul_eq_mul,mul_one]
    exact (integral_eq_iff_of_ae_le (integrable_const 1) hi
      (ae_of_all _ fun x:E=>hU x.val x.property)).mp he.symm |>.symm
  let A:=equilibriumAmbient ν
  have hAmeas:Measurable (chargePotential lam):=(chargePotential_continuous hE lam).measurable
  have hAeq:∀ᵐ x∂A,chargePotential lam x=1:=by
    unfold A equilibriumAmbient
    exact ((MeasurableEmbedding.subtype_coe hE.isClosed.measurableSet).ae_map_iff).mpr hae
  have hAE:∀ᵐ x∂A,x∈E:=by
    unfold A equilibriumAmbient
    exact ((MeasurableEmbedding.subtype_coe hE.isClosed.measurableSet).ae_map_iff).mpr
      (ae_of_all _ fun x:E=>x.property)
  have hS:∀ x∈actualMeasureSupport A,chargePotential lam x=1:=by
    intro x hx
    by_cases heq : chargePotential lam x=1
    · exact heq
    exfalso
    let U:Set (Ball H):={z|chargePotential lam z≠1}
    have ho:IsOpen U:=(isClosed_eq (chargePotential_continuous hE lam) continuous_const).isOpen_compl
    exact hx U ho heq (ae_iff.mp hAeq)
  let F:=E∩{x|chargePotential lam x=1}
  have hF:IsCompact F:=hE.inter_right (isClosed_eq (chargePotential_continuous hE lam) continuous_const)
  have hASupp:A Fᶜ=0:=ae_iff.mp (hAE.and hAeq)
  have hAP:∀ x,ambientPotential A x=chargePotential lam x:=fun x=>chargePotential_map hE lam x
  letI:IsFiniteMeasure A:=by unfold A equilibriumAmbient;infer_instance
  have hmax:∀ x:Ball H,chargePotential lam x≤1440:=by
    intro x
    rw [←hAP x]
    apply actual_measure_maximum hF A hASupp _ x
    intro z hz
    rw [hAP z,hz.2]
  exact ⟨hm,by rw [rChargeEnergy_eq_D hE lam,hN],hU,hS,hmax⟩

end
end R144.Actual
