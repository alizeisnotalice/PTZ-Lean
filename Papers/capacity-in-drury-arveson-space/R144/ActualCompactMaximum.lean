import R144.ActualCompactCharges

namespace R144.Actual
open MeasureTheory Set Filter
open scoped BigOperators ENNReal InnerProductSpace
noncomputable section
set_option maxHeartbeats 2100000
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable [MeasurableSpace H] [BorelSpace H] [TopologicalSpace.SeparableSpace H]

lemma compact_scaled_atomic_valid {F:Set (Ball H)} (hF:IsCompact F)
    (μ:Measure F) [IsFiniteMeasure μ] {S:Finset (Ball H)} {w:Ball H→ℝ}
    (hS:(S:Set (Ball H))⊆F) {M ε:ℝ} (hM:0<M) (hε:0<ε)
    (hK:∀ x∈F,‖kernelVector x‖≤M) (happrox:‖atomicVector S w-chargeVector μ‖≤ε)
    (hU:∀ x:F,chargePotential μ x.val≤1):
    ∀ x∈S,atomicPotential S (fun z=>(1/(1+M*ε))*w z) x≤1:=by
  intro x hx
  have herr:|atomicPotential S w x-chargePotential μ x|≤M*ε:=
    (charge_approx_error hF μ happrox x).trans (mul_le_mul_of_nonneg_right (hK x (hS hx)) hε.le)
  have hpot:atomicPotential S w x≤1+M*ε:=by
    linarith [hU ⟨x,hS hx⟩,(abs_le.mp herr).2]
  rw [atomicPotential_scale,one_div_mul_eq_div]
  exact (div_le_one (by positivity)).mpr hpot

/-- Genuine compact positive measure box estimate in its subtype
representation, for every ball point and every positive radius. -/
theorem actual_measure_box_subtype {F:Set (Ball H)} (hF:IsCompact F)
    (lam:Measure F) [IsFiniteMeasure lam]
    (hU:∀ x:F,chargePotential lam x.val≤1) (x:Ball H) {s:ℝ} (hs:0<s):
    lam.real {z:F|Δ x.val z.val.val<s}≤81*s:=by
  classical
  let A:Set F:={z|Δ x.val z.val.val<s}
  let T:Set (Ball H):={z|z∈F ∧ Δ x.val z.val<s}
  have hA:MeasurableSet A:=by
    unfold A Δ
    exact measurableSet_lt (by fun_prop) measurable_const
  let μ:=lam.restrict A
  have hT:∀ᵐ z∂μ,z.val∈T:=by
    filter_upwards [ae_restrict_mem hA] with z hz
    exact ⟨z.property,hz⟩
  have hU':∀ z:F,chargePotential μ z.val≤1:=
    fun z=>(chargePotential_mono hF Measure.restrict_le_self _).trans (hU z)
  obtain ⟨M,hM,hK⟩:=compact_kernel_bound hF
  have hδ:∀ ε:ℝ,0<ε→lam.real A≤81*s*(1+M*ε):=by
    intro ε hε
    obtain ⟨S,w,hS,hw,hm,happrox⟩:=compact_charge_approx hF μ T hT hε
    have hSF:(S:Set (Ball H))⊆F:=fun z hz=>(hS hz).1
    have hscaled:=compact_scaled_atomic_valid hF μ hSF hM hε hK happrox.le hU'
    have hpos:0<1+M*ε:=by positivity
    have hbox:=atomic_box_mass (w:=fun z=>(1/(1+M*ε))*w z)
      (fun z hz=>mul_nonneg (one_div_nonneg.mpr hpos.le) (hw z hz)) hscaled x hs
    have he:S.filter (fun z=>Δ x.val z.val<s)=S:=Finset.filter_true_of_mem (fun z hz=>(hS hz).2)
    rw [he,atomicMass_scale,hm,one_div_mul_eq_div,chargeMass,measureReal_restrict_apply_univ] at hbox
    exact (div_le_iff₀ hpos).mp hbox
  change lam.real A≤81*s
  apply le_of_forall_pos_le_add
  intro η hη
  let ε:=η/(81*s*M+1)
  have hε:0<ε:=by dsimp [ε];positivity
  have hsmall:81*s*M*ε≤η:=by
    dsimp [ε]
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  linarith [hδ ε hε]

/-- Genuine weak maximum principle for all finite positive compact
charges, including nonatomic ones, via same-mass actual approximation. -/
theorem actual_measure_maximum_subtype {F:Set (Ball H)} (hF:IsCompact F)
    (lam:Measure F) [IsFiniteMeasure lam]
    (hU:∀ x:F,chargePotential lam x.val≤1) (x:Ball H):
    chargePotential lam x≤1440:=by
  classical
  obtain ⟨M,hM,hK⟩:=compact_kernel_bound hF
  have hδ:∀ ε:ℝ,0<ε→chargePotential lam x≤1440*(1+M*ε)+‖kernelVector x‖*ε:=by
    intro ε hε
    obtain ⟨S,w,hS,hw,hm,happrox⟩:=compact_charge_approx hF lam F
      (ae_of_all _ fun z=>z.property) hε
    have hscaled:=compact_scaled_atomic_valid hF lam hS hM hε hK happrox.le hU
    have hpos:0<1+M*ε:=by positivity
    have hmax:=actual_atomic_weak_max (w:=fun z=>(1/(1+M*ε))*w z)
      (fun z hz=>mul_nonneg (one_div_nonneg.mpr hpos.le) (hw z hz)) hscaled x
    rw [atomicPotential_scale,one_div_mul_eq_div,div_le_iff₀ hpos] at hmax
    have herr:=charge_approx_error hF lam happrox.le x
    linarith [(abs_le.mp herr).1]
  apply le_of_forall_pos_le_add
  intro η hη
  let ε:=η/(1440*M+‖kernelVector x‖+1)
  have hε:0<ε:=by dsimp [ε];positivity
  have hsmall:(1440*M+‖kernelVector x‖)*ε≤η:=by
    dsimp [ε]
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith
  linarith [hδ ε hε]

/-- Transfer subtype formulation to the literal ambient finite Borel
measure supported on the compact set. -/
def ambientPotential (lam:Measure (Ball H)) (x:Ball H):ℝ:=∫ z,R x.val z.val ∂lam

lemma charge_subtype_map {F:Set (Ball H)} (hF:IsCompact F)
    (lam:Measure (Ball H)) (hSupp:lam Fᶜ=0):
    (lam.comap ((↑):F→Ball H)).map ((↑):F→Ball H)=lam:=by
  rw [map_comap_subtype_coe hF.isClosed.measurableSet,Measure.restrict_eq_self_of_ae_mem]
  exact ae_iff.mpr hSupp

lemma ambientPotential_subtype {F:Set (Ball H)} (hF:IsCompact F)
    (lam:Measure (Ball H)) (hSupp:lam Fᶜ=0) (x:Ball H):
    ambientPotential lam x=chargePotential (lam.comap ((↑):F→Ball H)) x:=by
  unfold ambientPotential chargePotential
  conv_lhs => rw [←charge_subtype_map hF lam hSupp]
  rw [(MeasurableEmbedding.subtype_coe hF.isClosed.measurableSet).integral_map]


theorem actual_measure_box {F:Set (Ball H)} (hF:IsCompact F)
    (lam:Measure (Ball H)) [IsFiniteMeasure lam] (hSupp:lam Fᶜ=0)
    (hU:∀ x∈F,ambientPotential lam x≤1) (x:Ball H) {s:ℝ} (hs:0<s):
    lam.real {z|Δ x.val z.val<s}≤81*s:=by
  let μ:=lam.comap ((↑):F→Ball H)
  have hU':∀ z:F,chargePotential μ z.val≤1:=by
    intro z
    rw [←ambientPotential_subtype hF lam hSupp]
    exact hU z.val z.property
  rw [←charge_subtype_map hF lam hSupp,measureReal_def,Measure.map_apply measurable_subtype_coe]
  · exact actual_measure_box_subtype hF μ hU' x hs
  · unfold Δ
    exact measurableSet_lt (by fun_prop) measurable_const

theorem actual_measure_maximum {F:Set (Ball H)} (hF:IsCompact F)
    (lam:Measure (Ball H)) [IsFiniteMeasure lam] (hSupp:lam Fᶜ=0)
    (hU:∀ x∈F,ambientPotential lam x≤1) (x:Ball H):
    ambientPotential lam x≤1440:=by
  rw [ambientPotential_subtype hF lam hSupp]
  apply actual_measure_maximum_subtype hF
  intro z
  rw [←ambientPotential_subtype hF lam hSupp]
  exact hU _ z.property

end
end R144.Actual
