import R407.GPPWResolventEnergy
import R407.GPPWSeriesLimit
import R407.GPPWPhaseSchur
import R407.GPPWScale
import R407.GPPWFiniteWitness
import R407.GPPWEnergyComparison
import R407.GPPWScalarRatio
namespace R407
open Filter Topology MeasureTheory
noncomputable section

lemma gppw_energy_exponent {p r:ℝ} (hp:0<p) (hpr:p≤r) {z:ℂ} (hz:‖z‖<1):
    gppwEnergy p z ≤ gppwWeightMass+gppwEnergy r z :=
  gppw_integral_exponent_comparison hp hpr hz

lemma gppw_imag_energy_neg (p ρ:ℝ):
    gppwEnergy p (-Complex.I*(ρ:ℂ)) = gppwEnergy p (Complex.I*(ρ:ℂ)) :=
  gppw_integral_imag_neg p ρ

lemma gppw_energy_ratio_lt_two {p C:ℝ} (hp:1<p) (hp2:p<2) (hC:0≤C):
    ∃ ε:ℝ,0<ε ∧ ε<1/2 ∧
      C^p*gppwEnergy p ((1-ε:ℝ):ℂ) < gppwEnergy p (Complex.I*((1-ε:ℝ):ℂ)) := by
  apply gppw_scalar_ratio_lt_two gppwEnergy gppwWeightMass gppwWeightMass_pos
    (fun hp hpr he he2=>gppw_energy_exponent hp hpr (gppw_real_z_norm he he2))
    (fun hr he he2=>gppw_real_energy_upper hr he he2)
    (fun hp he he2=>gppw_imag_energy_lower hp he he2) hp hp2 hC

lemma gppw_energy_ratio_gt_two {p C:ℝ} (hp:2<p) (hC:0≤C):
    ∃ ε:ℝ,0<ε ∧ ε<1/2 ∧
      C^p*gppwEnergy p (-Complex.I*((1-ε:ℝ):ℂ)) < gppwEnergy p ((1-ε:ℝ):ℂ) := by
  apply gppw_scalar_ratio_gt_two gppwEnergy _ (fun hp he he2=>gppw_real_energy_lower hp he he2) hp hC
  intro p ε hp he he2
  rw [gppw_imag_energy_neg]
  exact gppw_imag_energy_upper hp he he2

/-- Genuine radial finite-polynomial witnesses to the fixed phase
Fourier unboundedness, using actual group-CFC trace p expressions. -/
theorem gppw_actual_FourierCoreUnbounded (p:ℝ) (hp:1<p) (hp2:p≠2) :
    FourierCoreUnbounded p (freePhaseSymbol Complex.I) := by
  intro C hC
  have hp0:0<p:=by linarith
  have hZ : ∃ z:ℂ,‖z‖<1 ∧ ‖Complex.I*z‖<1 ∧
      C^p*gppwEnergy p z < gppwEnergy p (Complex.I*z) := by
    rcases lt_or_gt_of_ne hp2 with h | h
    · obtain ⟨ε,he,he2,hE⟩:=gppw_energy_ratio_lt_two hp h hC
      exact ⟨((1-ε:ℝ):ℂ),gppw_real_z_norm he he2,gppw_imag_z_norm he he2,hE⟩
    · obtain ⟨ε,he,he2,hE⟩:=gppw_energy_ratio_gt_two h hC
      have hz : Complex.I*(-Complex.I*((1-ε:ℝ):ℂ))=((1-ε:ℝ):ℂ) := by
        rw [←mul_assoc,mul_neg,Complex.I_mul_I,neg_neg,one_mul]
      refine ⟨-Complex.I*((1-ε:ℝ):ℂ),?_,?_,?_⟩
      · rw [norm_mul,norm_neg,Complex.norm_I,one_mul]
        exact gppw_real_z_norm he he2
      · rw [hz]; exact gppw_real_z_norm he he2
      · rwa [hz]
  obtain ⟨z,hz,hiz,hE⟩:=hZ
  exact gppw_finite_witness_from_energy_ratio hp0 hC z hz hiz hE

theorem gppw_actual_free_separation_at_i (p:ℝ) (hp:1<p) (hp2:p≠2) :
    SchurCoreCbBounded p (freePhaseSymbol Complex.I) ∧
      FourierCoreUnbounded p (freePhaseSymbol Complex.I) :=
  ⟨gppw_actual_SchurCoreCbBounded p hp,gppw_actual_FourierCoreUnbounded p hp hp2⟩

#print axioms gppw_actual_FourierCoreUnbounded
#print axioms gppw_actual_free_separation_at_i
end
end R407
