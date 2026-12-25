import R407.GPPWSeriesLimit
import R407.GPPWScale
namespace R407
open MeasureTheory Filter Topology
noncomputable section

/-- Any strict scalar resolvent ratio gives a genuine finite free-group
Fourier polynomial with the strict corresponding actual tracial norm ratio.
There is no limit object substituted for the finite witness. -/
theorem gppw_finite_witness_from_energy_ratio {p C:ℝ} (hp:0<p) (hC:0≤C) (z:ℂ)
    (hz:‖z‖<1) (hiz:‖Complex.I*z‖<1)
    (hE:C^p*(∫ θ in (0:ℝ)..Real.pi,‖gppwResolvent z θ‖^p*gppwWeight θ) <
      ∫ θ in (0:ℝ)..Real.pi,‖gppwResolvent (Complex.I*z) θ‖^p*gppwWeight θ) :
    ∃ f:FreeRankTwo→₀ℂ,
      C*groupCoreLp p f < groupCoreLp p (fourierCoefficients (freePhaseSymbol Complex.I) f) := by
  have hN (v:ℂ):0 ≤ ∫ θ in (0:ℝ)..Real.pi,‖gppwResolvent v θ‖^p*gppwWeight θ := by
    apply intervalIntegral.integral_nonneg Real.pi_pos.le
    intro θ hθ
    exact mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (gppwWeight_nonneg _)
  have hstrict:=gppw_ratio_normalize hp hC (hN z) (hN (Complex.I*z)) gppwWeightMass_pos hE
  have hlim1 := (gppwSeriesLp_limit hp hz).const_mul C
  have hlim2 := gppwSeriesLp_limit hp hiz
  obtain ⟨N,hN⟩:=(hlim1.eventually_lt hlim2 hstrict).exists
  refine ⟨gppwSeriesCoeffs (N+3) z,?_⟩
  rw [gppwSeries_phase]
  exact hN

#print axioms gppw_finite_witness_from_energy_ratio
end
end R407
