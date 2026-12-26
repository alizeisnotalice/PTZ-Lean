import Directional.LocalizationEnergy
import Directional.ActualEnergyBootstrap
import Directional.ActualOrthantReceiver
namespace Directional
open MeasureTheory Set Filter Real Finset Complex R324
open scoped ENNReal NNReal Topology Classical BigOperators FourierTransform SchwartzMap RealInnerProductSpace ContDiff ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
variable {n:ℕ}

def actualPRPositiveC (n:ℕ)(p:ℝ):ℝ:=
  (((localizationEnergyC n p).toReal)^(1/localizationTheta p))^(1/p)
lemma actualPRPositiveC_ge_one (n:ℕ){p:ℝ}(hp:1<p):1≤actualPRPositiveC n p:=by
  unfold actualPRPositiveC
  have hL:1≤(localizationEnergyC n p).toReal:=by
    simpa using ENNReal.toReal_mono (localizationEnergyC_finite n hp) (localizationEnergyC_ge_one n p)
  exact Real.one_le_rpow (Real.one_le_rpow hL (div_nonneg zero_le_one (localizationTheta_pos hp).le))
    (div_nonneg zero_le_one (by linarith))

/-- Source §6 actual finite dyadic localization in an open orthant.
No Fourier-multiplier theorem, interpolation statement or finite-to-
infinite assumption is a premise. -/
theorem actual_positive_dyadic_localization (n:ℕ){p:ℝ}(hp:1<p):
    FinitePositiveLocalization (n+1) p (actualPRPositiveC n p):=by
  intro S hS hpos C hC hslice
  classical
  let W:=hS.toFinset
  have hW:(↑W:Set (DSpace n))=S:=hS.coe_toFinset
  rw [←hW]
  let L:ℝ:=(localizationEnergyC n p).toReal
  have hL:1≤L:=by
    simpa [L] using ENNReal.toReal_mono (localizationEnergyC_finite n hp) (localizationEnergyC_ge_one n p)
  refine actual_energy_bootstrap_strong W hp hC hL (localizationTheta_pos hp) (localizationTheta_le_one p) ?_
  intro A hA hEn f hf
  have hB:∀s:CoordinatePair (n+1),∀l:ℤ,AllLineEnergy (ratioSlice (coordForm s.val.1) (coordForm s.val.2) l W) p
      (ENNReal.ofReal (C^p)):=by
    intro s l
    rw [hW]
    exact allLineEnergy_of_strong _ hp hC (hslice s.val.1 s.val.2 s.property l)
  have hC1:1≤C^p:=Real.one_le_rpow hC (by linarith)
  have hA1:1≤A:=hC1.trans hA
  have hWpos:∀u∈W,∀i,0<u i:=by intro u hu;exact hpos u (by rw [←hW];exact hu)
  have H:=actual_localization_single_step W hWpos hp hEn hB
    (by simpa using ENNReal.ofReal_le_ofReal hA1)
    (by simpa using ENNReal.ofReal_le_ofReal hC1) f hf
  change _≤localizationEnergyC n p*(ENNReal.ofReal (C^p))^(localizationTheta p)*
    (ENNReal.ofReal A)^(1-localizationTheta p)*(∫⁻x,(ENNReal.ofReal (f x))^p) at H
  have he:ENNReal.ofReal L=localizationEnergyC n p:=ENNReal.ofReal_toReal (localizationEnergyC_finite n hp)
  rw [←he,ENNReal.ofReal_rpow_of_nonneg (by linarith) (localizationTheta_pos hp).le,
    ENNReal.ofReal_rpow_of_nonneg (by linarith) (sub_nonneg.mpr (localizationTheta_le_one p)),
    ←ENNReal.ofReal_mul (by linarith:0≤L),←ENNReal.ofReal_mul (by positivity:0≤L*(C^p)^(localizationTheta p))] at H
  exact H

def actualPRC (d:ℕ)(p:ℝ):ℝ:=
  (2:ℝ)^(d+2^d+1:ℕ)*actualPRPositiveC (d-1) p
theorem actual_dyadic_localization {d:ℕ}(hd:0<d){p:ℝ}(hp:1<p):
    FiniteLocalization d p (actualPRC d p):=by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hd.ne'
  simpa [actualPRC] using finiteLocalization_of_positive hp (actualPRPositiveC_ge_one n hp)
    (actual_positive_dyadic_localization n hp)
lemma actualPRC_ge_one {d:ℕ}(hd:0<d){p:ℝ}(hp:1<p):1≤actualPRC d p:=by
  unfold actualPRC
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (actualPRPositiveC_ge_one _ hp)

end
end Directional
