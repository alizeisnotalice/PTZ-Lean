import R367.Schatten
namespace R367
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal
noncomputable section

private abbrev posVol := (volume : Measure ℝ).restrict (Ioi 0)

/-- The positive half-line Schur integral in extended nonnegative form,
including finiteness (from the exact nonzero Bochner integral). -/
lemma schur_lintegral {u : ℝ} (hu : 0 < u) :
    (∫⁻ v in Ioi (0:ℝ), ENNReal.ofReal (v ^ (-(1/2:ℝ)) * (u+v)⁻¹)) =
      ENNReal.ofReal (Real.pi * u^(-(1/2:ℝ))) := by
  have hi := schur_kernel_integral hu
  have hpos : 0 < Real.pi * u^(-(1/2:ℝ)) := by positivity
  have hI : Integrable (fun v : ℝ => v ^ (-(1/2:ℝ)) * (u+v)⁻¹) posVol := by
    by_contra hn
    rw [integral_undef hn] at hi
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hI]
  · rw [hi]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have : 0 < v := hv
    positivity

/-- Actual separated half-line interaction with the Carleman kernel. The
sum-of-energies version is what is needed for equal-mass children. -/
theorem carleman_energy_bound {F G : ℝ → ℝ}
    (hF : Measurable F) (hG : Measurable G)
    (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ x, 0 ≤ G x) :
    (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (F z.1 * G z.2 / (z.1+z.2)) ∂posVol.prod posVol) ≤
    ENNReal.ofReal (Real.pi/2) *
      ((∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal (F u ^ 2)) +
       ∫⁻ v in Ioi (0:ℝ), ENNReal.ofReal (G v ^ 2)) := by
  let A : ℝ × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal ((F z.1)^2 * Real.sqrt z.1 / 2) *
      ENNReal.ofReal (z.2 ^ (-(1/2:ℝ)) * (z.1+z.2)⁻¹)
  let B : ℝ × ℝ → ℝ≥0∞ := fun z =>
    ENNReal.ofReal ((G z.2)^2 * Real.sqrt z.2 / 2) *
      ENNReal.ofReal (z.1 ^ (-(1/2:ℝ)) * (z.2+z.1)⁻¹)
  have hA : Measurable A := by
    dsimp only [A]; fun_prop
  have hB : Measurable B := by
    dsimp only [B]; fun_prop
  have hlim : (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (F z.1 * G z.2 / (z.1+z.2)) ∂posVol.prod posVol) ≤
      ∫⁻ z, (A z + B z) ∂posVol.prod posVol := by
    apply lintegral_mono_ae
    have hmem : ∀ᵐ z : ℝ × ℝ ∂posVol.prod posVol, z.1∈Ioi (0:ℝ) ∧ z.2∈Ioi (0:ℝ) := by
      apply (Measure.ae_prod_iff_ae_ae (by exact (measurableSet_Ioi.prod measurableSet_Ioi))).2
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with u hu
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with v hv
      exact ⟨hu,hv⟩
    filter_upwards [hmem] with z hz
    obtain ⟨u,v⟩ := z
    have hu : 0 < u := hz.1
    have hv : 0 < v := hz.2
    have hu' : 0 < Real.sqrt u := Real.sqrt_pos.2 hu
    have hv' : 0 < Real.sqrt v := Real.sqrt_pos.2 hv
    have eU : u ^ (-(1/2:ℝ)) = (Real.sqrt u)⁻¹ := by rw [Real.rpow_neg hu.le,Real.sqrt_eq_rpow]
    have eV : v ^ (-(1/2:ℝ)) = (Real.sqrt v)⁻¹ := by rw [Real.rpow_neg hv.le,Real.sqrt_eq_rpow]
    dsimp only [A,B,Prod.fst,Prod.snd]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [eU,eV,add_comm v u]
    have hnn : 0 ≤ (F u * Real.sqrt u - G v * Real.sqrt v)^2 := sq_nonneg _
    apply le_of_mul_le_mul_right (a:=Real.sqrt u * Real.sqrt v * (u+v)) _ (by positivity)
    have e1 : F u * G v / (u+v) * (Real.sqrt u * Real.sqrt v * (u+v)) =
        (F u * Real.sqrt u) * (G v * Real.sqrt v) := by
      field_simp [ne_of_gt (add_pos hu hv)]
      ring
    have e2 : (F u ^ 2 * Real.sqrt u / 2 * ((Real.sqrt v)⁻¹ * (u+v)⁻¹) +
        G v ^ 2 * Real.sqrt v / 2 * ((Real.sqrt u)⁻¹ * (u+v)⁻¹)) *
        (Real.sqrt u * Real.sqrt v * (u+v)) =
        ((F u * Real.sqrt u)^2 + (G v * Real.sqrt v)^2) / 2 := by
      field_simp [ne_of_gt hu',ne_of_gt hv',ne_of_gt (add_pos hu hv)]
      ring
    rw [e1,e2]
    nlinarith only [hnn]
  calc (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (F z.1 * G z.2 / (z.1+z.2)) ∂posVol.prod posVol)
      ≤ ∫⁻ z, (A z + B z) ∂posVol.prod posVol := hlim
    _ = (∫⁻ z, A z ∂posVol.prod posVol) + ∫⁻ z, B z ∂posVol.prod posVol := by
      exact lintegral_add_left hA B
    _ = _ := by
      rw [lintegral_prod A hA.aemeasurable,lintegral_prod_symm B hB.aemeasurable]
      have hcalc (H : ℝ → ℝ) (hH : Measurable H) :
          (∫⁻ u in Ioi (0:ℝ), ∫⁻ v in Ioi (0:ℝ),
            ENNReal.ofReal ((H u)^2 * Real.sqrt u / 2) *
              ENNReal.ofReal (v ^ (-(1/2:ℝ)) * (u+v)⁻¹)) =
            ENNReal.ofReal (Real.pi/2) * ∫⁻ u in Ioi (0:ℝ), ENNReal.ofReal ((H u)^2) := by
        rw [← lintegral_const_mul _ (hH.pow_const 2).ennreal_ofReal]
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hup : 0 < u := hu
        rw [lintegral_const_mul _ (by fun_prop),schur_lintegral hup]
        rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [Real.rpow_neg hup.le,← Real.sqrt_eq_rpow]
        field_simp [ne_of_gt (Real.sqrt_pos.2 hup)]
        ring
      change (∫⁻ u in Ioi (0:ℝ), ∫⁻ v in Ioi (0:ℝ),
           ENNReal.ofReal ((F u)^2 * Real.sqrt u/2)*ENNReal.ofReal (v ^ (-(1/2:ℝ))*(u+v)⁻¹))+
          (∫⁻ v in Ioi (0:ℝ), ∫⁻ u in Ioi (0:ℝ),
           ENNReal.ofReal ((G v)^2 * Real.sqrt v/2)*ENNReal.ofReal (u ^ (-(1/2:ℝ))*(v+u)⁻¹)) = _
      rw [hcalc F hF,hcalc G hG,mul_add]

end
end R367
