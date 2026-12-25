import R367.ActualTimeCut
import R367.ActualDyadic
namespace R367
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 1000000

def timeWeight (w : ℝ→ℝ) : Measure ℝ := volume.withDensity (fun t => ENNReal.ofReal (w t))
def timeEnergy (w : ℝ→ℝ) : Measure ℝ := volume.withDensity (fun t => ENNReal.ofReal (w t ^ 2))

instance (w : ℝ→ℝ) : SigmaFinite (timeWeight w) := by unfold timeWeight; infer_instance
instance (w : ℝ→ℝ) : NoAtoms (timeEnergy w) := by unfold timeEnergy; infer_instance
instance (w : ℝ→ℝ) : NoAtoms (timeWeight w) := by unfold timeWeight; infer_instance

lemma weighted_restrict_indicator (w : ℝ→ℝ) {S T : Set ℝ}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hST : S⊆T) :
    (timeWeight w).restrict S = (volume.restrict T).withDensity (fun x=>ENNReal.ofReal (S.indicator w x)) := by
  unfold timeWeight
  rw [restrict_withDensity hS,show (fun x=>ENNReal.ofReal (S.indicator w x)) =
      S.indicator (fun x=>ENNReal.ofReal (w x)) by
    funext x; by_cases hx : x∈S <;> simp [hx]]
  rw [withDensity_indicator hS,Measure.restrict_restrict hS,inter_eq_left.2 hST]

lemma energy_indicator_integral (w : ℝ→ℝ) {S T : Set ℝ}
    (hS : MeasurableSet S) (hST : S⊆T) :
    (∫⁻ x in T, ENNReal.ofReal ((S.indicator w x)^2)) = timeEnergy w S := by
  unfold timeEnergy
  rw [withDensity_apply _ hS,show (fun x=>ENNReal.ofReal ((S.indicator w x)^2))=
      S.indicator (fun x=>ENNReal.ofReal (w x ^ 2)) by
    funext x; by_cases hx : x∈S <;> simp [hx]]
  rw [lintegral_indicator hS,Measure.restrict_restrict hS,inter_eq_left.2 hST]

/-- Exact weighted off-diagonal interaction for actual left/right pieces on the
real line, with no bound on the local interval lengths. -/
theorem weighted_cut_energy {w : ℝ→ℝ} (hw : Measurable w) (hw0 : ∀ t,0≤w t)
    {S T : Set ℝ} (hS : MeasurableSet S) (hT : MeasurableSet T)
    {c : ℝ} (hSl : S⊆Iic c) (hTr : T⊆Ioi c) :
    (∫⁻ z : ℝ×ℝ, ENNReal.ofReal ((z.2-z.1)⁻¹)
        ∂((timeWeight w).restrict S).prod ((timeWeight w).restrict T)) ≤
      ENNReal.ofReal (Real.pi/2) * (timeEnergy w S + timeEnergy w T) := by
  rw [weighted_restrict_indicator w hS measurableSet_Iic hSl,
    weighted_restrict_indicator w hT measurableSet_Ioi hTr,← restrict_Iio_eq_restrict_Iic]
  let F := S.indicator w
  let G := T.indicator w
  have hF : Measurable F := hw.indicator hS
  have hG : Measurable G := hw.indicator hT
  have hF0 (x : ℝ) : 0≤F x := by dsimp only [F]; by_cases hx : x∈S <;> simp [hx,hw0]
  have hG0 (x : ℝ) : 0≤G x := by dsimp only [G]; by_cases hx : x∈T <;> simp [hx,hw0]
  change (∫⁻ z : ℝ×ℝ, ENNReal.ofReal ((z.2-z.1)⁻¹)
        ∂((volume.restrict (Iio c)).withDensity (fun x=>ENNReal.ofReal (F x))).prod
          ((volume.restrict (Ioi c)).withDensity (fun x=>ENNReal.ofReal (G x)))) ≤ _
  rw [prod_withDensity hF.ennreal_ofReal hG.ennreal_ofReal,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have h := real_cut_energy_bound hF hG hF0 hG0 c
  have heq : (fun z:ℝ×ℝ => ENNReal.ofReal (F z.1) * ENNReal.ofReal (G z.2) *
      ENNReal.ofReal ((z.2-z.1)⁻¹)) =
      (fun z=>ENNReal.ofReal (F z.1 * G z.2 / (z.2-z.1))) := by
    funext z
    rw [← ENNReal.ofReal_mul (hF0 _), ← ENNReal.ofReal_mul (mul_nonneg (hF0 _) (hG0 _)), div_eq_mul_inv]
  simp only [Pi.mul_apply]
  rw [show (fun z:ℝ×ℝ=>ENNReal.ofReal (F z.1)*ENNReal.ofReal (G z.2)*ENNReal.ofReal ((z.2-z.1)⁻¹)) = _ from heq]
  have heF := energy_indicator_integral w hS hSl
  rw [← restrict_Iio_eq_restrict_Iic] at heF
  have heG := energy_indicator_integral w hT hTr
  rw [← heF,← heG]
  exact h

/-- The actual two child cells at each dyadic level satisfy the Carleman bound. -/
theorem dyadic_weighted_cut {w : ℝ→ℝ} (hw : Measurable w) (hw0 : ∀ t,0≤w t)
    [IsFiniteMeasure (timeEnergy w)] (n i : ℕ) (hi : i < 2^n) :
    let μ := timeEnergy w
    let S := cutCell μ (n+1) (2*i)
    let T := cutCell μ (n+1) (2*i+1)
    (∫⁻ z : ℝ×ℝ, ENNReal.ofReal (|z.2-z.1|⁻¹)
        ∂((timeWeight w).restrict S).prod ((timeWeight w).restrict T)) ≤
      ENNReal.ofReal (Real.pi/2) * (μ univ / (2:ℝ≥0∞)^n) := by
  intro μ S T
  have hS : MeasurableSet S := cell_measurable μ _ _
  have hT : MeasurableSet T := cell_measurable μ _ _
  have hSl : S⊆Iic (splitPoint μ n i) := by dsimp [S]; rw [cell_left]; exact inter_subset_right
  have hTr : T⊆Ioi (splitPoint μ n i) := by dsimp [T]; rw [cell_right]; exact inter_subset_right
  have heq : (∫⁻ z : ℝ×ℝ, ENNReal.ofReal (|z.2-z.1|⁻¹)
        ∂((timeWeight w).restrict S).prod ((timeWeight w).restrict T)) =
      ∫⁻ z : ℝ×ℝ, ENNReal.ofReal ((z.2-z.1)⁻¹)
        ∂((timeWeight w).restrict S).prod ((timeWeight w).restrict T) := by
    apply lintegral_congr_ae
    have hmem : ∀ᵐ z : ℝ×ℝ ∂((timeWeight w).restrict S).prod ((timeWeight w).restrict T), z.1∈S ∧ z.2∈T := by
      apply (Measure.ae_prod_iff_ae_ae (hS.prod hT)).2
      filter_upwards [ae_restrict_mem (μ:=timeWeight w) hS] with u hu
      filter_upwards [ae_restrict_mem (μ:=timeWeight w) hT] with v hv
      exact ⟨hu,hv⟩
    filter_upwards [hmem] with z hz
    have hlt : z.1 < z.2 := lt_of_le_of_lt (hSl hz.1) (hTr hz.2)
    rw [abs_of_nonneg (sub_nonneg.2 hlt.le)]
  rw [heq]
  have h := weighted_cut_energy hw hw0 hS hT hSl hTr
  have hS_mass : μ S = μ univ / (2:ℝ≥0∞)^(n+1) := cell_mass μ _ _ (by rw [pow_succ]; omega)
  have hT_mass : μ T = μ univ / (2:ℝ≥0∞)^(n+1) := cell_mass μ _ _ (by rw [pow_succ]; omega)
  change _ ≤ ENNReal.ofReal (Real.pi/2) * (μ univ / (2:ℝ≥0∞)^n) at *
  rw [hS_mass,hT_mass] at h
  have he : μ univ / (2:ℝ≥0∞)^(n+1) = (μ univ / (2:ℝ≥0∞)^n)/2 := by
    rw [pow_succ,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv,ENNReal.mul_inv (by simp) (by simp)]
    ac_rfl
  rw [he,ENNReal.add_halves] at h
  exact h

end
end R367
