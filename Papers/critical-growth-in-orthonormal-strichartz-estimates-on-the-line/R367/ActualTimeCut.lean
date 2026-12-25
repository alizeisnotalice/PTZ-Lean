import R367.ActualCrossCut
namespace R367
open MeasureTheory Set Filter
open scoped ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1200000

private abbrev posVol := (volume : Measure ℝ).restrict (Ioi 0)

lemma cut_shift_left (c : ℝ) :
    MeasurePreserving (fun u : ℝ => c-u) posVol (volume.restrict (Iio c)) := by
  have h := (measurePreserving_add_left (volume : Measure ℝ) c).comp
    (Measure.measurePreserving_neg (volume : Measure ℝ))
  have he : (fun u : ℝ => c-u) = (fun x => c+x) ∘ Neg.neg := by funext x; simp [sub_eq_add_neg]
  rw [← he] at h
  have hpre : (fun u : ℝ => c-u) ⁻¹' Iio c = Ioi 0 := by ext u; simp
  have hh := h.restrict_preimage (measurableSet_Iio (a:=c))
  rw [hpre] at hh
  exact hh

lemma cut_shift_right (c : ℝ) :
    MeasurePreserving (fun u : ℝ => c+u) posVol (volume.restrict (Ioi c)) := by
  have h := measurePreserving_add_left (volume : Measure ℝ) c
  have hpre : (fun u : ℝ => c+u) ⁻¹' Ioi c = Ioi 0 := by ext u; simp
  have hh := h.restrict_preimage (measurableSet_Ioi (a:=c))
  rw [hpre] at hh
  exact hh

/-- Carleman interaction on actual separated subsets of the time line after
zero extension. Works without boundedness or interval lengths. -/
theorem real_cut_energy_bound {F G : ℝ → ℝ}
    (hF : Measurable F) (hG : Measurable G)
    (hF0 : ∀ x, 0 ≤ F x) (hG0 : ∀ x, 0 ≤ G x) (c : ℝ) :
    (∫⁻ z : ℝ × ℝ, ENNReal.ofReal (F z.1 * G z.2 / (z.2-z.1))
       ∂(volume.restrict (Iio c)).prod (volume.restrict (Ioi c))) ≤
    ENNReal.ofReal (Real.pi/2) *
      ((∫⁻ u in Iio c, ENNReal.ofReal (F u ^ 2)) +
       ∫⁻ v in Ioi c, ENNReal.ofReal (G v ^ 2)) := by
  have hL := cut_shift_left c
  have hR := cut_shift_right c
  let k : ℝ×ℝ→ℝ≥0∞ := fun z => ENNReal.ofReal (F z.1 * G z.2 / (z.2-z.1))
  have hk : Measurable k := by dsimp [k]; fun_prop
  have h := (hL.prod hR).lintegral_comp hk
  change (∫⁻ z : ℝ × ℝ, k z ∂(volume.restrict (Iio c)).prod (volume.restrict (Ioi c))) ≤ _
  rw [← h]
  have he : ∀ z : ℝ×ℝ, k (Prod.map (fun u=>c-u) (fun v=>c+v) z) =
        ENNReal.ofReal (F (c-z.1) * G (c+z.2) / (z.1+z.2)) := by
    intro z; rcases z with ⟨u,v⟩
    change ENNReal.ofReal (F (c-u)*G (c+v)/(c+v-(c-u))) = _
    rw [show c+v-(c-u)=u+v by ring]
  rw [show (fun z : ℝ×ℝ => k (Prod.map (fun u=>c-u) (fun v=>c+v) z)) = _ from funext he]
  have hF' : Measurable (fun u:ℝ=>F (c-u)) := hF.comp (by fun_prop)
  have hG' : Measurable (fun u:ℝ=>G (c+u)) := hG.comp (by fun_prop)
  have hf := hL.lintegral_comp (hF.pow_const 2).ennreal_ofReal
  have hg := hR.lintegral_comp (hG.pow_const 2).ennreal_ofReal
  rw [← hf,← hg]
  exact carleman_energy_bound hF' hG' (fun u => hF0 _) (fun u => hG0 _)

end
end R367
