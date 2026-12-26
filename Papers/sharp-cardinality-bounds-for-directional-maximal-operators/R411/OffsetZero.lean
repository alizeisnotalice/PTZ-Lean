import R411.OffsetModulation
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1800000

/-- Zero-offset positive-frequency projection on the actual L² space, with
the genuine null hyperplane removed. Development source (not yet replayed). -/
theorem actualFixedHalfspace_zero_eq {n : ℕ} (v : DVec n) (hv : v ≠ 0)
    (u : ActualL2 n) :
    actualFixedHalfspace v 0 u =
      (1/2 : ℂ) • u + (Complex.I/2) • actualFourierMultiplier (actualHilbertSymbol v) u := by
  apply (actualFourierL2 n).injective
  rw [map_add,map_smul,map_smul]
  apply Lp.ext
  filter_upwards [actualFourierProjection_freq_ae (fixedHalfspaceSet v 0)
      (fixedHalfspaceSet_measurable v 0) u,
    actualFourierMultiplier_freq_ae (actualHilbertSymbol v) u,
    Lp.coeFn_add ((1/2 : ℂ) • actualFourierL2 n u)
      ((Complex.I/2) • actualFourierL2 n (actualFourierMultiplier (actualHilbertSymbol v) u)),
    Lp.coeFn_smul (1/2 : ℂ) (actualFourierL2 n u),
    Lp.coeFn_smul (Complex.I/2) (actualFourierL2 n (actualFourierMultiplier (actualHilbertSymbol v) u)),
    actual_inner_ne_zero_ae hv] with ξ hp hH ha h1 h2 hn
  change (actualFourierL2 n (actualFixedHalfspace v 0 u)) ξ = _
  change (actualFourierL2 n (actualFixedHalfspace v 0 u)) ξ = _ at hp
  rw [hp,ha]
  simp only [Pi.add_apply] at *
  rw [h1,h2]
  simp only [Pi.smul_apply] at *
  rw [hH]
  rcases lt_or_gt_of_ne hn with hneg|hpos
  · have he : ξ ∉ fixedHalfspaceSet v 0 := fun hx => (not_lt_of_ge hneg.le) hx
    rw [Set.indicator_of_notMem he]
    simp only [actualHilbertSymbol,hneg,if_pos,smul_eq_mul]
    linear_combination (-(actualFourierL2 n u ξ)/2) * Complex.I_mul_I
  · have he : ξ ∈ fixedHalfspaceSet v 0 := hpos
    rw [Set.indicator_of_mem he]
    simp only [actualHilbertSymbol,not_lt_of_ge hpos.le,if_false,hpos,if_pos,smul_eq_mul]
    linear_combination ((actualFourierL2 n u ξ)/2) * Complex.I_mul_I

/-- Chart-normalized directions admit one common shift for each fixed offset. -/
def actualChartOffsetVector {d : ℕ} (s : ℝ) : DVec (d+1) :=
  (WithLp.equiv 2 _).symm (Fin.cons s (fun _ : Fin d => (0:ℝ)))

lemma actualChartOffset_inner {d : ℕ} (s : ℝ) (y : DVec d) :
    inner ℝ (actualChartOffsetVector (d:=d) s) (actualChartDirection y) = s := by
  rw [← actualChartEval_eq_inner]
  simp [actualChartEval,actualChartOffsetVector]

/-- The actual pointwise family maxima agree after common modulation. -/
theorem actualFixedHalfspace_family_shift_ae {d : ℕ} {Q : Type*} [Countable Q]
    (y : Q → DVec d) (s : ℝ) (u : ActualL2 (d+1)) :
    (fun x => ⨆ a : Q, ‖actualFixedHalfspace (actualChartDirection (y a)) s u x‖ₑ)
      =ᵐ[volume] (fun x => ⨆ a : Q,
        ‖actualFixedHalfspace (actualChartDirection (y a)) 0
          (actualFrequencyShiftModulation (actualChartOffsetVector s) u) x‖ₑ) := by
  have h (a : Q) : ∀ᵐ x : DVec (d+1) ∂volume,
      ‖actualFixedHalfspace (actualChartDirection (y a)) s u x‖ =
      ‖actualFixedHalfspace (actualChartDirection (y a)) 0
        (actualFrequencyShiftModulation (actualChartOffsetVector s) u) x‖ := by
    rw [actualFixedHalfspace_shift _ _ _ (actualChartOffset_inner s (y a))]
    exact actualFrequencyShiftModulation_norm_ae _ _
  filter_upwards [ae_all_iff.mpr h] with x hx
  simp_rw [←ofReal_norm,hx]

end
end R411
