import R506.CapVolume
import R506.Targets
open MeasureTheory Set
open scoped InnerProductSpace ENNReal
noncomputable section
namespace PTZ.R506
def widthConstant (k : ℕ) : ℝ := 1/(1000*(k+1:ℝ))
def capConstant (k : ℕ) : ℝ := (1/40000:ℝ)*(2*widthConstant k)^k

theorem capConstant_pos (k : ℕ) : 0 < capConstant k := by
  unfold capConstant widthConstant; positivity

theorem cap_full_rate (k : ℕ) {R : ℝ} (hR : 1 ≤ R) (u : EuclideanSpace ℝ (Fin (k+1))) (hu : ‖u‖=1) :
    capConstant k / R^(k+3) ≤ (volume (cap R (hscale R) u)).toReal := by
  have Rp : 0 < R := by linarith
  have hw : 0 < widthConstant k := by unfold widthConstant; positivity
  have he : hscale R = 1/(10000*R^3) := by
    unfold hscale
    rw [show (-3:ℤ) = -(↑(3:ℕ):ℤ) by decide,zpow_neg,zpow_natCast]
    field_simp [ne_of_gt Rp]
  have hh : 0 < hscale R := by rw [he]; positivity
  have hhR : hscale R ≤ R := by
    rw [he,div_le_iff₀ (by positivity)]; have HR3 : 1 ≤ R^3 := one_le_pow₀ hR; nlinarith [mul_le_mul_of_nonneg_right hR (by positivity : 0 ≤ R^3)]
  have hkw : (k:ℝ) * (widthConstant k/R)^2 ≤ R*hscale R/4 := by
    have hk0 : (k:ℝ) * (widthConstant k)^2 ≤ 1/40000 := by
      unfold widthConstant
      rw [show (k:ℝ) * (1/(1000*(k+1:ℝ)))^2 = k/((1000*(k+1:ℝ))^2) by rw [div_pow]; ring]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [sq_nonneg (k:ℝ)]
    calc
      _ = (k * (widthConstant k)^2)/R^2 := by ring
      _ ≤ (1/40000)/R^2 := div_le_div_of_nonneg_right hk0 (by positivity)
      _ = R * hscale R / 4 := by rw [he]; field_simp; ring
  have raw := cap_volume_lower k Rp hh hhR (le_of_lt (div_pos hw Rp)) hkw u hu
  have hf : volume (cap R (hscale R) u) ≠ ⊤ := ne_of_lt <| lt_of_le_of_lt
    (measure_mono (Set.inter_subset_left : cap R (hscale R) u ⊆ Metric.closedBall 0 R))
      (measure_closedBall_lt_top)
  have rr := ENNReal.toReal_mono hf raw
  rw [ENNReal.toReal_mul,ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity),he] at rr
  calc
    _ = (1 / (10000 * R ^ 3) / 4) * (2 * (widthConstant k / R)) ^ k := by
      unfold capConstant; rw [pow_add]; field_simp; ring
    _ ≤ _ := by simpa only [he] using rr
end PTZ.R506
