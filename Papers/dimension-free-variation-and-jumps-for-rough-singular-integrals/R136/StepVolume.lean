import R136.AffineVolume
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 250000

lemma step_cap_volume {d:ℕ} (x y e:X d) {r:ℝ} (hr:0<r):
    volume (ball y r∩highHalf x e)=ENNReal.ofReal (r^d)*volume (capSet (@inner ℝ _ _ (y-x) e/r) e) := by
  have H:=affine_preimage_volume y r hr (ball y r∩highHalf x e)
  rw [step_cap_preimage x y e hr] at H
  have hN:ENNReal.ofReal (r^d)≠0:=ENNReal.ofReal_ne_zero_iff.mpr (pow_pos hr _)
  have hT:ENNReal.ofReal (r^d)≠⊤:=ENNReal.ofReal_ne_top
  nth_rw 1 [←one_mul (volume (ball y r∩highHalf x e)),←ENNReal.mul_inv_cancel hN hT,mul_assoc]
  exact congrArg (fun q:ℝ≥0∞=>ENNReal.ofReal (r^d)*q) H.symm

end
end R136
