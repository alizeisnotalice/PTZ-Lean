import R136.ActualBoxBV
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

lemma capRate_lt_one {d:ℕ} {α:ℝ} (hα:0<α) (h1:α<1)
    {e:BVSpace d} (he:‖e‖=1):capRate α e<1:=by
  have ht:capRate α e≠⊤:=ne_top_of_le_ne_top ENNReal.one_ne_top (capRate_le_one α e)
  have H:=capFraction_lt_one_of_lt_one hα h1 he
  have heq:(capRate α e).toReal=capFraction α e:=by
    unfold capRate capFraction
    rw [ENNReal.toReal_div]
    rfl
  exact (ENNReal.toReal_lt_toReal ht ENNReal.one_ne_top).mp (by rw [heq,ENNReal.toReal_one];exact H)

lemma high_subball {d:ℕ} (x e:BVSpace d) (he:‖e‖=1) {r:ℝ} (hr:0<r):
    ball (x+(r/2)•e) (r/4)⊆ball x r∩highHalf x e:=by
  intro y hy
  let c:=x+(r/2)•e
  have hDist:dist c x=r/2:=by
    unfold c
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg (by positivity:r/2≥0),he,mul_one]
  refine ⟨?_,?_⟩
  · change dist y x<r
    have H:=dist_triangle y c x
    change dist y c<r/4 at hy
    linarith
  · have H:=abs_real_inner_le_norm (y-c) e
    rw [he,mul_one] at H
    have hEq:@inner ℝ _ _ (y-x) e=@inner ℝ _ _ (y-c) e+r/2:=by
      rw [show y-x=(y-c)+(r/2)•e by unfold c;abel,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,he]
      ring
    have hy':‖y-c‖<r/4:=by simpa [dist_eq_norm,c] using hy
    change 0<@inner ℝ _ _ (y-x) e
    rw [hEq]
    linarith [neg_abs_le (@inner ℝ _ _ (y-c) e)]

lemma low_subball {d:ℕ} (x e:BVSpace d) (he:‖e‖=1) {r:ℝ} (hr:0<r):
    ball (x-(r/2)•e) (r/4)⊆ball x r∩(highHalf x e)ᶜ:=by
  have H:=high_subball x (-e) (by simpa using he) hr
  rw [show x+(r/2)•(-e)=x-(r/2)•e by rw [smul_neg,sub_eq_add_neg]] at H
  intro y hy
  refine ⟨(H hy).1,?_⟩
  have hh:(0:ℝ)<@inner ℝ _ _ (y-x) (-e):=(H hy).2
  rw [inner_neg_right] at hh
  change ¬0<@inner ℝ _ _ (y-x) e
  linarith

lemma subball_volume_ratio {d:ℕ} [Nonempty (Fin d)] (x y:BVSpace d) {r:ℝ} (hr:0<r):
    volume (ball y (r/4))/volume (ball x r)=ENNReal.ofReal ((1/4:ℝ)^d):=by
  rw [volume_ball_scale y (by positivity),volume_ball_scale x hr,
    mul_comm (ENNReal.ofReal ((r/4)^d)),mul_comm (ENNReal.ofReal (r^d)),
    ENNReal.mul_div_mul_left _ _ (unitVolume_pos d).ne' (unitVolume_ne_top d),
    ←ENNReal.ofReal_div_of_pos (pow_pos hr _),←div_pow]
  congr 2
  field_simp [hr.ne']; ring

end
end R136
