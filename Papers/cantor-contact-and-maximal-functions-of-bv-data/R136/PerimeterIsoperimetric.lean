import R136.PerimeterVolume
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000

def perimeterIsoperimetricC (d:ℕ):ℝ:=
  max 1 ((bvSobolevConstant d)^(1/bvSobolevExponent d)).toReal * (3*(d:ℝ))
lemma perimeterIsoperimetricC_pos {d:ℕ} (hd:2≤d):0<perimeterIsoperimetricC d:=by
  unfold perimeterIsoperimetricC
  exact mul_pos (zero_lt_one.trans_le (le_max_left _ _)) (mul_pos (by norm_num) (by exact_mod_cast (show 0<d by omega)))

/-- A finite-radius isoperimetric comparison, without any reduced-boundary
or Gauss–Green structure theorem: enclosed volume to codim power is charged
to true outer variation plus transition-annular volume divided by width. -/
theorem perimeter_isoperimetric_with_shell {d:ℕ} (hd:2≤d) {E:Set (BVSpace d)}
    (hE:MeasurableSet E) (G:PolarGradient univ (setIndicator E)) (x:BVSpace d)
    {r h:ℝ} (hr:0<r) (hh:0<h):
    (perimeterVolume E x r)^(1/bvSobolevExponent d)≤
      perimeterIsoperimetricC d*((G.mass (closedBall x (r+h))).toReal+
        annularCutoffC/h*(perimeterVolume E x (r+h)-perimeterVolume E x r)):=by
  letI:Nonempty (Fin d):=⟨⟨0,by omega⟩⟩
  let w:=fun y=>annularCutoff x r h y*setIndicator E y
  have hWK:HasCompactSupport w:=(annularCutoff_compact x hr hh).mul_right
  have hWI:Integrable w volume:=compact_cutoff_integrable (setIndicator_localIntegrable hE)
    (annularCutoff_smooth x r h).continuous (annularCutoff_compact x hr hh)
  obtain ⟨H,hH⟩:=annular_indicator_BV hE G x hr hh
  let p:=bvSobolevExponent d
  have hp:0<p:=bvSobolevExponent_pos hd
  have hB:volume (E∩ball x r)≤∫⁻ y,ENNReal.ofReal |w y|^p:=by
    rw [←setLIntegral_one,←lintegral_indicator (hE.inter measurableSet_ball)]
    apply lintegral_mono
    intro y
    by_cases hy:y∈E∩ball x r
    · rw [indicator_of_mem hy]
      have hw:w y=1:=by unfold w setIndicator;rw [annularCutoff_one x hr hh (ball_subset_closedBall hy.2),indicator_of_mem hy.1,one_mul]
      change 1≤ENNReal.ofReal |w y| ^ p
      rw [hw,abs_one,ENNReal.ofReal_one,ENNReal.one_rpow]
    · rw [indicator_of_notMem hy];exact zero_le _
  have hSob:=actualBV_compact_sobolev hd hWI.locallyIntegrable hWK H
  have hPow:=ENNReal.rpow_le_rpow (hB.trans hSob) (show 0≤1/p by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity:0≤1/p),←ENNReal.rpow_mul,
    show p*(1/p)=1 by field_simp [hp.ne'],ENNReal.rpow_one] at hPow
  let Q:ℝ:=(G.mass (closedBall x (r+h))).toReal+annularCutoffC/h*(perimeterVolume E x (r+h)-perimeterVolume E x r)
  have hQ:0≤Q:=add_nonneg ENNReal.toReal_nonneg (mul_nonneg (div_nonneg annularCutoffC_pos.le hh.le)
    (sub_nonneg.mpr (perimeterVolume_mono E x (le_add_of_nonneg_right hh.le))))
  have hFin: (bvSobolevConstant d)^(1/p)*ENNReal.ofReal (3*(d:ℝ)*Q)≠⊤:=
    ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (show 0≤1/p by positivity) (bvSobolevConstant_finite d)) ENNReal.ofReal_ne_top
  have Hreal:=ENNReal.toReal_mono hFin (hPow.trans (mul_le_mul_left' hH _))
  rw [←ENNReal.toReal_rpow,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity:0≤3*(d:ℝ)*Q)] at Hreal
  change (perimeterVolume E x r)^(1/p)≤perimeterIsoperimetricC d*Q
  refine Hreal.trans ?_
  unfold perimeterIsoperimetricC
  calc
    _ ≤ max 1 ((bvSobolevConstant d)^(1/p)).toReal*(3*(d:ℝ)*Q):=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    _=_:=by ring

end
end R136
