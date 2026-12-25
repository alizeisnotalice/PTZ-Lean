import R136.BVBallRadiusContinuity
import R136.BVLevelSets
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

def setIndicator {d:ℕ} (E:Set (BVSpace d)):BVSpace d→ℝ:=E.indicator (fun _=>1)
lemma setIndicator_bounds {d:ℕ} (E:Set (BVSpace d)) (x:BVSpace d):
    0 ≤ setIndicator E x ∧ setIndicator E x ≤ 1:=by
  unfold setIndicator
  by_cases hx:x∈E <;> simp [hx]
lemma setIndicator_localIntegrable {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E):
    LocallyIntegrable (setIndicator E) volume:=
  (locallyIntegrable_const (1:ℝ)).mono ((measurable_const.indicator hE).aestronglyMeasurable)
    (Eventually.of_forall (fun x=>by rw [Real.norm_of_nonneg (setIndicator_bounds E x).1,norm_one];exact (setIndicator_bounds E x).2))

lemma setIndicator_mean_bounds {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E) (x:BVSpace d)
    {r:ℝ} (hr:0<r):0≤realBallMean (setIndicator E) x r ∧ realBallMean (setIndicator E) x r ≤ 1:=by
  let μ:=volume.restrict (ball x r)
  let V:ℝ:= (volume (ball x r)).toReal
  have hV:0<V:=ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  haveI:IsFiniteMeasure μ:=⟨by unfold μ;rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
  have hI:Integrable (setIndicator E) μ:=localIntegrable_ball (setIndicator_localIntegrable hE) x r
  have hUpper:∫ y,setIndicator E y ∂μ ≤ V:=by
    calc
      _ ≤ ∫ _y:BVSpace d,(1:ℝ) ∂μ:=integral_mono hI (integrable_const _) (fun y=>(setIndicator_bounds E y).2)
      _=V:=by rw [integral_const,smul_eq_mul,mul_one,Measure.real_def,Measure.restrict_apply_univ]
  have hLower:0≤∫ y,setIndicator E y ∂μ:=integral_nonneg (fun y=>(setIndicator_bounds E y).1)
  unfold realBallMean
  change 0≤V⁻¹*(∫ y,setIndicator E y ∂μ) ∧ V⁻¹*(∫ y,setIndicator E y ∂μ)≤1
  exact ⟨mul_nonneg (inv_nonneg.mpr hV.le) hLower,(mul_le_mul_of_nonneg_left hUpper (inv_nonneg.mpr hV.le)).trans_eq (inv_mul_cancel₀ hV.ne')⟩

lemma setIndicator_dev_identity {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E) (x:BVSpace d)
    {r:ℝ} (hr:0<r):
    let p:=realBallMean (setIndicator E) x r
    (∫⁻ y in ball x r,ENNReal.ofReal |setIndicator E y-p|)=ENNReal.ofReal
      (2*p*(1-p)*(volume (ball x r)).toReal):=by
  let p:=realBallMean (setIndicator E) x r
  let μ:=volume.restrict (ball x r)
  let V:ℝ:=(volume (ball x r)).toReal
  have hV:0<V:=ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  haveI:IsFiniteMeasure μ:=⟨by unfold μ;rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
  have hp0:0≤p:=(setIndicator_mean_bounds hE x hr).1
  have hp1:p≤1:=(setIndicator_mean_bounds hE x hr).2
  have hI:Integrable (setIndicator E) μ:=localIntegrable_ball (setIndicator_localIntegrable hE) x r
  have hE':Integrable (fun y=>|setIndicator E y-p|) μ:=(hI.sub (integrable_const _)).abs
  change (∫⁻ y,ENNReal.ofReal |setIndicator E y-p| ∂μ)=ENNReal.ofReal (2*p*(1-p)*V)
  rw [←ofReal_integral_eq_lintegral_ofReal hE' (Eventually.of_forall fun _=>abs_nonneg _)]
  congr 1
  have hLin(y:BVSpace d):|setIndicator E y-p|=p+(1-2*p)*setIndicator E y:=by
    unfold setIndicator
    by_cases hy:y∈E
    · rw [indicator_of_mem hy,abs_of_nonneg (by linarith:0≤(1:ℝ)-p)]
      ring
    · rw [indicator_of_notMem hy,_root_.zero_sub,abs_neg,abs_of_nonneg hp0]
      ring
  simp_rw [hLin]
  rw [integral_add (integrable_const _) (hI.const_mul _),integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,integral_const_mul]
  have hInt:∫ y,setIndicator E y ∂μ=p*V:=by
    unfold p realBallMean
    change (∫ y,setIndicator E y ∂μ)=V⁻¹*(∫ y,setIndicator E y ∂μ)*V
    field_simp [hV.ne']
  rw [hInt]
  ring

/-- A quantitative density-midpoint forces positive codimension-one
variation density at the doubled ball, using true BV Poincaré. -/
theorem setIndicator_density_midpoint {n:ℕ} {E:Set (BVSpace (n+1))} (hE:MeasurableSet E)
    (G:PolarGradient univ (setIndicator E)) (x:BVSpace (n+1))
    {r δ:ℝ} (hr:0<r) (hδ:0<δ)
    (hmid:δ≤realBallMean (setIndicator E) x r*(1-realBallMean (setIndicator E) x r)):
    ENNReal.ofReal (δ*(unitVolume (n+1)).toReal/((2:ℝ)^(n+1)*2^n))*(ENNReal.ofReal (2*r))^n ≤
      G.mass (ball x (2*r)):=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let p:=realBallMean (setIndicator E) x r
  let V:ℝ:=(unitVolume (n+1)).toReal
  have hV:0<V:=ENNReal.toReal_pos (unitVolume_pos _).ne' (unitVolume_ne_top _)
  have H:=bv_poincare_ball (setIndicator_localIntegrable hE) G x hr (show r<2*r by linarith)
  rw [setIndicator_dev_identity hE x hr] at H
  have htop:(2:ℝ≥0∞)^(n+1)*ENNReal.ofReal (2*r)*G.mass (ball x (2*r))<⊤:=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num)) ENNReal.ofReal_lt_top) (measure_lt_top _ _)
  have Hreal:=ENNReal.toReal_mono htop.ne H
  rw [ENNReal.toReal_ofReal (by
      exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (setIndicator_mean_bounds hE x hr).1)
        (sub_nonneg.mpr (setIndicator_mean_bounds hE x hr).2)) ENNReal.toReal_nonneg),
    ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofNat,volume_ball_scale x hr,ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)] at Hreal
  change 2*p*(1-p)*(r^(n+1)*V)≤(2:ℝ)^(n+1)*(2*r)*(G.mass (ball x (2*r))).toReal at Hreal
  have H1:δ*V*r^n ≤ (2:ℝ)^(n+1)*(G.mass (ball x (2*r))).toReal:=by
    apply le_of_mul_le_mul_left ?_ (show 0<2*r by positivity)
    have HH:=mul_le_mul_of_nonneg_right hmid (show 0 ≤ (2*r)*(V*r^n) by positivity)
    rw [pow_succ] at Hreal
    nlinarith [HH]
  have H2:(δ*V/((2:ℝ)^(n+1)*2^n))*(2*r)^n≤(G.mass (ball x (2*r))).toReal:=by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity:0<((2:ℝ)^(n+1)*2^n)),mul_pow]
    calc
      _ = δ*V*r^n*2^n:=by ring
      _ ≤ (2:ℝ)^(n+1)*(G.mass (ball x (2*r))).toReal*2^n:=
        mul_le_mul_of_nonneg_right H1 (by positivity)
      _ = _ := by ring
  rw [←ENNReal.ofReal_pow (by positivity),←ENNReal.ofReal_mul (by positivity)]
  exact (ENNReal.ofReal_le_ofReal H2).trans ENNReal.ofReal_toReal_le

end
end R136
