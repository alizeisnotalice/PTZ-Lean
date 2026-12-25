import R136.BVApproximation
import R136.ActualMaximal
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1200000

lemma mollification_constant_error {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (n:ℕ) (x:BVSpace d) (L:ℝ):
    ENNReal.ofReal |mollification u n x-L|≤
      ∫⁻ y,ENNReal.ofReal ((shrinkingBump d n).normed volume (x-y))*ENNReal.ofReal |u y-L| := by
  let φ:=shrinkingBump d n
  let k:=φ.normed (volume:Measure (BVSpace d))
  have hkC:Continuous k:=(φ.contDiff_normed (μ:=volume) (n:=0)).continuous
  have hkS:HasCompactSupport k:=φ.hasCompactSupport_normed (μ:=volume)
  have hkI:Integrable k volume:=hkC.integrable_of_hasCompactSupport hkS
  have hI:Integrable (fun y=>u y*k (x-y)) volume:=hkS.convolutionExists_right (lsmul ℝ ℝ) hu hkC x
  have hI':Integrable (fun y=>L*k (x-y)) volume:=hkS.convolutionExists_right (lsmul ℝ ℝ) (locallyIntegrable_const _) hkC x
  have hE:Integrable (fun y=>(u y-L)*k (x-y)) volume := by
    simpa only [sub_mul] using hI.sub hI'
  have hK:(∫ y,k (x-y))=1:=by
    rw [←integral_neg_eq_self]
    simp only [sub_neg_eq_add,integral_add_left_eq_self]
    exact φ.integral_normed
  have heq:mollification u n x-L=∫ y,(u y-L)*k (x-y):=by
    simp_rw [sub_mul]
    rw [integral_sub hI hI',integral_const_mul,hK,mul_one]
    rfl
  rw [heq,←Real.norm_eq_abs]
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hE.norm (Eventually.of_forall fun _=>norm_nonneg _)]
  apply lintegral_congr
  intro y
  rw [norm_mul,Real.norm_of_nonneg (φ.nonneg_normed (μ:=volume) _),Real.norm_eq_abs,
    ← ENNReal.ofReal_mul (φ.nonneg_normed (μ:=volume) _),mul_comm]

lemma mollification_near_mean {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (n:ℕ) (x y:BVSpace d) (L:ℝ) (hxy:dist x y≤(shrinkingBump d n).rOut):
    ENNReal.ofReal |mollification u n x-L|≤
      (4:ℝ≥0∞)^d*posBallAvg (fun z=>ENNReal.ofReal |u z-L|) y (2*(shrinkingBump d n).rOut) := by
  let φ:=shrinkingBump d n
  let R:=φ.rOut
  let k:=φ.normed (volume:Measure (BVSpace d))
  let E:=fun z:BVSpace d=>ENNReal.ofReal |u z-L|
  have hR:0<R:=φ.rOut_pos
  have hR2:0<2*R:=by positivity
  let V:=volume (ball (0:BVSpace d) R)
  have hV0:V≠0:=(measure_ball_pos volume _ hR).ne'
  have hVt:V≠⊤:=measure_ball_lt_top.ne
  have hK(z:BVSpace d):ENNReal.ofReal (k (x-z))≤(2:ℝ≥0∞)^d/V :=by
    have H:=φ.normed_le_div_measure_closedBall_rOut (μ:=volume) 2 (shrinkingBump_ratio d n) (x-z)
    rw [finrank_euclideanSpace,Fintype.card_fin,Measure.real_def,Measure.addHaar_closedBall_eq_addHaar_ball] at H
    change k (x-z)≤(2:ℝ)^d/V.toReal at H
    have H':=ENNReal.ofReal_le_ofReal H
    rwa [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hV0 hVt),ENNReal.ofReal_toReal hVt,
      ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat] at H'
  have hpt(z:BVSpace d):ENNReal.ofReal (k (x-z))*E z≤
      (2:ℝ≥0∞)^d/V*(ball y (2*R)).indicator E z :=by
    by_cases hz:z∈ball y (2*R)
    · rw [indicator_of_mem hz]
      exact mul_le_mul_right' (hK z) _
    · have hker:k (x-z)=0:=by
        by_contra hkn
        have hS:x-z∈Function.support k:=hkn
        change x-z∈Function.support (φ.normed volume) at hS
        rw [φ.support_normed_eq,mem_ball,dist_zero_right,←dist_eq_norm,dist_comm] at hS
        exact hz (by
          change dist z y<2*R
          exact (dist_triangle z x y).trans_lt (by linarith [show dist x y≤R from hxy]))
      rw [hker,ENNReal.ofReal_zero,zero_mul]
      exact zero_le _
  have hVol:volume (ball y (2*R))=(2:ℝ≥0∞)^d*V:=by
    unfold V
    rw [volume_ball_scale y hR2,volume_ball_scale (0:BVSpace d) hR,mul_pow,
      ENNReal.ofReal_mul (by positivity :0≤(2:ℝ)^d),ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat,mul_assoc]
  have hEV:AEMeasurable ((ball y (2*R)).indicator E) volume:=
    ((hu.aestronglyMeasurable.aemeasurable.sub aemeasurable_const).abs.ennreal_ofReal).indicator measurableSet_ball
  calc
    _≤∫⁻ z,ENNReal.ofReal (k (x-z))*E z:=mollification_constant_error hu n x L
    _≤∫⁻ z,(2:ℝ≥0∞)^d/V*(ball y (2*R)).indicator E z:=lintegral_mono hpt
    _=(2:ℝ≥0∞)^d/V*(∫⁻ z in ball y (2*R),E z):=by
      rw [lintegral_const_mul'' _ hEV,lintegral_indicator measurableSet_ball]
    _=(2:ℝ≥0∞)^d/V*(posBallAvg E y (2*R)*((2:ℝ≥0∞)^d*V)):=by rw [←hVol,posAvg_mul_vol E y hR2]
    _=_:=by
      change (2:ℝ≥0∞)^d/V*(posBallAvg E y (2*R)*((2:ℝ≥0∞)^d*V))=4^d*posBallAvg E y (2*R)
      simp only [div_eq_mul_inv]
      rw [show (4:ℝ≥0∞)^d=2^d*2^d by rw [←mul_pow];norm_num]
      calc
        _ = (2^d*2^d*posBallAvg E y (2*R))*(V*V⁻¹) := by ac_rfl
        _ = _ := by rw [ENNReal.mul_inv_cancel hV0 hVt,mul_one]

def strongApproxValue {d:ℕ} (u:BVSpace d→ℝ) (y:BVSpace d) (L:ℝ):Prop:=
  Tendsto (fun r:ℝ=>posBallAvg (fun z=>ENNReal.ofReal |u z-L|) y r) (𝓝[>] 0) (𝓝 0)

theorem mollification_uniform_at_strongApproxValue {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (y:BVSpace d) (L:ℝ) (hL:strongApproxValue u y L)
    {δ:ℝ} (hδ:0<δ):
    ∀ᶠ n:ℕ in atTop,∀ x:BVSpace d,dist x y≤(shrinkingBump d n).rOut→
       |mollification u n x-L|<δ := by
  have hT:Tendsto (fun n:ℕ=>2*(shrinkingBump d n).rOut) atTop (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall fun n=>mul_pos (by norm_num) (shrinkingBump d n).rOut_pos⟩
    simpa using (tendsto_const_nhds (x:=(2:ℝ))).mul (shrinkingBump_radius_tends d)
  have H:=(ENNReal.continuous_const_mul (by simp:(4:ℝ≥0∞)^d≠⊤)).continuousAt.tendsto.comp (hL.comp hT)
  have H':∀ᶠ n:ℕ in atTop,(4:ℝ≥0∞)^d*posBallAvg (fun z=>ENNReal.ofReal |u z-L|) y (2*(shrinkingBump d n).rOut)<ENNReal.ofReal δ:=by
    have HH:(4:ℝ≥0∞)^d*0<ENNReal.ofReal δ:=by simp [ENNReal.ofReal_pos.mpr hδ]
    exact H.eventually (Iio_mem_nhds HH)
  filter_upwards [H'] with n hn x hx
  exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp ((mollification_near_mean hu n x y L hx).trans_lt hn)

end
end R136
