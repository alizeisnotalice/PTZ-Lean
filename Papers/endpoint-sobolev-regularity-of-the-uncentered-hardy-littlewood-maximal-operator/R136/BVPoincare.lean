import R136.BVPoincarePair
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1700000

def realBallMean {d:ℕ} (u:BVSpace d→ℝ) (c:BVSpace d) (r:ℝ):ℝ:=
  (volume (ball c r)).toReal⁻¹*(∫ x in ball c r,u x)

lemma localIntegrable_ball {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (c:BVSpace d) (r:ℝ):
    IntegrableOn u (ball c r) volume :=
  (hu.integrableOn_isCompact (isCompact_closedBall c r)).mono_set ball_subset_closedBall

lemma mean_deviation_bound {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (c x:BVSpace d) {r:ℝ} (hr:0< r):
    ENNReal.ofReal |u x-realBallMean u c r| ≤ (volume (ball c r))⁻¹*(∫⁻ y in ball c r,ENNReal.ofReal |u y-u x|):=by
  let μ:=volume.restrict (ball c r)
  let v:ℝ≥0∞:=volume (ball c r)
  have hv0:v≠0:=(measure_ball_pos volume c hr).ne'
  have hvt:v≠⊤:=measure_ball_lt_top.ne
  have hv:0<v.toReal:=ENNReal.toReal_pos hv0 hvt
  letI:IsFiniteMeasure μ:=⟨by simpa [μ,v] using (measure_ball_lt_top (μ:=volume) (x:=c) (r:=r))⟩
  have hI:Integrable u μ:=localIntegrable_ball hu c r
  have hE:Integrable (fun y=>u y-u x) μ:=hI.sub (integrable_const _)
  have heq:realBallMean u c r-u x=v.toReal⁻¹*(∫ y,u y-u x ∂μ):=by
    rw [integral_sub hI (integrable_const _),integral_const,smul_eq_mul]
    simp only [μ,Measure.real_def,Measure.restrict_apply_univ]
    unfold realBallMean
    change v.toReal⁻¹*(∫ y,u y ∂μ)-u x=v.toReal⁻¹*((∫ y,u y ∂μ)-v.toReal*u x)
    field_simp [hv.ne']
  rw [abs_sub_comm,heq,abs_mul,abs_of_nonneg (inv_nonneg.mpr hv.le),ENNReal.ofReal_mul (inv_nonneg.mpr hv.le),ENNReal.ofReal_inv_of_pos hv,ENNReal.ofReal_toReal hvt]
  apply mul_le_mul_left'
  rw [←Real.norm_eq_abs]
  refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans_eq ?_
  rw [ofReal_integral_eq_lintegral_ofReal hE.norm (Eventually.of_forall fun _=>norm_nonneg _)]
  simp only [Real.norm_eq_abs,μ]

/-- Genuine ball BV Poincaré estimate: the mean on the inner open ball is
used and the variation is measured on any strictly larger open ball. -/
theorem bv_poincare_ball {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (c:BVSpace d)
    {r R:ℝ} (hr:0< r) (hR:r<R):
    (∫⁻ x in ball c r,ENNReal.ofReal |u x-realBallMean u c r|) ≤
      (2:ℝ≥0∞)^d*ENNReal.ofReal (2*r)*G.mass (ball c R):=by
  let V:=volume (ball c r)
  have hV0:V≠0:=(measure_ball_pos volume c hr).ne'
  have hVt:V≠⊤:=measure_ball_lt_top.ne
  have hV:volume (ball (0:BVSpace d) (2*r))=(2:ℝ≥0∞)^d*V:=by
    unfold V
    rw [volume_ball_scale (0:BVSpace d) (by positivity:0<2*r),volume_ball_scale c hr,mul_pow,
      ENNReal.ofReal_mul (by positivity:0≤ (2:ℝ)^d),ENNReal.ofReal_pow (by norm_num:0≤ (2:ℝ)),ENNReal.ofReal_ofNat,mul_assoc]
  calc
    _≤ ∫⁻ x in ball c r,V⁻¹*(∫⁻ y in ball c r,ENNReal.ofReal |u y-u x|):=lintegral_mono (mean_deviation_bound hu c · hr)
    _=V⁻¹*(∫⁻ x in ball c r,∫⁻ y in ball c r,ENNReal.ofReal |u y-u x|):=
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hV0)
    _≤V⁻¹*((2:ℝ≥0∞)^d*V*(ENNReal.ofReal (2*r)*G.mass (ball c R))):=by
      apply mul_le_mul_left'
      rw [←hV]
      exact ball_pair_integral hu G c hr hR
    _=_:=by
      calc
        _=(V⁻¹*V)*((2:ℝ≥0∞)^d*ENNReal.ofReal (2*r)*G.mass (ball c R)):=by ac_rfl
        _=_:=by rw [ENNReal.inv_mul_cancel hV0 hVt,one_mul]

end
end R136
