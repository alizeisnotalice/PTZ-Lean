import R136.BVIndicatorMean
import R136.DensityEndpoint
import R136.BVUpperDensityHausdorff
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1900000

lemma posBallAvg_real_local {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (hn:∀ x,0≤u x) (x:BVSpace d) {r:ℝ} (hr:0<r):
    posBallAvg (fun y=>ENNReal.ofReal (u y)) x r=ENNReal.ofReal (realBallMean u x r):=by
  let μ:=volume.restrict (ball x r)
  let V:=volume (ball x r)
  have hV0:V≠0:=(measure_ball_pos volume x hr).ne'
  have hVt:V≠⊤:=measure_ball_lt_top.ne
  have hv:0<V.toReal:=ENNReal.toReal_pos hV0 hVt
  have hI:Integrable u μ:=localIntegrable_ball hu x r
  unfold posBallAvg realBallMean
  change (∫⁻ y,ENNReal.ofReal (u y) ∂μ)/V=ENNReal.ofReal (V.toReal⁻¹*(∫ y,u y ∂μ))
  rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hn),
    ENNReal.ofReal_mul (inv_nonneg.mpr hv.le),ENNReal.ofReal_inv_of_pos hv,ENNReal.ofReal_toReal hVt,div_eq_mul_inv,mul_comm]

lemma setIndicator_complement_mean {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (x:BVSpace d) {r:ℝ} (hr:0<r):
    realBallMean (fun y=>1-setIndicator E y) x r=1-realBallMean (setIndicator E) x r:=by
  let μ:=volume.restrict (ball x r)
  let V:ℝ:=(volume (ball x r)).toReal
  have hV:0<V:=ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  letI:IsFiniteMeasure μ:=⟨by unfold μ;rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
  have hI:Integrable (setIndicator E) μ:=localIntegrable_ball (setIndicator_localIntegrable hE) x r
  unfold realBallMean
  change V⁻¹*(∫ y,1-setIndicator E y ∂μ)=1-V⁻¹*(∫ y,setIndicator E y ∂μ)
  rw [integral_sub (integrable_const _) hI,integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,mul_one]
  field_simp [hV.ne']
  rfl

lemma setIndicator_strong_of_endpoint {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (x:BVSpace d)
    (H:Tendsto (realBallMean (setIndicator E) x) (𝓝[>] (0:ℝ)) (𝓝 0) ∨
      Tendsto (realBallMean (setIndicator E) x) (𝓝[>] (0:ℝ)) (𝓝 1)):
    strongApproxValue (setIndicator E) x 0 ∨ strongApproxValue (setIndicator E) x 1:=by
  have hu:=setIndicator_localIntegrable hE
  rcases H with H|H
  · left
    unfold strongApproxValue
    have hEq:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),posBallAvg (fun y=>ENNReal.ofReal |setIndicator E y-0|) x r=
      ENNReal.ofReal (realBallMean (setIndicator E) x r):=by
      filter_upwards [self_mem_nhdsWithin] with r hr
      simp_rw [_root_.sub_zero,abs_of_nonneg (setIndicator_bounds E _).1]
      exact posBallAvg_real_local hu (fun y=>(setIndicator_bounds E y).1) x hr
    have HT:Tendsto (fun r=>ENNReal.ofReal (realBallMean (setIndicator E) x r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
      simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp H
    exact HT.congr' (hEq.mono fun _ h=>h.symm)
  · right
    unfold strongApproxValue
    have hu':LocallyIntegrable (fun y=>1-setIndicator E y) volume:=(locallyIntegrable_const (1:ℝ)).sub hu
    have hn(y:BVSpace d):0≤1-setIndicator E y:=sub_nonneg.mpr (setIndicator_bounds E y).2
    have hEq:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),posBallAvg (fun y=>ENNReal.ofReal |setIndicator E y-1|) x r=
      ENNReal.ofReal (1-realBallMean (setIndicator E) x r):=by
      filter_upwards [self_mem_nhdsWithin] with r hr
      simp_rw [abs_of_nonpos (sub_nonpos.mpr (setIndicator_bounds E _).2),neg_sub]
      rw [posBallAvg_real_local hu' hn x hr,setIndicator_complement_mean hE x hr]
    have HT:Tendsto (fun r=>1-realBallMean (setIndicator E) x r) (𝓝[>] (0:ℝ)) (𝓝 0):=by
      simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub H
    have HH:Tendsto (fun r=>ENNReal.ofReal (1-realBallMean (setIndicator E) x r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
      simpa using ENNReal.continuous_ofReal.continuousAt.tendsto.comp HT
    exact HH.congr' (hEq.mono fun _ h=>h.symm)

/-- All failure points of genuine finite-perimeter indicator approximate
continuity lie in a countable union of finite H^n-measure sets.
This uses real BV Poincare and positive upper-density Vitali covers; no
rectifiability or geometric structure theorem is hidden in the statement. -/
theorem actualPerimeter_indicator_bad_cover {n:ℕ} {E:Set (BVSpace (n+1))} (hE:MeasurableSet E)
    (G:PolarGradient univ (setIndicator E)):
    ∃ A:ℕ→Set (BVSpace (n+1)),(∀ k,μH[(n:ℝ)] (A k)<⊤) ∧
      ∀ x∉⋃k,A k,strongApproxValue (setIndicator E) x 0 ∨ strongApproxValue (setIndicator E) x 1:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let V:ℝ:=(unitVolume (n+1)).toReal
  have hV:0<V:=ENNReal.toReal_pos (unitVolume_pos _).ne' (unitVolume_ne_top _)
  let a(k:ℕ):ℝ:=1/((k:ℝ)+1)
  let c(k:ℕ):ℝ≥0∞:=ENNReal.ofReal (a k*V/((2:ℝ)^(n+1)*2^n))
  let A(k:ℕ):Set (BVSpace (n+1)):=codimUpperDensitySet G.mass (c k) n
  have hk(k:ℕ):0<c k:=ENNReal.ofReal_pos.mpr (by unfold a;positivity)
  refine ⟨A,fun k=> (codimUpperDensitySet_hausdorff_le G.mass (hk k) ENNReal.ofReal_ne_top n).trans_lt
    (ENNReal.div_lt_top (ENNReal.mul_lt_top (ENNReal.pow_lt_top (by norm_num)) G.finite).ne (hk k).ne'),?_⟩
  intro x hx
  let p:=realBallMean (setIndicator E) x
  have hVar:Tendsto (fun r=>p r*(1-p r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro b hb
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact hb.trans_le (mul_nonneg (setIndicator_mean_bounds hE x hr).1 (sub_nonneg.mpr (setIndicator_mean_bounds hE x hr).2))
    · intro b hb
      obtain ⟨k,hk'⟩:=exists_nat_one_div_lt hb
      have hk'' : a k < b:=hk'
      have hxk:x∉A k:=fun h=>hx (mem_iUnion.mpr ⟨k,h⟩)
      change ¬(∀ ε:ℝ,0<ε→∃r:ℝ,0<r ∧ r≤ε ∧ c k*(ENNReal.ofReal r)^n≤G.mass (ball x r)) at hxk
      push_neg at hxk
      obtain ⟨ε,hε,hNo⟩:=hxk
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0<ε/2 by positivity))] with r hr hrε
      have hmid:p r*(1-p r)<a k:=by
        by_contra hn
        have hn':a k≤p r*(1-p r):=le_of_not_gt hn
        have H:=setIndicator_density_midpoint hE G x hr (show 0<a k by unfold a;positivity) hn'
        exact (not_le_of_gt (hNo (2*r) (mul_pos (by norm_num) (show 0<r from hr)) (by linarith [show r<ε/2 from hrε]))) H
      exact hmid.trans hk''
  apply setIndicator_strong_of_endpoint hE x
  exact continuous_density_endpoint (realBallMean_radius_continuousOn (setIndicator_localIntegrable hE) x)
    (fun r hr=>setIndicator_mean_bounds hE x hr) hVar

end
end R136
