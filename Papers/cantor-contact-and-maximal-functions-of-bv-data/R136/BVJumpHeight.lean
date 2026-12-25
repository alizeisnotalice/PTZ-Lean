import R136.BVGraphSurfaceMeasure
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

lemma surfaceMeasure_null_iff {n:ℕ} (S:Set (BVSpace (n+1))):
    surfaceMeasure n S=0 ↔ μH[(n:ℝ)] S=0:=by
  unfold surfaceMeasure
  rw [Measure.smul_apply,smul_eq_mul,mul_eq_zero]
  exact or_iff_right (surfaceFactor_pos n).ne'

lemma surfaceMeasure_ac_hausdorff (n:ℕ):surfaceMeasure n≪(μH[(n:ℝ)]:Measure (BVSpace (n+1))):=
  fun S h=>(surfaceMeasure_null_iff S).mpr h

lemma hausdorff_ac_surfaceMeasure (n:ℕ):(μH[(n:ℝ)]:Measure (BVSpace (n+1)))≪surfaceMeasure n:=
  fun S h=>(surfaceMeasure_null_iff S).mp h

lemma volume_closedBall_scale_actual {n:ℕ} [Nonempty (Fin n)] (x:BVSpace n) {r:ℝ} (hr:0<r):
    volume (closedBall x r)=ENNReal.ofReal (r^n)*unitVolume n:=by
  have hEq:volume (closedBall x r)=volume (ball x r):=by
    have H:=measure_diff ball_subset_closedBall (measurableSet_ball (x:=x) (ε:=r)).nullMeasurableSet
      (measure_ball_lt_top (μ:=volume)).ne
    rw [closedBall_diff_ball,sphere_volume_null] at H
    exact le_antisymm (tsub_eq_zero_iff_le.mp H.symm) (measure_mono ball_subset_closedBall)
  rw [hEq,volume_ball_scale x hr]

/-- A finite positive-radius open-ball density limit is unchanged by
using closed balls. This keeps Besicovitch differentiations literal. -/
theorem open_density_to_closed {d:ℕ} (μ:Measure (BVSpace d)) [IsFiniteMeasure μ]
    (x:BVSpace d) (n:ℕ) {L:ℝ} (hL:0≤L)
    (hT:Tendsto (fun r:ℝ=>(μ (ball x r)).toReal/r^n) (𝓝[>] 0) (𝓝 L)):
    Tendsto (fun r:ℝ=>(μ (closedBall x r)).toReal/r^n) (𝓝[>] 0) (𝓝 L):=by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    filter_upwards [hT.eventually (Ioi_mem_nhds hb),self_mem_nhdsWithin] with r h hr
    exact h.trans_le (div_le_div_of_nonneg_right (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono ball_subset_closedBall)) (pow_nonneg hr.le _))
  · intro b hb
    have hCont:ContinuousAt (fun t:ℝ=>L*t^n) 1:=continuous_const.mul (continuous_id.pow _) |>.continuousAt
    have HE:∀ᶠ t:ℝ in 𝓝[>] (1:ℝ),L*t^n<b:=hCont.continuousWithinAt.tendsto.eventually (Iio_mem_nhds (by simpa using hb))
    obtain ⟨c,hc,hcb⟩:=((show ∀ᶠ c:ℝ in 𝓝[>] (1:ℝ),1<c from self_mem_nhdsWithin).and HE).exists
    have hc0:0<c:=zero_lt_one.trans hc
    have hS:Tendsto (fun r:ℝ=>c*r) (𝓝[>] (0:ℝ)) (𝓝[>] 0):=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using (show ContinuousAt (fun r:ℝ=>c*r) 0 from continuousAt_const.mul continuousAt_id).continuousWithinAt.tendsto,
        (show ∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0<r from self_mem_nhdsWithin).mono fun r hr=>mul_pos hc0 hr⟩
    have HT:Tendsto (fun r:ℝ=>(μ (ball x (c*r))).toReal/(c*r)^n*c^n) (𝓝[>] 0) (𝓝 (L*c^n)):=
      (hT.comp hS).mul_const _
    filter_upwards [HT.eventually (Iio_mem_nhds hcb),self_mem_nhdsWithin] with r h hr
    have hBR:closedBall x r⊆ball x (c*r):=closedBall_subset_ball (by nlinarith [mul_pos hr (sub_pos.mpr hc)])
    have H: (μ (closedBall x r)).toReal/r^n≤(μ (ball x (c*r))).toReal/r^n:=
      div_le_div_of_nonneg_right (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hBR)) (pow_nonneg hr.le _)
    refine H.trans_lt ?_
    have HE:(μ (ball x (c*r))).toReal/(c*r)^n*c^n=(μ (ball x (c*r))).toReal/r^n:=by rw [mul_pow];field_simp [hc0.ne',(show 0<r from hr).ne'];ring
    rwa [←HE]

/-- The height is a measurable scalar recovered directly from dyadic
variation densities. On the actual jump set it equals the difference
between the two genuine traces. -/
def BVJumpHeight {n:ℕ} (μ:Measure (BVSpace (n+1))) (x:BVSpace (n+1)):ℝ≥0∞:=
  liminf (fun k:ℕ=>μ (ball x (dyadicRadius k))/(ENNReal.ofReal ((dyadicRadius k)^n)*unitVolume n)) atTop

lemma BVJumpHeight_measurable {n:ℕ} (μ:Measure (BVSpace (n+1))):Measurable (BVJumpHeight μ):=by
  unfold BVJumpHeight
  exact Measurable.liminf (fun k:ℕ=>(actual_ball_mass_lsc μ (dyadicRadius k)).measurable.div measurable_const)

lemma BVJumpHeight_eq_of_density {n:ℕ} (μ:Measure (BVSpace (n+1))) [IsFiniteMeasure μ]
    (x:BVSpace (n+1)) {h:ℝ} (hh:0≤h)
    (hT:Tendsto (fun r:ℝ=>(μ (ball x r)).toReal/r^n) (𝓝[>] 0) (𝓝 (h*(unitVolume n).toReal))):
    BVJumpHeight μ x=ENNReal.ofReal h:=by
  have hS:Tendsto dyadicRadius atTop (𝓝[>] (0:ℝ)):=
    tendsto_nhdsWithin_iff.mpr ⟨dyadicRadius_tends,Eventually.of_forall dyadicRadius_pos⟩
  let V:ℝ:=(unitVolume n).toReal
  have hV:0<V:=ENNReal.toReal_pos (unitVolume_pos n).ne' (unitVolume_ne_top n)
  have HT:Tendsto (fun k:ℕ=>(μ (ball x (dyadicRadius k))).toReal/(dyadicRadius k)^n/V) atTop (𝓝 h):=by
    have H: Tendsto (fun k:ℕ=>(μ (ball x (dyadicRadius k))).toReal/(dyadicRadius k)^n/V) atTop (𝓝 (h*V/V)):=(hT.comp hS).div_const V
    rwa [mul_div_cancel_right₀ _ hV.ne'] at H
  have H:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp HT
  have HE(k:ℕ):ENNReal.ofReal ((μ (ball x (dyadicRadius k))).toReal/(dyadicRadius k)^n/V)=
      μ (ball x (dyadicRadius k))/(ENNReal.ofReal ((dyadicRadius k)^n)*unitVolume n):=by
    rw [ENNReal.ofReal_div_of_pos hV,ENNReal.ofReal_div_of_pos (pow_pos (dyadicRadius_pos k) _),
      ENNReal.ofReal_toReal (measure_ne_top _ _),show ENNReal.ofReal V=unitVolume n from ENNReal.ofReal_toReal (unitVolume_ne_top n),
      ]
    simp only [div_eq_mul_inv]
    rw [ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (pow_pos (dyadicRadius_pos k) _)).ne') (Or.inl ENNReal.ofReal_ne_top),mul_assoc]
  exact (H.congr HE).liminf_eq

end
end R136
