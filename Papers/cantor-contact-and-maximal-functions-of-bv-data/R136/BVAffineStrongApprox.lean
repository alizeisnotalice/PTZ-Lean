import R136.BVAffineBall
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1200000

lemma posBallAvg_const_mul {d:ℕ} (f:BVSpace d→ℝ≥0∞) (x:BVSpace d) (s:ℝ) (c:ℝ≥0∞) (hc:c≠⊤):
    posBallAvg (fun y=>c*f y) x s=c*posBallAvg f x s:=by
  unfold posBallAvg
  rw [lintegral_const_mul' _ _ hc]
  simp only [div_eq_mul_inv,mul_assoc]

lemma strongApproxValue_rescale {d:ℕ} {u:BVSpace d→ℝ} (c y:BVSpace d) {r a L:ℝ}
    (hr:0<r) (ha:0<a) (h:strongApproxValue u (rescaleHomeo c r hr.ne' y) L):
    strongApproxValue (rescaleDatum u c r a 0 hr.ne') y (L/a):=by
  unfold strongApproxValue at *
  have hR:Tendsto (fun s:ℝ=>r*s) (𝓝[>] 0) (𝓝[>] (0:ℝ)):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using ((continuous_const.mul continuous_id).continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with s hs
      exact mul_pos hr hs
  have H:=h.comp hR
  have H':Tendsto (fun s=>ENNReal.ofReal a⁻¹*posBallAvg (fun z=>ENNReal.ofReal |u z-L|) (rescaleHomeo c r hr.ne' y) (r*s))
      (𝓝[>] 0) (𝓝 0):=by
    simpa using (ENNReal.continuous_const_mul (a:=ENNReal.ofReal a⁻¹) ENNReal.ofReal_ne_top).continuousAt.tendsto.comp H
  apply H'.congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with s hs
  have E:(fun z=>ENNReal.ofReal |rescaleDatum u c r a 0 hr.ne' z-L/a|)=
      fun z=>ENNReal.ofReal a⁻¹*ENNReal.ofReal |u (rescaleHomeo c r hr.ne' z)-L|:=by
    funext z
    rw [show rescaleDatum u c r a 0 hr.ne' z-L/a=a⁻¹*(u (rescaleHomeo c r hr.ne' z)-L) by simp [rescaleDatum,div_eq_inv_mul];ring,
      abs_mul,abs_of_nonneg (inv_nonneg.mpr ha.le),ENNReal.ofReal_mul (inv_nonneg.mpr ha.le)]
  rw [E,posBallAvg_const_mul _ _ _ _ ENNReal.ofReal_ne_top,affine_posBallAvg c y hr hs (fun z=>ENNReal.ofReal |u z-L|)]

end
end R136
