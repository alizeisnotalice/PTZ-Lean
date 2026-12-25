import R17.ActualSampleErrors
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1300000
variable {d:ℕ}[Nonempty (Fin d)]

lemma joint_small_scalar_sample {g:X d→ℝ}(hg:Integrable g volume)
    (gs:ℕ→X d→ℝ)(hgs:∀n,Integrable (gs n) volume)
    (x:X d){A:ℝ}(hA:0≤A)(αs:ℕ→ℝ)(hαs:∀n,0≤αs n∧αs n≤A)
    (hStrong:strongApproxValue g x (g x))
    (hFin:∀n,posMax A (fun y=>ENNReal.ofReal |gs n y-g y|) x≠⊤)
    (hErr:Tendsto (fun n=>actualMaxReal A (fun y=>|gs n y-g y|) x) atTop (𝓝 0)):
    ∀ε:ℝ,0<ε→∃t:ℝ,0<t∧∀ᶠ n in atTop,∀p:ℝ×X d,0<p.1→p.1<t→‖p.2‖≤1→
      |ballAvg (gs n) (x+(αs n*p.1) • p.2) p.1-g x|<ε:=by
  intro ε hε
  obtain ⟨t,ht,hT⟩:=strong_scale_error hA hStrong (ε/2) (half_pos hε)
  refine ⟨t,ht,?_⟩
  filter_upwards [hErr.eventually (Iio_mem_nhds (half_pos hε))] with n hn p hp hpt hz
  let c:=x+(αs n*p.1) • p.2
  have hc:dist c x≤A*p.1:=by
    unfold c
    rw [dist_eq_norm,add_sub_cancel_left]
    exact (offset_admissible (hαs n).1 hp hz).trans (mul_le_mul_of_nonneg_right (hαs n).2 hp.le)
  have hS:|ballAvg g c p.1-g x|<ε/2:=
    (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mp ((scalar_sample_error_const hg c x hp).trans_lt (hT p.1 hp hpt c hc))
  have hE:|ballAvg (gs n) c p.1-ballAvg g c p.1|<ε/2:=by
    have hSample:=posAvg_le_max (g:=fun y=>ENNReal.ofReal |gs n y-g y|) hp hc
    have hI:Integrable (fun y=>|gs n y-g y|) volume:=((hgs n).sub hg).abs
    rw [posBallAvg_real hI (fun _=>abs_nonneg _) c hp] at hSample
    have hB:=ENNReal.toReal_mono (hFin n) hSample
    have h0:0≤ballAvg (fun y=>|gs n y-g y|) c p.1:=div_nonneg (integral_nonneg fun _=>abs_nonneg _) ENNReal.toReal_nonneg
    rw [ENNReal.toReal_ofReal h0] at hB
    exact (scalar_sample_error (hgs n) hg c hp).trans_lt (hB.trans_lt hn)
  change |ballAvg (gs n) c p.1-g x|<ε
  exact (abs_sub_le _ _ _).trans_lt (by linarith)

lemma joint_small_vector_sample {F:X d→X d}(hF:Integrable F volume)
    (Fs:ℕ→X d→X d)(hFs:∀n,Integrable (Fs n) volume)
    (x:X d){A:ℝ}(hA:0≤A)(αs:ℕ→ℝ)(hαs:∀n,0≤αs n∧αs n≤A)
    (hStrong:Tendsto (fun r:ℝ=>posBallAvg (fun y=>ENNReal.ofReal ‖F y-F x‖) x r) (𝓝[>] 0) (𝓝 0))
    (hFin:∀n,posMax A (fun y=>ENNReal.ofReal ‖Fs n y-F y‖) x≠⊤)
    (hErr:Tendsto (fun n=>actualMaxReal A (fun y=>‖Fs n y-F y‖) x) atTop (𝓝 0)):
    ∀ε:ℝ,0<ε→∃t:ℝ,0<t∧∀ᶠ n in atTop,∀p:ℝ×X d,0<p.1→p.1<t→‖p.2‖≤1→
      ‖vectorBallAvg (Fs n) (x+(αs n*p.1) • p.2) p.1-F x‖<ε:=by
  intro ε hε
  obtain ⟨t,ht,hT⟩:=strong_scale_error hA hStrong (ε/2) (half_pos hε)
  refine ⟨t,ht,?_⟩
  filter_upwards [hErr.eventually (Iio_mem_nhds (half_pos hε))] with n hn p hp hpt hz
  let c:=x+(αs n*p.1) • p.2
  have hc:dist c x≤A*p.1:=by
    unfold c
    rw [dist_eq_norm,add_sub_cancel_left]
    exact (offset_admissible (hαs n).1 hp hz).trans (mul_le_mul_of_nonneg_right (hαs n).2 hp.le)
  have hS:‖vectorBallAvg F c p.1-F x‖<ε/2:=
    (ENNReal.ofReal_lt_ofReal_iff (half_pos hε)).mp ((vector_sample_error_const hF c (F x) hp).trans_lt (hT p.1 hp hpt c hc))
  have hE:‖vectorBallAvg (Fs n) c p.1-vectorBallAvg F c p.1‖<ε/2:=by
    have hSample:=posAvg_le_max (g:=fun y=>ENNReal.ofReal ‖Fs n y-F y‖) hp hc
    have hI:Integrable (fun y=>‖Fs n y-F y‖) volume:=((hFs n).sub hF).norm
    rw [posBallAvg_real hI (fun _=>norm_nonneg _) c hp] at hSample
    have hB:=ENNReal.toReal_mono (hFin n) hSample
    have h0:0≤ballAvg (fun y=>‖Fs n y-F y‖) c p.1:=div_nonneg (integral_nonneg fun _=>norm_nonneg _) ENNReal.toReal_nonneg
    rw [ENNReal.toReal_ofReal h0] at hB
    exact (vector_sample_error (hFs n) hF c hp).trans_lt (hB.trans_lt hn)
  change ‖vectorBallAvg (Fs n) c p.1-F x‖<ε
  rw [←dist_eq_norm]
  exact (dist_triangle _ (vectorBallAvg F c p.1) _).trans_lt (by simp only [dist_eq_norm];linarith)

end
end R17
