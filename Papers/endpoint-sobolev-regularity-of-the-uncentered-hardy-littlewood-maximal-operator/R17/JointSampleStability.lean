import R17.ActualSampleErrors
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1700000
variable {d:ℕ}[Nonempty (Fin d)]

lemma scalar_positive_joint_continuity {g:X d→ℝ}{F:X d→X d}
    (hg:Integrable g volume)(hF:WeakGradient g F)(q:X d×ℝ)(hq:0<q.2):
    ContinuousAt (fun z:X d×ℝ=>ballAvg g z.1 z.2) q:=
  (actual_ballAvg_joint_derivative hg hF q hq).continuousAt

lemma scalar_sample_L1_bound {g h:X d→ℝ}(hg:Integrable g volume)(hh:Integrable h volume)
    (c:X d){r t:ℝ}(ht:0<t)(htr:t≤r):
    |ballAvg g c r-ballAvg h c r|≤(∫y,|g y-h y|)/(volume (ball (0:X d) t)).toReal:=by
  refine (scalar_sample_error hg hh c (ht.trans_le htr)).trans ?_
  unfold ballAvg
  exact (div_le_div_of_nonneg_right (setIntegral_le_integral (hg.sub hh).abs (Eventually.of_forall fun _=>abs_nonneg _)) ENNReal.toReal_nonneg).trans
    (div_le_div_of_nonneg_left (integral_nonneg fun _=>abs_nonneg _) (ENNReal.toReal_pos (measure_ball_pos volume _ ht).ne' measure_ball_lt_top.ne) (volume_ball_radius_mono_real 0 c ht htr))

theorem joint_sample_stability {g:X d→ℝ}{F:X d→X d}
    (hg:Integrable g volume)(hF:WeakGradient g F)
    (gs:ℕ→X d→ℝ)(Fs:ℕ→X d→X d)
    (hgs:∀ n,Integrable (gs n) volume)(hFs:∀ n,Integrable (Fs n) volume)
    (hG:Tendsto (fun n=>∫y,|gs n y-g y| ∂volume) atTop (𝓝 0))
    (hV:Tendsto (fun n=>∫y,‖Fs n y-F y‖ ∂volume) atTop (𝓝 0))
    {α:ℝ}(αs:ℕ→ℝ)(hαT:Tendsto αs atTop (𝓝 α))(x:X d)
    (k:ℕ→ℕ)(hk:Tendsto k atTop atTop)(ps:ℕ→ℝ×X d)(p:ℝ×X d)
    (hpT:Tendsto ps atTop (𝓝 p))(hp:0<p.1):
    Tendsto (fun n=>ballAvg (gs (k n)) (x+(αs (k n)*(ps n).1) • (ps n).2) (ps n).1) atTop
      (𝓝 (ballAvg g (x+(α*p.1) • p.2) p.1)) ∧
    Tendsto (fun n=>vectorBallAvg (Fs (k n)) (x+(αs (k n)*(ps n).1) • (ps n).2) (ps n).1) atTop
      (𝓝 (vectorBallAvg F (x+(α*p.1) • p.2) p.1)):=by
  let q:X d×ℝ:=(x+(α*p.1) • p.2,p.1)
  let qs:ℕ→X d×ℝ:=fun n=>(x+(αs (k n)*(ps n).1) • (ps n).2,(ps n).1)
  have hpr:Tendsto (fun n=>(ps n).1) atTop (𝓝 p.1):=continuous_fst.continuousAt.tendsto.comp hpT
  have hpz:Tendsto (fun n=>(ps n).2) atTop (𝓝 p.2):=continuous_snd.continuousAt.tendsto.comp hpT
  have hqc:Tendsto qs atTop (𝓝 q):=by
    unfold qs q
    exact (tendsto_const_nhds.add (((hαT.comp hk).mul hpr).smul hpz)).prodMk_nhds hpr
  let t:=p.1/2
  have ht:0<t:=half_pos hp
  have hrad:∀ᶠ n in atTop,t≤(qs n).2:=hpr.eventually (Ici_mem_nhds (by dsimp [t];linarith))
  have hTg:Tendsto (fun n=>ballAvg g (qs n).1 (qs n).2) atTop (𝓝 (ballAvg g q.1 q.2)):=
    (scalar_positive_joint_continuity hg hF q hp).tendsto.comp hqc
  have hTf:Tendsto (fun n=>vectorBallAvg F (qs n).1 (qs n).2) atTop (𝓝 (vectorBallAvg F q.1 q.2)):=
    (vectorBallAvg_continuousAt_of_pos hF.1 q hp).tendsto.comp hqc
  have hGe:Tendsto (fun n=>ballAvg (gs (k n)) (qs n).1 (qs n).2-ballAvg g (qs n).1 (qs n).2) atTop (𝓝 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    -- norm convergence from radius floor and uniform L1 kernel control
    have hB:Tendsto (fun n=>(∫y,|gs (k n) y-g y|)/(volume (ball (0:X d) t)).toReal) atTop (𝓝 0):=by
      simpa using (hG.comp hk).div_const (volume (ball (0:X d) t)).toReal
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB (Eventually.of_forall fun _=>norm_nonneg _)
    filter_upwards [hrad] with n hn
    rw [Real.norm_eq_abs]
    exact scalar_sample_L1_bound (hgs (k n)) hg (qs n).1 ht hn
  have hVe:Tendsto (fun n=>vectorBallAvg (Fs (k n)) (qs n).1 (qs n).2-vectorBallAvg F (qs n).1 (qs n).2) atTop (𝓝 0):=by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hB:Tendsto (fun n=>(∫y,‖Fs (k n) y-F y‖)/(volume (ball (0:X d) t)).toReal) atTop (𝓝 0):=by
      simpa using (hV.comp hk).div_const (volume (ball (0:X d) t)).toReal
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB (Eventually.of_forall fun _=>norm_nonneg _)
    filter_upwards [hrad] with n hn
    exact vectorBallAvg_L1_bound (hFs (k n)) hF.1 (qs n).1 ht hn
  exact ⟨by simpa only [sub_add_cancel,zero_add,q,qs] using hGe.add hTg,
    by simpa only [sub_add_cancel,zero_add,q,qs] using hVe.add hTf⟩

end
end R17
