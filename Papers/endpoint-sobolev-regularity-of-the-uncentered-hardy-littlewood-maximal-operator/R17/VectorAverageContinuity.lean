import R17.JointAverageStability
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient Pointwise
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ}[Nonempty (Fin d)]

lemma vectorBallAvg_eq (F:X d→X d)(c:X d){r:ℝ}(hr:0<r):
    vectorBallAvg F c r=((volume (ball c r)).toReal)⁻¹ • ∫y in ball c r,F y ∂volume:=by
  unfold vectorBallAvg
  have htrans : ∫ y in ball c r, F y ∂volume =
      ∫ w in ball (0 : X d) r, F (c+w) ∂volume := by
    have hm := measurePreserving_add_left (volume : Measure (X d)) c
    have hpre : (fun w => c+w) ⁻¹' ball c r = ball 0 r := by
      ext w; simp [mem_ball, dist_eq_norm]
    have h := hm.setIntegral_preimage_emb (measurableEmbedding_addLeft c) F (ball c r)
    rw [hpre] at h
    exact h.symm
  have hball : r • ball (0 : X d) 1 = ball 0 r := by
    rw [_root_.smul_ball hr.ne']
    simp [Real.norm_of_nonneg hr.le]
  have hscale := Measure.setIntegral_comp_smul_of_pos (volume : Measure (X d))
    (fun w => F (c+w)) (ball 0 1) hr
  simp only [finrank_euclideanSpace_fin, hball] at hscale
  have hv : (volume (ball c r)).toReal =
      r^d * (volume (ball (0:X d) 1)).toReal := by
    rw [R136.volume_ball_scale c hr, R136.unitVolume]
    simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  rw [htrans,hv,hscale,smul_smul]
  congr 1
  rw [mul_inv_rev]

lemma vectorBallAvg_continuous_of_continuous (F:X d→X d)(hF:Continuous F):
    Continuous (fun p:X d×ℝ=>vectorBallAvg F p.1 p.2):=by
  unfold vectorBallAvg
  have hSet : ball (0 : X d) 1 =ᵐ[(volume : Measure (X d))] closedBall 0 1 := by
    exact ae_eq_of_subset_of_measure_ge ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume 0 1).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne
  have hI : (fun p : X d × ℝ =>
      ∫ u in ball (0 : X d) 1, F (p.1+p.2 • u) ∂volume) =
      fun p : X d × ℝ => ∫ u in closedBall (0:X d) 1, F (p.1+p.2 • u) ∂volume := by
    funext p
    exact setIntegral_congr_set hSet
  apply Continuous.const_smul
  rw [hI]
  apply continuous_parametric_integral_of_continuous (μ := (volume : Measure (X d)))
    (f := fun p : X d × ℝ => fun u : X d => F (p.1+p.2 • u)) _ (isCompact_closedBall _ _)
  dsimp [Function.uncurry]
  fun_prop

lemma vectorBallAvg_continuousAt_of_pos {F:X d→X d}(hF:Integrable F volume)
    (p:X d×ℝ)(hp:0<p.2):
    ContinuousAt (fun z:X d×ℝ=>vectorBallAvg F z.1 z.2) p:=by
  let U:Set (X d×ℝ):={z|p.2/2<z.2}
  have hU:IsOpen U:=isOpen_lt continuous_const continuous_snd
  have hpU:p∈U:=by change p.2/2<p.2;linarith
  have ht:0<p.2/2:=half_pos hp
  have H:∀n:ℕ,∃f:X d→X d,Continuous f ∧ Integrable f volume ∧
      (∫x,‖F x-f x‖)<1/(n+1:ℝ):=by
    intro n
    have he:0<1/(n+1:ℝ):=by positivity
    obtain ⟨f,hf,hI,hfc,hfi⟩:=hF.exists_hasCompactSupport_integral_sub_le (μ:=volume) (half_pos he)
    exact ⟨f,hfc,hfi,hI.trans_lt (by linarith)⟩
  choose fs hfs hfi hFe using H
  have hT:TendstoUniformlyOn (fun n z=>vectorBallAvg (fs n) z.1 z.2)
      (fun z=>vectorBallAvg F z.1 z.2) atTop U:=by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h0:0<(volume (ball (0:X d) (p.2/2))).toReal:=ENNReal.toReal_pos (measure_ball_pos volume _ ht).ne' measure_ball_lt_top.ne
    obtain ⟨N,hN⟩:=exists_nat_gt (1/(ε*(volume (ball (0:X d) (p.2/2))).toReal))
    filter_upwards [eventually_ge_atTop N] with n hn z hz
    rw [dist_eq_norm]
    have hB:=vectorBallAvg_L1_bound hF (hfi n) z.1 ht (le_of_lt hz)
    apply hB.trans_lt
    apply (div_lt_iff₀ h0).mpr
    have hN':1/(ε*(volume (ball (0:X d) (p.2/2))).toReal)<(n:ℝ)+1:=by
      exact hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
    have hm:0<ε*(volume (ball (0:X d) (p.2/2))).toReal:=mul_pos hε h0
    have H':1/(n+1:ℝ)<ε*(volume (ball (0:X d) (p.2/2))).toReal:=by
      apply (div_lt_iff₀ (by positivity : 0<(n+1:ℝ))).mpr
      have hH:1<((n:ℝ)+1)*(ε*(volume (ball (0:X d) (p.2/2))).toReal):=(div_lt_iff₀ hm).mp hN'
      simpa [mul_comm] using hH
    exact (hFe n).trans H'
  exact (hT.continuousOn (Eventually.of_forall fun n=>(vectorBallAvg_continuous_of_continuous _ (hfs n)).continuousOn)).continuousAt (hU.mem_nhds hpU)

end
end R17
