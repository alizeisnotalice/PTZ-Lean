import R17.JointBallDerivative
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap
open R136
open scoped ENNReal NNReal Topology Classical Convolution Gradient
noncomputable section
set_option maxHeartbeats 2400000
variable {d:ℕ} [Nonempty (Fin d)]

lemma affine_integrable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F:X d→E}(hF:Integrable F volume)(c:X d){r:ℝ}(hr:0<r):
    Integrable (fun u=>F (c+r • u)) volume:=by
  have H:=hF.comp_add_left c
  exact (integrable_comp_smul_iff volume (fun y=>F (c+y)) hr.ne').mpr H

lemma affine_norm_average_le {F:X d→X d}(hF:Integrable F volume)
    (c:X d){r t:ℝ}(ht:0<t)(htr:t≤r):
    (volume (ball (0:X d) 1)).toReal⁻¹ * ∫u in ball (0:X d) 1,‖F (c+r • u)‖ ∂volume≤
      (∫y,‖F y‖ ∂volume)/(volume (ball (0:X d) t)).toReal:=by
  have hr:=ht.trans_le htr
  rw [←div_eq_inv_mul]
  change unitAvg (fun y=>‖F y‖) c r≤_
  rw [unitAvg_eq_ballAvg _ _ hr]
  unfold R136.ballAvg
  have H: (∫y in ball c r,‖F y‖ ∂volume)≤∫y,‖F y‖ ∂volume:=
    setIntegral_le_integral hF.norm (Eventually.of_forall fun _=>norm_nonneg _)
  exact (div_le_div_of_nonneg_right H ENNReal.toReal_nonneg).trans
    (div_le_div_of_nonneg_left (integral_nonneg fun _=>norm_nonneg _)
      (ENNReal.toReal_pos (measure_ball_pos volume _ ht).ne' measure_ball_lt_top.ne)
      (volume_ball_radius_mono_real 0 c ht htr))

lemma vectorBallAvg_L1_bound {F H:X d→X d} (hF:Integrable F volume)(hH:Integrable H volume)
    (c:X d){r t:ℝ}(ht:0<t)(htr:t≤r):
    ‖vectorBallAvg F c r-vectorBallAvg H c r‖≤
      (∫y,‖F y-H y‖ ∂volume)/(volume (ball (0:X d) t)).toReal:=by
  have hr:=ht.trans_le htr
  have hFI:IntegrableOn (fun u=>F (c+r • u)) (ball 0 1) volume:=(affine_integrable hF c hr).integrableOn
  have hHI:IntegrableOn (fun u=>H (c+r • u)) (ball 0 1) volume:=(affine_integrable hH c hr).integrableOn
  unfold vectorBallAvg
  rw [←smul_sub,←integral_sub hFI hHI,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg)]
  exact (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr ENNReal.toReal_nonneg)).trans
    (affine_norm_average_le (hF.sub hH) c ht htr)

lemma radialBallAvg_integrable {F:X d→X d} (hF:Integrable F volume) (c:X d){r:ℝ}(hr:0<r):
    IntegrableOn (fun u=>@inner ℝ _ _ (F (c+r • u)) u) (ball 0 1) volume:=by
  have hFI:=affine_integrable hF c hr
  apply hFI.norm.integrableOn.mono'
  · exact (hFI.aestronglyMeasurable.inner continuous_id.aestronglyMeasurable).restrict
  · filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (show ‖u‖≤1 from (show ‖u‖<1 by simpa using hu).le) (norm_nonneg _)).trans_eq (mul_one _))

lemma radialBallAvg_L1_bound {F H:X d→X d} (hF:Integrable F volume)(hH:Integrable H volume)
    (c:X d){r t:ℝ}(ht:0<t)(htr:t≤r):
    |radialBallAvg F c r-radialBallAvg H c r|≤
      (∫y,‖F y-H y‖ ∂volume)/(volume (ball (0:X d) t)).toReal:=by
  have hr:=ht.trans_le htr
  unfold radialBallAvg
  rw [←mul_sub,abs_mul,abs_of_nonneg (inv_nonneg.mpr ENNReal.toReal_nonneg),
    ←integral_sub (radialBallAvg_integrable hF c hr) (radialBallAvg_integrable hH c hr)]
  refine (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ENNReal.toReal_nonneg)).trans
    (affine_norm_average_le (hF.sub hH) c ht htr)
  rw [←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_ae ((radialBallAvg_integrable hF c hr).sub (radialBallAvg_integrable hH c hr)).norm
    (affine_integrable (hF.sub hH) c hr).norm.integrableOn
  filter_upwards [ae_restrict_mem measurableSet_ball] with u hu
  change ‖@inner ℝ _ _ (F (c+r • u)) u-@inner ℝ _ _ (H (c+r • u)) u‖≤‖F (c+r • u)-H (c+r • u)‖
  rw [←inner_sub_left,Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans
    ((mul_le_mul_of_nonneg_left (show ‖u‖≤1 from (show ‖u‖<1 by simpa using hu).le) (norm_nonneg _)).trans_eq (mul_one _))

lemma jointAvgDerivative_L1_bound {F H:X d→X d}(hF:Integrable F volume)(hH:Integrable H volume)
    (z:X d×ℝ){t:ℝ}(ht:0<t)(htr:t≤z.2):
    ‖jointAvgDerivative F z-jointAvgDerivative H z‖≤
      2*((∫y,‖F y-H y‖ ∂volume)/(volume (ball (0:X d) t)).toReal):=by
  let B:ℝ:=(∫y,‖F y-H y‖ ∂volume)/(volume (ball (0:X d) t)).toReal
  have hB:0≤B:=div_nonneg (integral_nonneg fun _=>norm_nonneg _) ENNReal.toReal_nonneg
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [ContinuousLinearMap.sub_apply]
  unfold jointAvgDerivative
  simp only [avgDifferential_apply]
  let V:=vectorBallAvg F z.1 z.2-vectorBallAvg H z.1 z.2
  let q:=radialBallAvg F z.1 z.2-radialBallAvg H z.1 z.2
  have he:(@inner ℝ _ _ (vectorBallAvg F z.1 z.2) v.1+radialBallAvg F z.1 z.2*v.2)-
      (@inner ℝ _ _ (vectorBallAvg H z.1 z.2) v.1+radialBallAvg H z.1 z.2*v.2)=
      @inner ℝ _ _ V v.1+q*v.2:=by unfold V q;rw [inner_sub_left];ring
  rw [he,Real.norm_eq_abs]
  have hV:‖V‖≤B:=vectorBallAvg_L1_bound hF hH z.1 ht htr
  have hq:|q|≤B:=radialBallAvg_L1_bound hF hH z.1 ht htr
  have h1:|@inner ℝ _ _ V v.1|≤B*‖v‖:=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hV (norm_fst_le _) (norm_nonneg _) hB)
  have h2:|q*v.2|≤B*‖v‖:=by
    rw [abs_mul]
    exact mul_le_mul hq (by simpa [Real.norm_eq_abs] using norm_snd_le v) (abs_nonneg _) hB
  exact (abs_add_le _ _).trans (by change _≤2*B*‖v‖;linarith)

/-- The actual weak input gradient gives the genuine center and
radius differential of every positive-radius ball average. The proof
passes true W11 mollifications using uniform L1 sample bounds. -/
theorem actual_ballAvg_joint_derivative {g:X d→ℝ}{F:X d→X d}
    (hg:Integrable g volume)(hW:WeakGradient g F)
    (z:X d×ℝ)(hr:0<z.2):
    HasFDerivAt (fun z:X d×ℝ=>R136.ballAvg g z.1 z.2) (jointAvgDerivative F z) z:=by
  obtain ⟨hs,hi,hFi,hT,hFT⟩:=actual_W11_smooth_L1_approx hg hW
  let t:=z.2/2
  have ht:0<t:=by positivity
  let U:Set (X d×ℝ):={p|t<p.2}
  have hU:IsOpen U:=isOpen_lt continuous_const continuous_snd
  have hz:z∈U:=by change t<z.2;dsimp [t];linarith
  have hder:TendstoUniformlyOn (fun n p=>jointAvgDerivative (gradient (mollification g n)) p)
      (jointAvgDerivative F) atTop U:=by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hT':Tendsto (fun n=>2*((∫x,‖gradient (mollification g n) x-F x‖ ∂volume)/
        (volume (ball (0:X d) t)).toReal)) atTop (𝓝 0):=by
      simpa using (hFT.div_const (volume (ball (0:X d) t)).toReal).const_mul 2
    filter_upwards [hT'.eventually (Iio_mem_nhds hε)] with n hn p hp
    rw [dist_eq_norm,norm_sub_rev]
    exact (jointAvgDerivative_L1_bound (hFi n) hW.1 p ht (le_of_lt hp)).trans_lt hn
  have hval:∀p∈U,Tendsto (fun n=>unitAvg (mollification g n) p.1 p.2) atTop (𝓝 (unitAvg g p.1 p.2)):=by
    intro p hp
    have hp':0<p.2:=ht.trans hp
    simp_rw [unitAvg_eq_ballAvg _ _ hp']
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hT':Tendsto (fun n=>(∫x,|mollification g n x-g x| ∂volume)/(volume (ball (0:X d) t)).toReal)
        atTop (𝓝 0):=by simpa using hT.div_const (volume (ball (0:X d) t)).toReal
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hT'
    · exact fun _=>norm_nonneg _
    · intro n
      have H:=actual_bandValue_L1_bound (hi n) hg ht (J:=Set.Ici t) (fun r hr=>hr) 0 p.1
        (z:=(p.2,0)) ⟨(show t≤p.2 from (show t<p.2 from hp).le),by simp⟩
      simp only [bandValue,smul_zero,sub_zero,unitAvg_eq_ballAvg _ _ hp'] at H
      simpa only [Real.norm_eq_abs] using H
  have hd:=hasFDerivAt_of_tendstoUniformlyOn hU hder (fun n p _=>smooth_joint_unitAvg_hasFDerivAt (hs n) p) hval hz
  apply hd.congr_of_eventuallyEq
  filter_upwards [(hU.mem_nhds hz)] with p hp
  exact (unitAvg_eq_ballAvg g p.1 (ht.trans hp)).symm

end
end R17
