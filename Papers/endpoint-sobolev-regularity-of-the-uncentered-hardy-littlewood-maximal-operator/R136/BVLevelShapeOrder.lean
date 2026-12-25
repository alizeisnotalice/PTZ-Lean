import R136.BVTraceSubsequence
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

lemma actual_superlevel_order_limit {d:ℕ} {v:ℕ→BVSpace d→ℝ}
    {m m':LevelShape d} {t t':ℝ} (htt:t≤t')
    (hv:∀ j,LocallyIntegrable (v j) volume)
    (hT:Tendsto (fun j=>∫ y in ball (0:BVSpace d) 1,
      ‖superlevelIndicator (v j) t y-levelShapeFun m y‖) atTop (𝓝 0))
    (hT':Tendsto (fun j=>∫ y in ball (0:BVSpace d) 1,
      ‖superlevelIndicator (v j) t' y-levelShapeFun m' y‖) atTop (𝓝 0)):
    ∀ᵐ y ∂volume.restrict (ball (0:BVSpace d) 1),levelShapeFun m' y≤levelShapeFun m y:=by
  let D:=ball (0:BVSpace d) 1
  let μ:=volume.restrict D
  let A:=fun y=>max 0 (levelShapeFun m' y-levelShapeFun m y)
  have hA0(y:BVSpace d):0≤A y:=le_max_left _ _
  have hAi:Integrable A μ:=by
    have hI:Integrable (fun y=>levelShapeFun m' y-levelShapeFun m y) μ:=
      (localIntegrable_ball (levelShapeFun_local m') 0 1).sub (localIntegrable_ball (levelShapeFun_local m) 0 1)
    simpa only [A,max_comm] using hI.pos_part
  have hPt(j:ℕ)(y:BVSpace d):A y≤‖superlevelIndicator (v j) t y-levelShapeFun m y‖+
      ‖superlevelIndicator (v j) t' y-levelShapeFun m' y‖:=by
    have H:=superlevel_mono (v j) htt y
    apply max_le (by positivity)
    simp only [Real.norm_eq_abs]
    linarith [le_abs_self (superlevelIndicator (v j) t y-levelShapeFun m y),
      neg_abs_le (superlevelIndicator (v j) t' y-levelShapeFun m' y)]
  have H(j:ℕ):(∫ y,A y ∂μ)≤(∫ y,‖superlevelIndicator (v j) t y-levelShapeFun m y‖ ∂μ)+
      (∫ y,‖superlevelIndicator (v j) t' y-levelShapeFun m' y‖ ∂μ):=by
    change _ ≤ (∫ y,‖(superlevelIndicator (v j) t-levelShapeFun m) y‖ ∂μ)+
      ∫ y,‖(superlevelIndicator (v j) t'-levelShapeFun m') y‖ ∂μ
    have hI:=((localIntegrable_ball (superlevelIndicator_locallyIntegrable (hv j) t) 0 1).sub (localIntegrable_ball (levelShapeFun_local m) 0 1)).norm
    have hI':=((localIntegrable_ball (superlevelIndicator_locallyIntegrable (hv j) t') 0 1).sub (localIntegrable_ball (levelShapeFun_local m') 0 1)).norm
    rw [←integral_add hI hI']
    exact integral_mono hAi (hI.add hI') (hPt j)
  have HT:Tendsto (fun j=>(∫ y,‖superlevelIndicator (v j) t y-levelShapeFun m y‖ ∂μ)+
      ∫ y,‖superlevelIndicator (v j) t' y-levelShapeFun m' y‖ ∂μ) atTop (𝓝 0):=by simpa using hT.add hT'
  have hZ:(∫ y,A y ∂μ)=0:=le_antisymm (ge_of_tendsto' HT H) (integral_nonneg hA0)
  have hZ':A=ᵐ[μ](fun _=>0):=(integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hA0) hAi).mp hZ
  filter_upwards [hZ'] with y hy
  exact sub_nonpos.mp ((le_max_right 0 _).trans_eq hy)

lemma halfspace_model_order_normal {d:ℕ} {e f:BVSpace d}
    (he:‖e‖=1) (hf:‖f‖=1)
    (hOrd:∀ᵐ y ∂volume.restrict (ball (0:BVSpace d) 1),
      setIndicator (highHalf 0 e) y≤setIndicator (highHalf 0 f) y):e=f:=by
  by_contra hn
  let z:BVSpace d:=(1/4:ℝ)•(e-f)
  have hN:0<‖e-f‖:=norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hI:@inner ℝ _ _ e f<1:=by
    have H:=norm_sub_sq_real e f
    rw [he,hf] at H
    nlinarith [sq_pos_of_pos hN]
  have hzB:z∈ball (0:BVSpace d) 1:=by
    rw [mem_ball,dist_zero_right]
    unfold z
    rw [norm_smul,Real.norm_of_nonneg (by norm_num:0≤(1/4:ℝ))]
    nlinarith [norm_sub_le e f]
  have hzE:0<@inner ℝ _ _ z e:=by
    unfold z
    rw [real_inner_smul_left,inner_sub_left,real_inner_self_eq_norm_sq,he,real_inner_comm e f]
    linarith
  have hzF:@inner ℝ _ _ z f<0:=by
    unfold z
    rw [real_inner_smul_left,inner_sub_left,real_inner_self_eq_norm_sq,hf]
    linarith
  let A:=ball (0:BVSpace d) 1∩({y:BVSpace d|0<@inner ℝ _ _ y e}∩{y:BVSpace d|@inner ℝ _ _ y f<0})
  have hA:IsOpen A:=isOpen_ball.inter ((isOpen_lt continuous_const (by fun_prop)).inter (isOpen_lt (by fun_prop) continuous_const))
  have hAz:z∈A:=⟨hzB,hzE,hzF⟩
  have hAv:0<volume A:=hA.measure_pos volume ⟨z,hAz⟩
  have hN0:(volume.restrict (ball (0:BVSpace d) 1)) A=0:=by
    have hN:=ae_iff.mp hOrd
    refine measure_mono_null (fun y hy=>?_ ) hN
    change ¬setIndicator (highHalf 0 e) y≤setIndicator (highHalf 0 f) y
    have hE:y∈highHalf (0:BVSpace d) e:=by simpa [highHalf] using hy.2.1
    have hF:y∉highHalf (0:BVSpace d) f:=by
      unfold highHalf
      simp only [mem_setOf_eq,_root_.sub_zero]
      exact not_lt_of_ge hy.2.2.le
    unfold setIndicator
    rw [indicator_of_mem hE,indicator_of_notMem hF]
    norm_num
  rw [Measure.restrict_apply hA.measurableSet,inter_eq_left.mpr inter_subset_left] at hN0
  exact hAv.ne' hN0

end
end R136
