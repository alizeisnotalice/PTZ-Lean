import R136.BVTraceClassification
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

lemma stepDatum_rescale {d:ℕ} (u:BVSpace d→ℝ) (x e y:BVSpace d)
    (a b:ℝ) {r:ℝ} (hr:0<r):
    stepError u a b x e (rescaleHomeo x r hr.ne' y)=
      ENNReal.ofReal ‖u (rescaleHomeo x r hr.ne' y)-(if y∈highHalf 0 e then b else a)‖:=by
  have hH:rescaleHomeo x r hr.ne' y∈highHalf x e↔y∈highHalf (0:BVSpace d) e:=by
    unfold highHalf
    simp only [mem_setOf_eq,rescaleHomeo_apply,add_sub_cancel_left,_root_.sub_zero,real_inner_smul_left]
    exact mul_pos_iff_of_pos_left hr
  rw [stepError,Real.norm_eq_abs]
  by_cases hy:y∈highHalf (0:BVSpace d) e <;> simp [hy,hH]

lemma stepDatum_avg_rescale {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (x e:BVSpace d) (a b:ℝ) {r:ℝ} (hr:0<r):
    posBallAvg (stepError u a b x e) x r=
      ENNReal.ofReal (∫ y in ball (0:BVSpace d) 1,‖u (rescaleHomeo x r hr.ne' y)-(if y∈highHalf 0 e then b else a)‖)/unitVolume d:=by
  have H:=affine_posBallAvg x (0:BVSpace d) hr (by norm_num:0<(1:ℝ)) (stepError u a b x e)
  rw [rescaleHomeo_apply,smul_zero,add_zero,mul_one] at H
  rw [←H]
  unfold posBallAvg unitVolume
  congr 1
  simp_rw [stepDatum_rescale u x e _ a b hr]
  have hI:IntegrableOn (fun y:BVSpace d=>if y∈highHalf 0 e then b else a) (ball 0 1) volume:=by
    let μ:=volume.restrict (ball (0:BVSpace d) 1)
    letI:IsFiniteMeasure μ:=⟨by unfold μ;rw [Measure.restrict_apply_univ];exact measure_ball_lt_top⟩
    refine (integrable_const (|a|+|b|)).mono'
      ((measurable_const.ite (measurableSet_highHalf 0 e) measurable_const).aestronglyMeasurable) ?_
    apply Eventually.of_forall
    intro y
    change ‖(if y∈highHalf (0:BVSpace d) e then b else a)‖≤|a|+|b|
    by_cases hy:y∈highHalf (0:BVSpace d) e <;> simp [hy,Real.norm_eq_abs,abs_nonneg]
  symm
  exact ofReal_integral_eq_lintegral_ofReal ((localIntegrable_ball (affine_localIntegrable hu x hr) 0 1).sub hI).norm
    (Eventually.of_forall fun _=>norm_nonneg _)

theorem actualBV_subsequence_compatible {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (hn:∀ y,0≤u y) (G:PolarGradient univ u)
    (x:BVSpace (n+1)) {C ρ:ℝ} (hC:0<C) (hρ:0<ρ)
    (hUpper:∀ R:ℝ,0 < R → R < ρ → G.mass (ball x R)≤ENNReal.ofReal C*(ENNReal.ofReal R)^n)
    {ι:Type*} [Countable ι] (t:ι→ℝ) (m:ι→LevelShape (n+1))
    (hShape:∀ i,Tendsto (levelShapeError (superlevelIndicator u (t i)) x (m i)) (𝓝[>] 0) (𝓝 0))
    (i0:ι) (h0:m i0≠.one)
    (r:ℕ→ℝ) (hr:∀ j,0<r j) (hrt:Tendsto r atTop (𝓝 0)):
    ∃ w:BVSpace (n+1)→ℝ,∃ τ:ℕ→ℕ,StrictMono τ ∧ CompatibleLevels t m w ∧
      IntegrableOn w (ball 0 1) volume ∧
      Tendsto (fun j=>∫ y in ball (0:BVSpace (n+1)) 1,
        ‖u (rescaleHomeo x (r (τ j)) (hr (τ j)).ne' y)-w y‖) atTop (𝓝 0):=by
  obtain ⟨w,τ,hτ,hw,hConv⟩:=actualBV_trace_compact_subsequence hu hn G x hC hρ hUpper (t i0) (m i0) h0
    (hShape i0) r hr hrt
  let V:=fun j y=>u (rescaleHomeo x (r (τ j)) (hr (τ j)).ne' y)
  have hVL(j:ℕ):LocallyIntegrable (V j) volume:=affine_localIntegrable hu x (hr (τ j))
  refine ⟨w,τ,hτ,?_,hw,hConv⟩
  unfold CompatibleLevels
  apply ae_all_iff.mpr
  intro i
  have hL:=levelShapeError_rescale_seq (superlevelIndicator_locallyIntegrable hu (t i)) x (m i) (hShape i)
    (r∘τ) (fun j=>hr (τ j)) (hrt.comp hτ.tendsto_atTop) (by norm_num:0<(1:ℝ))
  exact level_limit_compatibility measure_ball_lt_top hw (fun j=>localIntegrable_ball (hVL j) 0 1)
    (localIntegrable_ball (levelShapeFun_local (m i)) 0 1) (levelShapeFun_values (m i)) hConv (t i) hL
    (fun j=>localIntegrable_ball (superlevelIndicator_locallyIntegrable (hVL j) (t i)) 0 1)

/-- Every true compatible step limit is the unique full-radii tangent,
because any contrary radius sequence has another compatible L1 limit. -/
theorem actualBV_compatible_full_step {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (hn:∀ y,0≤u y) (G:PolarGradient univ u)
    (x:BVSpace (n+1)) {C ρ:ℝ} (hC:0<C) (hρ:0<ρ)
    (hUpper:∀ R:ℝ,0 < R → R < ρ → G.mass (ball x R)≤ENNReal.ofReal C*(ENNReal.ofReal R)^n)
    {ι:Type*} [Countable ι] (t:ι→ℝ) (m:ι→LevelShape (n+1))
    (hDense:∀ a b:ℝ,a<b→∃ i:ι,a<t i ∧ t i<b)
    (hShape:∀ i,Tendsto (levelShapeError (superlevelIndicator u (t i)) x (m i)) (𝓝[>] 0) (𝓝 0))
    (i0:ι) (h0:m i0≠.one) {a b:ℝ} (e:BVSpace (n+1))
    (hStep:CompatibleLevels t m (fun y=>if y∈highHalf 0 e then b else a)):
    Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x e) x r) (𝓝[>] 0) (𝓝 0):=by
  let F:=fun r:ℝ=>posBallAvg (stepError u a b x e) x r
  by_contra H
  rw [tendsto_order] at H
  push_neg at H
  obtain ⟨ε,hε,hN⟩:=H (fun b hb=>Eventually.of_forall fun r=>hb.trans_le (zero_le _))
  have hN':∀ s:ℝ,0<s→∃r:ℝ,0<r ∧ r<s ∧ ε≤F r:=by
    intro s hs
    have hS:Ioo 0 s∈𝓝[>] (0:ℝ):=inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs))
    by_contra! hn'
    exact hN (Filter.mem_of_superset hS fun r hr=>hn' r hr.1 hr.2)
  choose r hPos hSmall hBad using fun j:ℕ=>hN' (1/((j:ℝ)+1)) (by positivity)
  have hR:Tendsto r atTop (𝓝 0):=squeeze_zero (fun j=>(hPos j).le)
    (fun j=>(hSmall j).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨w,τ,hτ,hw,hWI,hC⟩:=actualBV_subsequence_compatible hu hn G x hC hρ hUpper t m hShape i0 h0 r hPos hR
  have hEq:=compatible_levels_unique hDense hw hStep
  have hConv:Tendsto (fun j=>∫ y in ball (0:BVSpace (n+1)) 1,
      ‖u (rescaleHomeo x (r (τ j)) (hPos (τ j)).ne' y)-(if y∈highHalf 0 e then b else a)‖) atTop (𝓝 0):=by
    apply hC.congr
    intro j;apply integral_congr_ae
    filter_upwards [hEq] with y hy;rw [hy]
  have hT:Tendsto (fun j=>F (r (τ j))) atTop (𝓝 0):=by
    have H:Tendsto (fun j=>ENNReal.ofReal (∫ y in ball (0:BVSpace (n+1)) 1,
      ‖u (rescaleHomeo x (r (τ j)) (hPos (τ j)).ne' y)-(if y∈highHalf 0 e then b else a)‖)/unitVolume (n+1)) atTop (𝓝 0):=by
      have h:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp hConv
      simpa using ENNReal.Tendsto.div_const h (Or.inr (unitVolume_pos (n+1)).ne')
    exact H.congr fun j=>(stepDatum_avg_rescale hu x e a b (hPos (τ j))).symm
  exact (not_le_of_gt hε) (ge_of_tendsto' hT (fun j=>hBad (τ j)))

end
end R136
