import R136.PerimeterTangentCompact
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

lemma perimeter_step_error_rescale {d:ℕ} (E:Set (BVSpace d)) (x e y:BVSpace d)
    {r:ℝ} (hr:0<r):
    stepError (setIndicator E) 0 1 x e (rescaleHomeo x r hr.ne' y)=
      ENNReal.ofReal ‖perimeterRescale E x r hr y-setIndicator (highHalf 0 e) y‖:=by
  have hH:rescaleHomeo x r hr.ne' y∈highHalf x e↔y∈highHalf (0:BVSpace d) e:=by
    unfold highHalf
    simp only [mem_setOf_eq,rescaleHomeo_apply,add_sub_cancel_left,_root_.sub_zero,real_inner_smul_left]
    exact mul_pos_iff_of_pos_left hr
  rw [stepError,perimeterRescale_apply,Real.norm_eq_abs]
  unfold setIndicator
  by_cases hy:y∈highHalf (0:BVSpace d) e
  · rw [if_pos (hH.mpr hy),indicator_of_mem hy]
  · rw [if_neg (fun h=>hy (hH.mp h)),indicator_of_notMem hy]

lemma perimeter_step_error_avg {d:ℕ} {E:Set (BVSpace d)} (hE:MeasurableSet E)
    (x e:BVSpace d) {r:ℝ} (hr:0<r):
    posBallAvg (stepError (setIndicator E) 0 1 x e) x r=
      ENNReal.ofReal (∫ y in ball (0:BVSpace d) 1,‖perimeterRescale E x r hr y-setIndicator (highHalf 0 e) y‖)/unitVolume d:=by
  have H:=affine_posBallAvg x (0:BVSpace d) hr (by norm_num:0<(1:ℝ))
    (stepError (setIndicator E) 0 1 x e)
  rw [rescaleHomeo_apply,smul_zero,add_zero,mul_one] at H
  rw [←H]
  unfold posBallAvg unitVolume
  congr 1
  simp_rw [perimeter_step_error_rescale E x e _ hr]
  symm
  exact ofReal_integral_eq_lintegral_ofReal ((localIntegrable_ball (perimeterRescale_locallyIntegrable hE x hr) 0 1).sub
    (localIntegrable_ball (setIndicator_localIntegrable (measurableSet_highHalf 0 e)) 0 1)).norm
    (Eventually.of_forall fun _=>norm_nonneg _)

/-- The actual reduced-orientation finite perimeter point has a genuine
strong L1 half-space tangent at ALL radii, not only a chosen subsequence. -/
theorem perimeter_tangent_full {d:ℕ} (hd:2≤d) {E:Set (BVSpace d)}
    (hE:MeasurableSet E) (G:PolarGradient univ (setIndicator E))
    (x e:BVSpace d) (he:‖e‖=1) {ρ:ℝ} (hρ:0<ρ)
    (hMass:∀ t : ℝ, 0<t → 0<G.mass (closedBall x t))
    (hOri:∀ t : ℝ, 0<t → t<ρ →(∫ y in closedBall x t,‖G.polar y-e‖ ∂G.mass)≤(G.mass (closedBall x t)).toReal/4)
    (hRatio:Tendsto (fun t:ℝ=>(∫⁻ y in closedBall x t,ENNReal.ofReal ‖G.polar y-e‖ ∂G.mass)/G.mass (closedBall x t)) (𝓝[>] 0) (𝓝 0)):
    Tendsto (fun r:ℝ=>posBallAvg (stepError (setIndicator E) 0 1 x e) x r) (𝓝[>] 0) (𝓝 0):=by
  let F:=fun r:ℝ=>posBallAvg (stepError (setIndicator E) 0 1 x e) x r
  by_contra H
  rw [tendsto_order] at H
  push_neg at H
  obtain ⟨ε,hε,hN⟩:=H (fun b hb=>Eventually.of_forall fun r=>hb.trans_le (zero_le _))
  have hN':∀ s:ℝ,0<s→∃r:ℝ,0<r ∧ r<s ∧ ε≤F r:=by
    intro s hs
    have hS: Ioo 0 s ∈ 𝓝[>] (0:ℝ):=inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs))
    by_contra! hn
    exact hN (Filter.mem_of_superset hS (fun r hr=>hn r hr.1 hr.2))
  choose r hPos hSmall hBad using fun j:ℕ=>hN' (min (ρ/4) (1/((j:ℝ)+1))) (lt_min (by positivity) (by positivity))
  have hR:Tendsto r atTop (𝓝 0):=squeeze_zero (fun j=>(hPos j).le)
    (fun j=>(hSmall j).le.trans (min_le_right _ _)) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨ι,hι,hC⟩:=perimeter_tangent_subsequence hd hE G x e he hρ hMass hOri hRatio r hPos
    (fun j=>by linarith [(hSmall j).trans_le (min_le_left _ _)]) hR
  have hT:Tendsto (fun j=>F (r (ι j))) atTop (𝓝 0):=by
    have H: Tendsto (fun j=>ENNReal.ofReal (∫ y in ball (0:BVSpace d) 1,
      ‖perimeterRescale E x (r (ι j)) (hPos (ι j)) y-setIndicator (highHalf 0 e) y‖)/unitVolume d) atTop (𝓝 0):=by
      have h:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp hC
      have H:=ENNReal.Tendsto.div_const h (Or.inr (unitVolume_pos d).ne')
      simpa using H
    exact H.congr fun j=>(perimeter_step_error_avg hE x e (hPos (ι j))).symm
  exact (not_le_of_gt hε) (ge_of_tendsto' hT (fun j=>hBad (ι j)))

theorem perimeter_step_ae {d:ℕ} (hd:2≤d) {E:Set (BVSpace d)}
    (hE:MeasurableSet E) (G:PolarGradient univ (setIndicator E)):
    ∀ᵐ x ∂G.mass,‖G.polar x‖=1 ∧ Tendsto (fun r:ℝ=>
      posBallAvg (stepError (setIndicator E) 0 1 x (G.polar x)) x r) (𝓝[>] 0) (𝓝 0):=by
  letI:Nonempty (Fin d):=⟨⟨0,by omega⟩⟩
  filter_upwards [polar_reduced_orientation_ae G,actual_polar_ratio_ae G] with x hx hR
  obtain ⟨he,hMass,ρ,hρ,hOri⟩:=hx
  exact ⟨he,perimeter_tangent_full hd hE G x (G.polar x) he hρ hMass hOri hR⟩

end
end R136
