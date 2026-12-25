import R136.BVJumpExactMeasure
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

/-- Genuine maximal trace at arbitrary aperture in density: low trace
is the actual maximal value, high trace is its maximum with the input
upper trace. -/
theorem actualMax_step_trace_density {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0<α)
    {g:BVSpace d→ℝ} (hm:Measurable g) (hg:Integrable g volume) (hn:∀y,0≤g y)
    (x e:BVSpace d) (he:‖e‖=1) {a b:ℝ} (hab:a≤b)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError g a b x e) x r) (𝓝[>] 0) (𝓝 0))
    {δ:ℝ} (hδ:0<δ):
    Tendsto (fun r:ℝ=>volume (stepTail (actualMaxReal α g) x e
        (actualMaxReal α g x) (max (actualMaxReal α g x) b) δ r)/volume (ball x r)) (𝓝[>] 0) (𝓝 0):=by
  let M:=posMax α (fun y=>ENNReal.ofReal (g y))
  let U:=actualMaxReal α g
  let p:=U x
  let P:=fun y=>if y∈highHalf x e then max p b else p
  have ha:=step_trace_nonneg hm hn x e he hab hE
  have hb:0≤b:=ha.trans hab
  have hp:0≤p:=ENNReal.toReal_nonneg
  have hFin:M x≠⊤:=step_model_finite_value hα.le ha hab hm hg hn x e hE
  have hMx:M x=ENNReal.ofReal p:=(ENNReal.ofReal_toReal hFin).symm
  have hPN(y:BVSpace d):0≤P y:=by unfold P;split_ifs;exact hp.trans (le_max_left _ _);exact hp
  have hTrace(y:BVSpace d):upperTraceBound (M x) (ENNReal.ofReal b) x e y=ENNReal.ofReal (P y):=by
    unfold upperTraceBound P
    rw [hMx]
    by_cases hy:y∈highHalf x e
    · rw [if_pos hy,if_pos hy]
      by_cases hp':p≤b
      · rw [max_eq_right hp',max_eq_right (ENNReal.ofReal_le_ofReal hp')]
      · rw [max_eq_left (le_of_not_ge hp'),max_eq_left (ENNReal.ofReal_le_ofReal (le_of_not_ge hp'))]
    · rw [if_neg hy,if_neg hy]
  let η:=ENNReal.ofReal (δ/2)
  have hη:0<η:=ENNReal.ofReal_pos.mpr (by positivity)
  let BadHi(r:ℝ):Set (BVSpace d):={y|y∈ball x r ∧ M y+η<ENNReal.ofReal (P y)}
  let BadLo(r:ℝ):Set (BVSpace d):={y|y∈ball x r ∧ ENNReal.ofReal (P y)+η<M y}
  dsimp [M] at hTrace
  have hHi:Tendsto (fun r=>volume (BadHi r)/volume (ball x r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa only [BadHi,M,hTrace] using step_lower_trace_density hα.le ha hab hm hg hn x e hE hη ENNReal.ofReal_ne_top
  have hd:0<d:=by simpa only [Fintype.card_fin] using (Fintype.card_pos (α:=Fin d))
  have hLo:Tendsto (fun r=>volume (BadLo r)/volume (ball x r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa only [BadLo,M,hTrace] using step_upper_trace_density hd hα ha hab hm hg hn x e he hE hη ENNReal.ofReal_ne_top
  have HT:Tendsto (fun r=>volume (BadHi r)/volume (ball x r)+volume (BadLo r)/volume (ball x r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by simpa using hHi.add hLo
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds HT (Eventually.of_forall fun _=>zero_le _)
  apply Eventually.of_forall
  intro r
  rw [←ENNReal.add_div]
  apply ENNReal.div_le_div_right
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [posMax_nonnegative_ae_finite hα.le hg hn] with y hyfin hy
  change y∈ball x r ∧ δ≤|U y-P y| at hy
  by_cases hB:M y+η<ENNReal.ofReal (P y)
  · exact Or.inl ⟨hy.1,hB⟩
  by_cases hB':ENNReal.ofReal (P y)+η<M y
  · exact Or.inr ⟨hy.1,hB'⟩
  have H:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hyfin,ENNReal.ofReal_ne_top⟩) (le_of_not_gt hB)
  have HH:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) (le_of_not_gt hB')
  rw [ENNReal.toReal_add hyfin ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (hPN y),ENNReal.toReal_ofReal (by positivity)] at H
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal (hPN y),ENNReal.toReal_ofReal (by positivity)] at HH
  change P y≤U y+δ/2 at H
  change U y≤P y+δ/2 at HH
  have hAbs:|U y-P y|≤δ/2:=abs_le.mpr ⟨by linarith,by linarith⟩
  exact ((not_le_of_gt (show δ/2<δ by linarith)) (hy.2.trans hAbs)).elim

end
end R136
