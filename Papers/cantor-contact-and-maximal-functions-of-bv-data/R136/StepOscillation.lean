import R136.StepSubball
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2400000

lemma oscillation_tail_bound {d:ℕ} {u:BVSpace d→ℝ} (hm:Measurable u) (hu:LocallyIntegrable u volume)
    (x:BVSpace d) {r δ:ℝ} (hr:0<r) (hδ:0<δ):
    volume {y:BVSpace d|y∈ball x r ∧ δ≤|u y-realBallMean u x r|}/volume (ball x r)≤
      ENNReal.ofReal (ballMeanOscillation u x r)/ENNReal.ofReal δ:=by
  let E:=fun y=>ENNReal.ofReal |u y-realBallMean u x r|
  let a:=ENNReal.ofReal δ
  let B:=ball x r
  have hE:Measurable E:=(hm.sub measurable_const).abs.ennreal_ofReal
  have ha:0<a:=ENNReal.ofReal_pos.mpr hδ
  have hat:a≠⊤:=ENNReal.ofReal_ne_top
  have hV:volume B≠0:=(measure_ball_pos volume _ hr).ne'
  have hVt:volume B≠⊤:=measure_ball_lt_top.ne
  have hTail:=mul_meas_ge_le_lintegral (μ:=volume.restrict B) hE a
  rw [Measure.restrict_apply (measurableSet_le measurable_const hE),inter_comm] at hTail
  have hEq:{y:BVSpace d|a≤E y}={y|δ≤|u y-realBallMean u x r|}:=by
    ext y
    exact ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)
  rw [hEq] at hTail
  have hT:volume {y:BVSpace d|y∈B ∧ δ≤|u y-realBallMean u x r|}≤
      (∫⁻ y in B,E y)/a:=
    (ENNReal.le_div_iff_mul_le (Or.inl ha.ne') (Or.inl hat)).mpr (by simpa [mul_comm] using hTail)
  have hO:posBallAvg E x r=ENNReal.ofReal (ballMeanOscillation u x r):=
    posBallAvg_real_local (local_abs_sub_integrable hu _) (fun _=>abs_nonneg _) x hr
  change volume {y:BVSpace d|y∈B ∧ δ≤|u y-realBallMean u x r|}/volume B≤_
  calc
    _≤((∫⁻ y in B,E y)/a)/volume B:=ENNReal.div_le_div_right hT _
    _=posBallAvg E x r/a:=by unfold posBallAvg B; simp only [div_eq_mul_inv];ac_rfl
    _=_:=by rw [hO]

/-- A genuine nonzero jump of the output traces at an actual step point
forces nonvanishing L¹ mean oscillation, via two subballs of relative
radius 1/4, actual weak tail estimates, and the exact trace-density result. -/
theorem actual_step_output_oscillation_not_zero {d:ℕ} [Nonempty (Fin d)] {α a b:ℝ}
    (hα:0<α) (ha:0≤a) (hab:a≤b) {g:BVSpace d→ℝ} (hm:Measurable g)
    (hg:Integrable g volume) (hn:∀y,0≤g y)
    (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (x e:BVSpace d) (he:‖e‖=1)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError g a b x e) x r) (𝓝[>] 0) (𝓝 0))
    (hJump:actualMaxReal α g x<b):
    ¬Tendsto (ballMeanOscillation (actualMaxReal α g) x) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  intro hOsc
  let M:=posMax α (fun y=>ENNReal.ofReal (g y))
  let U:=actualMaxReal α g
  let p:=U x
  have hFin:M x≠⊤:=step_model_finite_value hα.le ha hab hm hg hn x e hE
  have hP:0≤p:=ENNReal.toReal_nonneg
  have hb:0<b:=hP.trans_lt hJump
  have hMx:M x=ENNReal.ofReal p:=(ENNReal.ofReal_toReal hFin).symm
  have hPb:M x<ENNReal.ofReal b:=by rw [hMx];exact (ENNReal.ofReal_lt_ofReal_iff hb).mpr hJump
  let δ:ℝ:=(b-p)/8
  have hδ:0<δ:=by unfold δ;linarith only [hJump]
  let η:=ENNReal.ofReal δ
  have hη:0<η:=ENNReal.ofReal_pos.mpr hδ
  let c:ℝ≥0∞:=ENNReal.ofReal ((1/4:ℝ)^d)
  have hc:0<c:=ENNReal.ofReal_pos.mpr (by positivity)
  have hct:c≠⊤:=ENNReal.ofReal_ne_top
  have hc3:0<c/3:=ENNReal.div_pos hc.ne' (by norm_num)
  have hd:0<d:=by simpa only [Fintype.card_fin] using (Fintype.card_pos (α:=Fin d))
  let BadHi(r:ℝ):Set (BVSpace d):={y|y∈ball x r ∧ M y+η<upperTraceBound (M x) (ENNReal.ofReal b) x e y}
  let BadLo(r:ℝ):Set (BVSpace d):={y|y∈ball x r ∧ upperTraceBound (M x) (ENNReal.ofReal b) x e y+η<M y}
  have hHi:Tendsto (fun r=>volume (BadHi r)/volume (ball x r)) (𝓝[>] (0:ℝ)) (𝓝 0):=
    step_lower_trace_density hα.le ha hab hm hg hn x e hE hη ENNReal.ofReal_ne_top
  have hLo:Tendsto (fun r=>volume (BadLo r)/volume (ball x r)) (𝓝[>] (0:ℝ)) (𝓝 0):=
    step_upper_trace_density hd hα ha hab hm hg hn x e he hE hη ENNReal.ofReal_ne_top
  have hOsc':Tendsto (fun r=>ENNReal.ofReal (ballMeanOscillation U x r)/η) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa only [div_eq_mul_inv,zero_mul,Function.comp_apply,ENNReal.ofReal_zero] using ((ENNReal.continuous_mul_const (a:=η⁻¹) (ENNReal.inv_ne_top.mpr hη.ne')).continuousAt.tendsto.comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hOsc))
  have HR:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0<r ∧
      volume (BadHi r)/volume (ball x r)<c/3 ∧ volume (BadLo r)/volume (ball x r)<c/3 ∧
      ENNReal.ofReal (ballMeanOscillation U x r)/η<c/3:=by
    filter_upwards [self_mem_nhdsWithin,hHi.eventually (Iio_mem_nhds hc3),hLo.eventually (Iio_mem_nhds hc3),
      hOsc'.eventually (Iio_mem_nhds hc3)] with r h1 h2 h3 h4
    exact ⟨h1,h2,h3,h4⟩
  obtain ⟨r,hr,hHiR,hLoR,hOscR⟩:=HR.exists
  let m:=realBallMean U x r
  let O:Set (BVSpace d):={y|y∈ball x r ∧ δ≤|U y-m|}
  have hOb:volume O/volume (ball x r)<c/3:=
    (oscillation_tail_bound (actualMaxReal_measurable hα.le g) hUloc x hr hδ).trans_lt hOscR
  have hFinite:=posMax_nonnegative_ae_finite hα.le hg hn
  have hSmallRatio(Q A:Set (BVSpace d)) (hQ:volume Q/volume (ball x r)=c)
      (hA:volume A/volume (ball x r)<c/3) (hsub:Q ≤ᵐ[(volume:Measure (BVSpace d))] (A∪O : Set (BVSpace d))):False:=by
    have H:volume Q/volume (ball x r)≤volume A/volume (ball x r)+volume O/volume (ball x r):=by
      rw [←ENNReal.add_div]
      exact ENNReal.div_le_div_right ((measure_mono_ae hsub).trans (measure_union_le _ _)) _
    have hAdd:volume A/volume (ball x r)+volume O/volume (ball x r)<c/3+c/3:=
      ENNReal.add_lt_add hA hOb
    rw [hQ] at H
    have hcFin:c/3+c/3≠⊤:=ENNReal.add_ne_top.mpr ⟨ENNReal.div_ne_top hct (by norm_num),ENNReal.div_ne_top hct (by norm_num)⟩
    have Hreal:=ENNReal.toReal_mono hcFin (H.trans hAdd.le)
    rw [ENNReal.toReal_add (ENNReal.div_ne_top hct (by norm_num)) (ENNReal.div_ne_top hct (by norm_num)),ENNReal.toReal_div] at Hreal
    norm_num at Hreal
    have hcR:0<c.toReal:=ENNReal.toReal_pos hc.ne' hct
    linarith
  by_cases hmid:m≤(p+b)/2
  · let Q:=ball (x+(r/2)•e) (r/4)
    apply hSmallRatio Q (BadHi r) (subball_volume_ratio x (x+(r/2)•e) hr) hHiR
    filter_upwards [hFinite] with y hyfin hyQ
    have hy:=high_subball x e he hr hyQ
    by_cases hBad:y∈BadHi r
    · exact Or.inl hBad
    · right
      refine ⟨hy.1,?_⟩
      have hB:ENNReal.ofReal b≤M y+η:=by
        by_contra! H
        apply hBad
        refine ⟨hy.1,?_⟩
        unfold upperTraceBound
        rw [if_pos hy.2,max_eq_right hPb.le]
        exact H
      have hreal:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hyfin,ENNReal.ofReal_ne_top⟩) hB
      rw [ENNReal.toReal_add hyfin ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hb.le,ENNReal.toReal_ofReal hδ.le] at hreal
      change b≤U y+δ at hreal
      exact (show δ≤U y-m by unfold δ at *;linarith).trans (le_abs_self _)
  · let Q:=ball (x-(r/2)•e) (r/4)
    apply hSmallRatio Q (BadLo r) (subball_volume_ratio x (x-(r/2)•e) hr) hLoR
    filter_upwards [hFinite] with y hyfin hyQ
    have hy:=low_subball x e he hr hyQ
    by_cases hBad:y∈BadLo r
    · exact Or.inl hBad
    · right
      refine ⟨hy.1,?_⟩
      have hB:M y≤M x+η:=by
        by_contra! H
        apply hBad
        refine ⟨hy.1,?_⟩
        unfold upperTraceBound
        rw [if_neg hy.2]
        exact H
      have hreal:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hFin,ENNReal.ofReal_ne_top⟩) hB
      rw [ENNReal.toReal_add hFin ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hδ.le] at hreal
      change U y≤p+δ at hreal
      exact (show δ ≤ m-U y by unfold δ at *;linarith).trans (by rw [abs_sub_comm];exact le_abs_self _)

end
end R136
