import R136.ActualStrictRadius
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1700000

def actualMaxReal {d:ℕ} (α:ℝ) (g:BVSpace d→ℝ) (x:BVSpace d):ℝ:=
  (posMax α (fun y=>ENNReal.ofReal (g y)) x).toReal

lemma actualMaxReal_measurable {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α) (g:BVSpace d→ℝ):
    Measurable (actualMaxReal α g):=(posMax_measurable hα _).ennreal_toReal

/-- The true maximal function's precise value agrees with its pointwise
value at simultaneous strong continuity points of input and output.
This uses the actual density trace estimate for a constant input model. -/
theorem strong_input_output_contact_value {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0<α)
    {g:BVSpace d→ℝ} (hm:Measurable g) (hg:Integrable g volume) (hn:∀ y,0≤g y)
    (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    {x:BVSpace d} {L V:ℝ} (hL:strongApproxValue g x L)
    (hV:strongApproxValue (actualMaxReal α g) x V):V=actualMaxReal α g x:=by
  classical
  let M:=posMax α (fun y=>ENNReal.ofReal (g y))
  let U:=actualMaxReal α g
  have hFin:M x≠⊤:=(strong_input_max_finite hα.le hm hg hn hL).1
  have hML:ENNReal.ofReal L≤M x:=(strong_input_max_finite hα.le hm hg hn hL).2
  have hV0:0≤V:=strongApproxValue_nonneg hUloc (fun _=>ENNReal.toReal_nonneg) hV
  have hM0:0≤(M x).toReal:=ENNReal.toReal_nonneg
  have hUm:Measurable U:=actualMaxReal_measurable hα.le _
  have hd:0<d:=by simpa only [Fintype.card_fin] using (Fintype.card_pos (α:=Fin d))
  change V=(M x).toReal
  apply le_antisymm
  · by_contra! h
    let t:ℝ:=(V+(M x).toReal)/2
    have ht0:0<t:=by unfold t;linarith
    have htV:t<V:=by unfold t;linarith
    have hMt:(M x).toReal<t:=by unfold t;linarith
    let η:ℝ≥0∞:=ENNReal.ofReal ((t-(M x).toReal)/2)
    have hη:0<η:=ENNReal.ofReal_pos.mpr (by linarith)
    have hηt:M x+η<ENNReal.ofReal t:=by
      unfold η
      conv_lhs => arg 1; rw [←ENNReal.ofReal_toReal hFin]
      rw [←ENNReal.ofReal_add ENNReal.toReal_nonneg (by linarith)]
      exact (ENNReal.ofReal_lt_ofReal_iff ht0).mpr (by linarith)
    let e:=EuclideanSpace.single (Classical.choice (inferInstance:Nonempty (Fin d))) (1:ℝ)
    have he:‖e‖=1:=by simp [e]
    have H:=step_upper_trace_density hd hα (strongApproxValue_nonneg hg.locallyIntegrable hn hL)
      le_rfl hm hg hn x e he (strong_const_stepError hL e) hη ENNReal.ofReal_ne_top
    have hB:∀ y,upperTraceBound (M x) (ENNReal.ofReal L) x e y=M x:=by
      intro y
      unfold upperTraceBound
      split_ifs <;> simp [max_eq_left hML]
    change Tendsto (fun r:ℝ=>volume {y:BVSpace d|y∈ball x r ∧ upperTraceBound (M x) (ENNReal.ofReal L) x e y+η<M y}/volume (ball x r)) (𝓝[>] 0) (𝓝 0) at H
    simp_rw [hB] at H
    have hOne:=strong_superlevelOne_density hUm (strongApprox_superlevel_one hUloc hV htV)
    have hLe:∀ r : ℝ, volume {y:BVSpace d|y∈ball x r ∧ t<U y}/volume (ball x r)≤
      volume {y:BVSpace d|y∈ball x r ∧ M x+η<M y}/volume (ball x r):=by
      intro r
      apply ENNReal.div_le_div_right
      apply measure_mono
      intro y hy
      refine ⟨hy.1,?_⟩
      exact hηt.trans (((ENNReal.ofReal_lt_ofReal_iff (show 0<U y from ht0.trans hy.2)).mpr hy.2).trans_le ENNReal.ofReal_toReal_le)
    have HH: (1:ℝ≥0∞)≤0:=le_of_tendsto_of_tendsto hOne H (Eventually.of_forall hLe)
    norm_num at HH
  · by_contra! h
    let t:ℝ:=(V+(M x).toReal)/2
    have ht0:0<t:=by unfold t;linarith
    have hVt:V<t:=by unfold t;linarith
    have htM:t<(M x).toReal:=by unfold t;linarith
    have htM':ENNReal.ofReal t<M x:=by
      rw [←ENNReal.ofReal_toReal hFin]
      exact (ENNReal.ofReal_lt_ofReal_iff (ht0.trans htM)).mpr htM
    have hnbr:=posMax_lowerSemicontinuous hα.le (fun y=>ENNReal.ofReal (g y)) x (ENNReal.ofReal t) htM'
    obtain ⟨ε,hε,hN⟩:=Metric.mem_nhds_iff.mp hnbr
    have hZero:=strong_superlevelZero_density hUm (strongApprox_superlevel_zero hUloc hV hVt)
    have hEq:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),volume {y:BVSpace d|y∈ball x r ∧ t<U y}/volume (ball x r)=1:=by
      filter_upwards [Ioo_mem_nhdsGT hε] with r hr
      have hAe:=posMax_nonnegative_ae_finite hα.le hg hn
      have hsub:ball x r≤ᵐ[(volume:Measure (BVSpace d))] {y:BVSpace d|y∈ball x r ∧ t<U y}:=by
        filter_upwards [hAe] with y hy hyB
        refine ⟨hyB,?_⟩
        have HY:ENNReal.ofReal t<M y:=hN (ball_subset_ball hr.2.le hyB)
        have HT:(ENNReal.ofReal t).toReal<(M y).toReal:= (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hy).mpr HY
        simpa only [ENNReal.toReal_ofReal ht0.le] using HT
      have hVol:volume {y:BVSpace d|y∈ball x r ∧ t<U y}=volume (ball x r):=
        le_antisymm (measure_mono (fun _ hy=>hy.1)) (measure_mono_ae hsub)
      rw [hVol,ENNReal.div_self (measure_ball_pos volume x hr.1).ne' measure_ball_lt_top.ne]
    have HH:=tendsto_nhds_unique hZero (tendsto_const_nhds.congr' (hEq.mono fun _ h=>h.symm))
    norm_num at HH

end
end R136
