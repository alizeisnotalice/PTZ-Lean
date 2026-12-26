import R157.ActualFrequencyCuts
namespace R157
open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1200000
variable {d:ℕ}

/-- Actual cut-off approximation for every finite positive exponent and
every measure absolutely continuous with respect to Lebesgue. -/
theorem weighted_trunc_tendsto (μ:Measure (X (d+1))) (hac:μ≪volume)
    {f:X (d+1)→ℂ}(hf:Measurable f){p:ℝ}(hp:0<p)
    (hL:MemLp f (ENNReal.ofReal p) μ):
    Tendsto (fun n=>eLpNorm (fun x=>f x-boundedFreqTrunc f n x) (ENNReal.ofReal p) μ) atTop (𝓝 0):=by
  let P:=ENNReal.ofReal p
  have hP0:P≠0:=(ENNReal.ofReal_pos.mpr hp).ne'
  have hPtop:P≠⊤:=ENNReal.ofReal_ne_top
  have hPr:P.toReal=p:=ENNReal.toReal_ofReal hp.le
  let F:=fun n x=>‖f x-boundedFreqTrunc f n x‖ₑ^p
  let G:=fun x=>‖f x‖ₑ^p
  have hF:∀n,Measurable (F n):=fun n=>((hf.sub (boundedFreqTrunc_measurable hf n)).eNorm).pow_const p
  have hB:∀n,F n≤ᵐ[μ] G:=by
    intro n
    filter_upwards [] with x
    by_cases hx:x∈truncAnnulus d n∩{x|‖f x‖≤(n:ℝ)+1}
    · simp [F,G,boundedFreqTrunc,Set.indicator_of_mem hx,ENNReal.zero_rpow_of_pos hp]
    · simp [F,G,boundedFreqTrunc,Set.indicator_of_notMem hx]
  have hG:∫⁻ x,G x ∂μ≠⊤:=by
    unfold G
    rw [←hPr]
    exact (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hP0 hPtop hL).ne
  have hAe:∀ᵐ x:X (d+1) ∂μ,x≠0:=by
    rw [ae_iff]
    apply hac
    simp
  have hLim:∀ᵐ x:X (d+1) ∂μ,Tendsto (fun n=>F n x) atTop (𝓝 0):=by
    filter_upwards [hAe] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [boundedFreqTrunc_eventual f hx] with n hn
    simp [F,hn,ENNReal.zero_rpow_of_pos hp]
  have hD:=tendsto_lintegral_of_dominated_convergence G hF hB hG hLim
  simp only [lintegral_zero] at hD
  have H:∀n,eLpNorm (fun x=>f x-boundedFreqTrunc f n x) P μ=(∫⁻ x,F n x ∂μ)^(1/p):=by
    intro n
    change eLpNorm (f-boundedFreqTrunc f n) P μ=_
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hP0 hPtop (hf.sub (boundedFreqTrunc_measurable hf n)).aestronglyMeasurable,hPr]
    rfl
  change Tendsto (fun n=>eLpNorm (fun x=>f x-boundedFreqTrunc f n x) P μ) atTop (𝓝 0)
  simp_rw [H]
  have hCont:Continuous (fun z:ℝ≥0∞=>z^(1/p:ℝ)):=ENNReal.continuous_rpow_const
  simpa [Function.comp_def,one_div,ENNReal.zero_rpow_of_pos (inv_pos.mpr hp)] using hCont.continuousAt.tendsto.comp hD

lemma eLpNorm_cut_loss {D:DilationData d} (T:TileData D){f:X (d+1)→ℂ}(hf:Measurable f)
    {K:Set (X (d+1))}(hK:MeasurableSet K){M p:ℝ}(hM:0≤M)(hp:0<p)
    (hB:∀x,‖f x‖≤M)(hSupp:∀x∉K,f x=0)(μ:Measure (X (d+1))):
    eLpNorm (fun x=>f x-editFrequency T f x) (ENNReal.ofReal p) μ≤
      ENNReal.ofReal M*(μ (K∩deletedFrequency T))^(1/p):=by
  let s:=K∩deletedFrequency T
  have hs:MeasurableSet s:=hK.inter (deletedFrequency_measurable T)
  have hB':∀x,‖f x-editFrequency T f x‖≤‖s.indicator (fun _=>M) x‖:=by
    intro x
    by_cases h:x∈s
    · rw [Set.indicator_of_mem h,editFrequency_zero T f h.2,sub_zero,Real.norm_of_nonneg hM]
      exact hB _
    · rw [Set.indicator_of_notMem h,norm_zero]
      by_cases hK':x∈K
      · have hNo:x∉deletedFrequency T:=fun H=>h ⟨hK',H⟩
        rw [editFrequency,Set.indicator_of_mem (show x∈(deletedFrequency T)ᶜ from hNo),sub_self,norm_zero]
      · rw [hSupp x hK',editFrequency_supported T hSupp x hK',sub_zero,norm_zero]
  have hCmp:eLpNorm (fun x=>f x-editFrequency T f x) (ENNReal.ofReal p) μ≤
      eLpNorm (s.indicator (fun _=>M)) (ENNReal.ofReal p) μ:=
    eLpNorm_mono_ae (hf.sub (editFrequency_measurable T hf)).aestronglyMeasurable (Eventually.of_forall hB')
  refine hCmp.trans_eq ?_
  rw [eLpNorm_indicator_const hs.nullMeasurableSet (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hp.le,Real.enorm_eq_ofReal hM]

/-- Uniform absolute continuity of a genuinely locally finite weighted
measure, restricted to a compact frequency support. -/
lemma weighted_compact_absolute_continuity (w:X (d+1)→ℝ≥0∞)
    {K:Set (X (d+1))}(hK:MeasurableSet K)
    (hFin:(volume.withDensity w) K≠⊤){ε:ℝ≥0∞}(hε:0<ε):
    ∃η:ℝ,0<η∧∀s: Set (X (d+1)),MeasurableSet s→s⊆K→
      volume s<ENNReal.ofReal η→(volume.withDensity w) s<ε:=by
  have hI:∫⁻ x,K.indicator w x≠⊤:=by
    rw [lintegral_indicator hK,←withDensity_apply w hK]
    exact hFin
  obtain ⟨δ,hδ,hBudget⟩:=exists_pos_setLIntegral_lt_of_measure_lt hI hε.ne'
  let η:ℝ:=min 1 (δ.toReal/2)
  by_cases hTop:δ=⊤
  · refine ⟨1,by norm_num,fun s hs hSub hM=>?_⟩
    have H:=hBudget s (by rw [hTop];exact hM.trans ENNReal.ofReal_lt_top)
    rw [withDensity_apply w hs]
    refine lt_of_le_of_lt ?_ H
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [Set.indicator_of_mem (hSub hx)]
  · have hPos:0<δ.toReal:=ENNReal.toReal_pos hδ.ne' hTop
    have hη:0<η:=lt_min (by norm_num) (by positivity)
    have hEta:ENNReal.ofReal η<δ:=by
      rw [←ENNReal.ofReal_toReal hTop]
      exact ENNReal.ofReal_lt_ofReal_iff hPos |>.2 ((min_le_right _ _).trans_lt (by linarith))
    refine ⟨η,hη,fun s hs hSub hM=>?_⟩
    have H:=hBudget s (hM.trans hEta)
    rw [withDensity_apply w hs]
    refine lt_of_le_of_lt ?_ H
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [Set.indicator_of_mem (hSub hx)]

lemma weighted_loss_tendsto {D:DilationData d} (T:ℕ→TileData D)
    (w:X (d+1)→ℝ≥0∞) {K:Set (X (d+1))}(hK:MeasurableSet K)
    (hFin:(volume.withDensity w) K≠⊤)
    (hVol:Tendsto (fun n=>volume (K∩deletedFrequency (T n))) atTop (𝓝 0)):
    Tendsto (fun n=>(volume.withDensity w) (K∩deletedFrequency (T n))) atTop (𝓝 0):=by
  apply tendsto_order.2
  constructor
  · intro ε hε
    exact False.elim (not_lt_of_ge (zero_le (a:=ε)) hε)
  · intro ε hε
    obtain ⟨η,hη,hB⟩:=weighted_compact_absolute_continuity w hK hFin hε
    filter_upwards [hVol.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hη))] with n hn
    exact hB _ (hK.inter (deletedFrequency_measurable (T n))) inter_subset_left hn

lemma weighted_edit_error_tendsto {D:DilationData d} (T:ℕ→TileData D)
    (w:X (d+1)→ℝ≥0∞) {K:Set (X (d+1))}(hK:MeasurableSet K)
    (hFin:(volume.withDensity w) K≠⊤)
    {f:X (d+1)→ℂ}(hf:Measurable f){M p:ℝ}(hM:0≤M)(hp:0<p)
    (hB:∀x,‖f x‖≤M)(hSupp:∀x∉K,f x=0)
    (hVol:Tendsto (fun n=>volume (K∩deletedFrequency (T n))) atTop (𝓝 0)):
    Tendsto (fun n=>eLpNorm (fun x=>f x-editFrequency (T n) f x)
      (ENNReal.ofReal p) (volume.withDensity w)) atTop (𝓝 0):=by
  have h:=weighted_loss_tendsto T w hK hFin hVol
  have hCont:Continuous (fun x:ℝ≥0∞=>x^(1/p:ℝ)):=ENNReal.continuous_rpow_const
  have H:=hCont.continuousAt.tendsto.comp h
  simp only [Function.comp_def,ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)] at H
  have hM0:ENNReal.ofReal M≠⊤:=ENNReal.ofReal_ne_top
  have H':Tendsto (fun n=>ENNReal.ofReal M*((volume.withDensity w) (K∩deletedFrequency (T n)))^(1/p)) atTop (𝓝 0):=by
    simpa using ENNReal.Tendsto.const_mul H (Or.inr hM0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H'
    (fun _=>zero_le) (fun n=>eLpNorm_cut_loss (T n) hf hK hM hp hB hSupp _)


end
end R157
