import R136.StepTraceUpper
import R136.ActualDifferentiation
namespace R136
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

theorem step_upper_trace_density {d:ℕ} (hd:0<d) {α a b:ℝ} (hα:0<α) (ha:0≤a) (hab:a≤b)
    {g:X d→ℝ} (hg:Measurable g) (hi:Integrable g volume) (hn:∀ y,0≤g y)
    (x e:X d) (he:‖e‖=1)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError g a b x e) x r) (𝓝[>] 0) (𝓝 0))
    {η:ℝ≥0∞} (hη:0<η) (hηt:η≠⊤):
    Tendsto (fun r:ℝ=>volume {y:X d|y∈ball x r ∧
        upperTraceBound (posMax α (fun z=>ENNReal.ofReal (g z)) x) (ENNReal.ofReal b) x e y+η
        <posMax α (fun z=>ENNReal.ofReal (g z)) y}/volume (ball x r)) (𝓝[>] 0) (𝓝 0) := by
  letI:Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  let G:=fun z:X d=>ENNReal.ofReal (g z)
  let U:=posMax α G x
  let E:=stepError g a b x e
  let B:=fun y:X d=>upperTraceBound U (ENNReal.ofReal b) x e y
  let K:=ENNReal.ofReal ((1+α)^d)
  let K':=ENNReal.ofReal ((2+α)^d)
  let C:ℝ≥0∞:=(3:ℝ≥0∞)^d*K*K'/η
  have hK:0<K:=ENNReal.ofReal_pos.mpr (by positivity)
  have hKt:K≠⊤:=ENNReal.ofReal_ne_top
  have hK't:K'≠⊤:=ENNReal.ofReal_ne_top
  have hC:C≠⊤:=ENNReal.div_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hKt) hK't) hη.ne'
  have hT:Tendsto (fun r:ℝ=>C*posBallAvg E x ((2+α)*r)) (𝓝[>] 0) (𝓝 0):=by
    have H:=(ENNReal.continuous_const_mul hC).continuousAt.tendsto.comp (stepError_scaling_tends hE (by positivity:0<2+α))
    simpa using H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT (Eventually.of_forall fun _=>zero_le _)
  have he':∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0<r:=self_mem_nhdsWithin
  filter_upwards [step_upper_bad_subset hα ha hab hg hi hn x e he hE hη,he'] with r hsub hr
  let bad:Set (X d):={y:X d|y∈ball x r ∧ B y+η<posMax α G y}
  have hs:0<(2+α)*r:=by positivity
  have hV:volume (ball x ((2+α)*r))=K'*volume (ball x r):=by
    rw [volume_ball_scale x hs,volume_ball_scale x hr,mul_pow,ENNReal.ofReal_mul (by positivity:0≤(2+α)^d),mul_assoc]
  have hV0:volume (ball x r)≠0:=(measure_ball_pos volume x hr).ne'
  have hVt:volume (ball x r)≠⊤:=measure_ball_lt_top.ne
  have hloc: (∫⁻ y,localError E x α r y) = posBallAvg E x ((2+α)*r)*volume (ball x ((2+α)*r)):=by
    unfold localError
    rw [lintegral_indicator measurableSet_ball,posAvg_mul_vol E x hs]
  have hsub':bad⊆ {y:X d|η/K<posMax 0 (localError E x α r) y}:=by
    intro y hy
    have H:=hsub hy
    change η<K*posMax 0 (localError E x α r) y at H
    exact (ENNReal.div_lt_iff (Or.inl hK.ne') (Or.inl hKt)).mpr (by simpa [mul_comm] using H)
  have hWeak:=centered_weak_11 hd (localError E x α r)
    (stepError_lintegral_local_finite hi hn ha hab x e α r)
    (ENNReal.div_pos hη.ne' hKt) (ENNReal.div_ne_top hηt hK.ne')
  have hInv:(η/K)⁻¹=η⁻¹*K:=by rw [div_eq_mul_inv,ENNReal.mul_inv (Or.inl hη.ne') (Or.inl hηt),inv_inv]
  change volume bad/volume (ball x r)≤C*posBallAvg E x ((2+α)*r)
  calc
    _≤((3:ℝ≥0∞)^d*(∫⁻ y,localError E x α r y)/(η/K))/volume (ball x r):=
      ENNReal.div_le_div_right ((measure_mono hsub').trans hWeak) _
    _=((3:ℝ≥0∞)^d*(posBallAvg E x ((2+α)*r)*(K'*volume (ball x r)))/(η/K))/volume (ball x r):=by rw [hloc,hV]
    _ = _ := by
      unfold C
      simp only [div_eq_mul_inv] at hInv ⊢
      rw [hInv]
      calc
        _ = ((3:ℝ≥0∞)^d*K*K'*η⁻¹*posBallAvg E x ((2+α)*r))*
            (volume (ball x r)*(volume (ball x r))⁻¹) := by ac_rfl
        _ = _ := by rw [ENNReal.mul_inv_cancel hV0 hVt,mul_one]

/-- The actual lower level of the maximal function is uniformly close to its
pointwise value on a neighborhood (the pointwise value is finite). -/
lemma lower_level_near {d:ℕ} [Nonempty (Fin d)] {α:ℝ} (hα:0≤α)
    (G:X d→ℝ≥0∞) (x:X d) (hU:posMax α G x≠⊤) {η:ℝ≥0∞} (hη:0<η):
    ∀ᶠ y in 𝓝 x,posMax α G x≤posMax α G y+η := by
  by_cases hu:posMax α G x=0
  · exact Eventually.of_forall fun y=>by rw [hu];exact zero_le _
  have hL:posMax α G x-η<posMax α G x:=ENNReal.sub_lt_self hU hu hη.ne'
  have hE:=posMax_lowerSemicontinuous hα G x (posMax α G x-η) hL
  exact hE.mono fun y hy=>tsub_le_iff_right.mp hy.le

theorem step_lower_trace_density {d:ℕ} [Nonempty (Fin d)] {α a b:ℝ} (hα:0≤α) (ha:0≤a) (hab:a≤b)
    {g:X d→ℝ} (hg:Measurable g) (hi:Integrable g volume) (hn:∀ y,0≤g y)
    (x e:X d)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError g a b x e) x r) (𝓝[>] 0) (𝓝 0))
    {η:ℝ≥0∞} (hη:0<η) (hηt:η≠⊤):
    Tendsto (fun r:ℝ=>volume {y:X d|y∈ball x r ∧
      posMax α (fun z=>ENNReal.ofReal (g z)) y+η<
        upperTraceBound (posMax α (fun z=>ENNReal.ofReal (g z)) x) (ENNReal.ofReal b) x e y}/volume (ball x r)) (𝓝[>] 0) (𝓝 0) := by
  let G:=fun z:X d=>ENNReal.ofReal (g z)
  let U:=posMax α G x
  let E:=stepError g a b x e
  let B:=fun y:X d=>upperTraceBound U (ENNReal.ofReal b) x e y
  have hUt:U≠⊤:=step_model_finite_value hα ha hab hg hi hn x e hE
  obtain ⟨δ,hδ,hLo⟩:=Metric.mem_nhds_iff.mp (lower_level_near hα G x hUt hη)
  have hR:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0<r ∧ r<δ:=Ioo_mem_nhdsGT hδ
  have hGae:∀ᵐ y ∂volume,G y≤posMax α G y:=posMax_ge_input_ae hi hn hα
  have hT:Tendsto (fun r:ℝ=>η⁻¹*posBallAvg E x r) (𝓝[>] 0) (𝓝 0) :=by
    have H:=(ENNReal.continuous_const_mul (ENNReal.inv_ne_top.mpr hη.ne')).continuousAt.tendsto.comp hE
    simpa using H
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hT (Eventually.of_forall fun _=>zero_le _)
  filter_upwards [hR] with r hr
  let bad:Set (X d):={y:X d|y∈ball x r ∧ posMax α G y+η<B y}
  let S:Set (X d):={y:X d|η≤E y}
  have hsub:bad ≤ᵐ[volume] (ball x r ∩ S : Set (X d)):=by
    filter_upwards [hGae] with y hGy
    intro hy
    change y∈ball x r ∧ posMax α G y+η<B y at hy
    have hyδ:y∈ball x δ:=ball_subset_ball hr.2.le hy.1
    have hUlo:U≤posMax α G y+η:=hLo hyδ
    refine ⟨hy.1,?_⟩
    change η≤E y
    unfold B upperTraceBound at hy
    split_ifs at hy with hhigh
    · have hb:posMax α G y+η<ENNReal.ofReal b:=
        (lt_max_iff.mp hy.2).resolve_left (not_lt_of_ge hUlo)
      by_contra! h
      have hP:=step_le_data_add_error hn ha hab x e y
      rw [stepData_eq_ofReal ha hab,if_pos hhigh] at hP
      exact (not_lt_of_ge ((hP.trans (add_le_add hGy h.le))) ) hb
    · exact (not_lt_of_ge hUlo hy.2).elim
  have hM:=mul_meas_ge_le_lintegral (μ:=volume.restrict (ball x r))
    (stepError_measurable hg a b x e) η
  rw [Measure.restrict_apply (measurableSet_le measurable_const (stepError_measurable hg a b x e)),inter_comm] at hM
  have hV0:volume (ball x r)≠0:=(measure_ball_pos volume x hr.1).ne'
  have hVt:volume (ball x r)≠⊤:=measure_ball_lt_top.ne
  have hM':volume (ball x r∩S)≤(∫⁻ y in ball x r,E y)/η:=
    (ENNReal.le_div_iff_mul_le (Or.inl hη.ne') (Or.inl hηt)).mpr (by simpa [S,E,mul_comm] using hM)
  change volume bad/volume (ball x r)≤η⁻¹*posBallAvg E x r
  calc
    _≤((∫⁻ y in ball x r,E y)/η)/volume (ball x r):=
      ENNReal.div_le_div_right ((measure_mono_ae hsub).trans hM') _
    _=_:=by unfold posBallAvg;simp only [div_eq_mul_inv];ac_rfl

end
end R136
