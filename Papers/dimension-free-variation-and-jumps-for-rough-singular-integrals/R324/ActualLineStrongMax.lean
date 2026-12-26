import R324.ActualRealCenteredStrong
namespace R324
open MeasureTheory Set Filter Real Finset Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1200000

lemma realCenteredAvg_compare {h:ℝ→ℝ}(hm:Measurable h)(u:ℝ){r:ℝ}(hr:0<r):
    (∫⁻y in Ioo (u-r) (u+r),ENNReal.ofReal (h y))/ENNReal.ofReal (2*r)≤realCenteredMax h u:=by
  let g:EuclideanSpace ℝ (Fin 1)→ℝ≥0∞:=fun z=>ENNReal.ofReal (h (realLineIso.symm z))
  have hI:∫⁻y in Ioo (u-r) (u+r),ENNReal.ofReal (h y) =
      ∫⁻z in Metric.ball (realLineIso u) r,g z:=by
    have h:=realLineIso_measurePreserving.restrict_preimage_emb realLineIso.toMeasurableEquiv.measurableEmbedding
      (Metric.ball (realLineIso u) r)
    rw [realLineIso_ball u hr] at h
    simpa [g] using (h.lintegral_comp (hm.comp realLineIso.symm.continuous.measurable).ennreal_ofReal)
  rw [hI,←realLineIso_ball_volume u hr]
  exact R136.posAvg_le_max (d:=1) hr (by simp)

lemma annularLineAvg_bound {h:ℝ→ℝ}(hm:Measurable h)(u:ℝ){R:ℝ}(hR:0<R):
    (∫⁻t in Ioc (1:ℝ) 2,ENNReal.ofReal (h (u+R*t)))≤6*realCenteredMax h u:=by
  let I:=Ioo (u-3*R) (u+3*R)
  let G:ℝ→ℝ≥0∞:=I.indicator (fun y=>ENNReal.ofReal (h y))
  have hmG:Measurable G:=hm.ennreal_ofReal.indicator measurableSet_Ioo
  have hPt:(∫⁻t in Ioc (1:ℝ) 2,ENNReal.ofReal (h (u+R*t)))≤∫⁻t,G (u+R*t):=by
    rw [←lintegral_indicator measurableSet_Ioc]
    apply lintegral_mono
    intro t
    by_cases ht:t∈Ioc (1:ℝ) 2
    · have ht':u+R*t∈I:=⟨by nlinarith [ht.1,ht.2],by nlinarith [ht.1,ht.2]⟩
      simp only [indicator_of_mem ht,G,indicator_of_mem ht']
      exact le_rfl
    · rw [indicator_of_notMem ht];exact bot_le
  have hMap:Measure.map (fun t:ℝ=>u+R*t) volume=ENNReal.ofReal R⁻¹•volume:=by
    have he:(fun t:ℝ=>u+R*t)=(fun y:ℝ=>y+u)∘(fun t:ℝ=>R*t):=by funext t;simp [add_comm]
    rw [he,←Measure.map_map (measurable_add_const u) (measurable_const_mul R),Real.map_volume_mul_left hR.ne',
      abs_of_pos (inv_pos.mpr hR),Measure.map_smul,(measurePreserving_add_right volume u).map_eq]
  refine hPt.trans ?_
  rw [←lintegral_map hmG (show Measurable (fun t:ℝ=>u+R*t) from measurable_const.add (measurable_const.mul measurable_id)),hMap,lintegral_smul_measure]
  unfold G
  rw [lintegral_indicator measurableSet_Ioo]
  have hAvg:=realCenteredAvg_compare hm u (r:=3*R) (by positivity)
  refine le_trans ?_ (mul_le_mul_left' hAvg 6)
  rw [div_eq_mul_inv]
  change ENNReal.ofReal R⁻¹ * _ ≤ _
  have he:ENNReal.ofReal R⁻¹=6*(ENNReal.ofReal (2*(3*R)))⁻¹:=by
    rw [←ENNReal.ofReal_inv_of_pos (by positivity:0<2*(3*R)),←ENNReal.ofReal_ofNat (n:=6),
      ←ENNReal.ofReal_mul (by norm_num:0≤(6:ℝ))]
    congr 1
    field_simp [hR.ne']
    <;> ring
  rw [he]
  exact le_of_eq (by ac_rfl)

end
end R324
