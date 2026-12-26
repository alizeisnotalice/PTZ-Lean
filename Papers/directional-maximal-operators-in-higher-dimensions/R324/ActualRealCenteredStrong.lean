import R324.ActualLineChart
namespace R324
open MeasureTheory Set Filter Real Finset Metric
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1200000

def realCenteredMax (h:ℝ→ℝ)(u:ℝ):ℝ≥0∞:=
  R136.posMax 0 (fun z=>ENNReal.ofReal (h (realLineIso.symm z))) (realLineIso u)
def realCenteredStrongC (p:ℝ):ℝ≥0∞:=ENNReal.ofReal ((2*3)*p*2^(p-1)/(p-1))
lemma realCenteredMax_measurable {h:ℝ→ℝ}(hm:Measurable h):Measurable (realCenteredMax h):=
  (R136.posMax_measurable (d:=1) (show 0≤(0:ℝ) from le_rfl) (fun z=>ENNReal.ofReal (h (realLineIso.symm z)))).comp realLineIso.continuous.measurable
lemma realCenteredMax_bound {h:ℝ→ℝ}{M:ℝ}(hM:∀u,h u≤M)(u:ℝ):realCenteredMax h u≤ENNReal.ofReal M:=by
  unfold realCenteredMax R136.posMax R136.posApertureAvg
  apply iSup_le
  intro r
  apply iSup_le
  intro y
  split_ifs with hY
  · refine le_trans ?_ (R17.posBallAvg_const (d:=1) (ENNReal.ofReal M) y hY.1).le
    unfold R136.posBallAvg
    exact ENNReal.div_le_div_right (lintegral_mono (fun _=>ENNReal.ofReal_le_ofReal (hM _))) _
  · exact bot_le

theorem realCenteredMax_strong {h:ℝ→ℝ}(hm:Measurable h)(hi:Integrable h volume)(hn:∀u,0≤h u)
    {M p:ℝ}(hb:∀x,h x≤M)(hp:1<p):
    (∫⁻u,(realCenteredMax h u)^p)≤realCenteredStrongC p*(∫⁻u,ENNReal.ofReal ((h u)^p)):=by
  let g:EuclideanSpace ℝ (Fin 1)→ℝ:=fun z=>h (realLineIso.symm z)
  have hmg:Measurable g:=hm.comp realLineIso.symm.continuous.measurable
  have hig:Integrable g volume:=(realLineIso.symm.measurePreserving.integrable_comp hm.aestronglyMeasurable).2 hi
  have hnG:∀z,0≤g z:=fun z=>hn _
  have H:=R17.actual_maximal_strong_rpow (d:=1) hmg hig hnG (α:=0) (by norm_num) hp
  have he:∀u,ENNReal.ofReal ((R17.maxReal 0 g (realLineIso u))^p)=(realCenteredMax h u)^p:=by
    intro u
    unfold R17.maxReal
    change ENNReal.ofReal ((realCenteredMax h u).toReal^p)=_
    rw [←ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by linarith),ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (realCenteredMax_bound hb u))]
  have hgM:Measurable (fun z=>ENNReal.ofReal ((R17.maxReal 0 g z)^p)):=
    (((R136.posMax_measurable (d:=1) (show 0≤(0:ℝ) from le_rfl) (fun z=>ENNReal.ofReal (g z))).ennreal_toReal).pow_const p).ennreal_ofReal
  rw [←realLineIso_measurePreserving.lintegral_comp hgM] at H
  simp_rw [he] at H
  rw [←realLineIso_measurePreserving.lintegral_comp (hmg.pow_const p).ennreal_ofReal] at H
  simpa [g,realCenteredStrongC] using H

end
end R324
