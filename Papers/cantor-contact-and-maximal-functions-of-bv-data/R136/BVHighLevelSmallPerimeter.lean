import R136.BVLevelSetsQuantitative
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- Arbitrarily high actual superlevels can be chosen with arbitrarily small
actual perimeter. This follows from the integrated ramp bound and the
quantitative distributional closure theorem. -/
theorem actualBV_high_level_small_perimeter {d:ℕ} {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u)
    (R:ℝ) {η:ℝ} (hη:0<η):
    ∃ t:ℝ,R<t ∧ ∃ H:PolarGradient univ (superlevelIndicator u t),
      H.mass univ≤ENNReal.ofReal (6*(d:ℝ)*η):=by
  let F:=fun t:ℝ=>liminf (fun n=>layerEnergy u n t) atTop
  have hF:Measurable F:=Measurable.liminf (layerEnergy_measurable hu)
  have hInt:(∫⁻ t:ℝ,F t)<⊤:=(layerEnergy_liminf_integral_bound hu G).trans_lt (ENNReal.mul_lt_top (by norm_num) G.finite)
  let B:Set ℝ:={t|ENNReal.ofReal η≤F t}
  let J:=Ioi R\B
  have hB:MeasurableSet B:=measurableSet_le measurable_const hF
  have hJ:MeasurableSet J:=measurableSet_Ioi.diff hB
  have hBfin:volume B<⊤:=
    (meas_ge_le_lintegral_div (μ:=volume) hF.aemeasurable (ENNReal.ofReal_pos.mpr hη).ne' ENNReal.ofReal_ne_top).trans_lt
      (ENNReal.div_lt_top hInt.ne (ENNReal.ofReal_pos.mpr hη).ne')
  have hJne:volume J≠0:=by
    intro h0
    have hsub:Ioi R⊆J∪B:=fun t ht=>by
      by_cases h:t∈B
      · exact Or.inr h
      · exact Or.inl ⟨ht,h⟩
    have H:volume (Ioi R)≤volume J+volume B:=(measure_mono hsub).trans (measure_union_le J B)
    rw [Real.volume_Ioi,h0,zero_add] at H
    exact (not_le_of_gt hBfin) H
  letI:NeBot (ae (volume.restrict J)):=ae_restrict_neBot.mpr hJne
  obtain ⟨t,ht,hne⟩:=((ae_restrict_mem (μ:=volume) hJ).and
    (ae_restrict_of_ae (ae_superlevel_nonatom hu.aestronglyMeasurable.aemeasurable))).exists
  have htR:R<t:=ht.1
  have hFlt:F t<ENNReal.ofReal η:=lt_of_not_ge ht.2
  obtain ⟨H,hH⟩:=actualBV_superlevel_perimeter_bound hu G t (hFlt.trans ENNReal.ofReal_lt_top) hne hη
  refine ⟨t,htR,H,hH.trans ?_⟩
  apply ENNReal.ofReal_le_ofReal
  have hFreal:(F t).toReal≤η:=(ENNReal.toReal_mono ENNReal.ofReal_ne_top hFlt.le).trans_eq (ENNReal.toReal_ofReal hη.le)
  nlinarith [show 0≤(d:ℝ) by positivity]

end
end R136
