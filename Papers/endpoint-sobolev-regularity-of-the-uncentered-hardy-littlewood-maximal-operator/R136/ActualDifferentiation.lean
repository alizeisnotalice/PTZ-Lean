import R136.ActualWeakType
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
namespace R136
open MeasureTheory Set Metric Filter Real R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 700000

lemma posBallAvg_real {d:ℕ} {g:X d→ℝ} (hg:Integrable g volume)
    (hn:∀y,0≤g y) (x:X d) {r:ℝ} (hr:0<r):
    posBallAvg (fun z=>ENNReal.ofReal (g z)) x r=
      ENNReal.ofReal (ballAvg g x r) := by
  have H:=ofReal_setAverage (s:=ball x r) hg.integrableOn (Eventually.of_forall hn)
  rw [setAverage_eq] at H
  unfold posBallAvg ballAvg
  simpa [smul_eq_mul,div_eq_inv_mul] using H.symm

lemma posMax_mono_alpha {d:ℕ} {a b:ℝ} (hab:a≤b) (g:X d→ℝ≥0∞) (x:X d):
    posMax a g x≤posMax b g x := by
  unfold posMax posApertureAvg
  apply iSup_le;intro r
  apply iSup_le;intro y
  split_ifs with h
  · exact posAvg_le_max h.1 (h.2.trans (mul_le_mul_of_nonneg_right hab h.1.le))
  · exact bot_le

theorem posMax_ge_input_ae {d:ℕ} [Nonempty (Fin d)] {g:X d→ℝ} (hg:Integrable g volume)
    (hn:∀y,0≤g y) {α:ℝ} (hα:0≤α):
    ∀ᵐ x ∂volume,ENNReal.ofReal (g x)≤posMax α (fun y=>ENNReal.ofReal (g y)) x := by
  have h:= (Besicovitch.vitaliFamily (volume:Measure (X d))).ae_tendsto_average hg.locallyIntegrable
  filter_upwards [h] with x hx
  have ht: Tendsto (fun r:ℝ=>ENNReal.ofReal (⨍ y in closedBall x r,g y ∂volume)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (g x))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hx.comp (Besicovitch.tendsto_filterAt volume x))
  apply le_of_tendsto ht
  have he:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),0<r:=self_mem_nhdsWithin
  filter_upwards [he] with r hr
  have he:closedBall x r=ᵐ[(volume:Measure (X d))] ball x r:=by
    exact (ae_eq_of_subset_of_measure_ge (μ:=(volume:Measure (X d))) ball_subset_closedBall
      (Measure.addHaar_closedBall_eq_addHaar_ball volume x r).le
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne).symm
  have hA:(⨍ y in closedBall x r,g y ∂volume)=(⨍ y in ball x r,g y ∂volume) :=
    setAverage_congr he
  rw [hA,ofReal_setAverage hg.integrableOn (Eventually.of_forall hn)]
  change posBallAvg (fun y=>ENNReal.ofReal (g y)) x r≤_
  exact posAvg_le_max hr (by simp;positivity)

end
end R136
