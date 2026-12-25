import R136.ActualCantorMass
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

/-- True approximate upper limit, defined by the vanishing density of
superlevel sets (including extended values). -/
def actualApproxUpperRep {d:ℕ} (u:BVSpace d→ℝ) (x:BVSpace d):EReal :=
  sInf {z:EReal | ∃ t:ℝ,z=(t:EReal) ∧ strongApproxValue (superlevelIndicator u t) x 0}

lemma strongApproxValue_error_domination {d:ℕ} {u w:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) {x:BVSpace d} {L M C:ℝ} (hC:0≤C)
    (hL:strongApproxValue u x L) (herr:∀y,|w y-M|≤C*|u y-L|):
    strongApproxValue w x M:=by
  unfold strongApproxValue at *
  have H:Tendsto (fun r=>ENNReal.ofReal C*posBallAvg (fun y=>ENNReal.ofReal |u y-L|) x r)
      (𝓝[>] (0:ℝ)) (𝓝 0):=by
    simpa using ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp hL)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds H (fun _=>zero_le _) 
  intro r
  change posBallAvg (fun y=>ENNReal.ofReal |w y-M|) x r≤ENNReal.ofReal C*posBallAvg (fun y=>ENNReal.ofReal |u y-L|) x r
  rw [←posAvg_mul_const ((hu.aestronglyMeasurable.aemeasurable.sub aemeasurable_const).abs.ennreal_ofReal)]
  unfold posBallAvg
  apply ENNReal.div_le_div_right
  apply lintegral_mono
  intro y
  change ENNReal.ofReal |w y-M|≤ENNReal.ofReal C*ENNReal.ofReal |u y-L|
  rw [←ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (herr y)

lemma strongApprox_superlevel_zero {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {x:BVSpace d} {L t:ℝ} (hL:strongApproxValue u x L) (ht:L<t):
    strongApproxValue (superlevelIndicator u t) x 0:=by
  apply strongApproxValue_error_domination hu (div_nonneg (by norm_num:0≤(1:ℝ)) (sub_nonneg.mpr ht.le)) hL
  intro y
  unfold superlevelIndicator
  by_cases hy:t<u y
  · simp [hy]
    rw [mul_comm,←div_eq_mul_inv,le_div_iff₀ (sub_pos.mpr ht)]
    simpa [abs_of_pos (by linarith:0<u y-L)] using (by linarith: t-L≤u y-L)
  · simp [hy]
    exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr ht.le)) (abs_nonneg _)

lemma strongApprox_superlevel_one {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {x:BVSpace d} {L t:ℝ} (hL:strongApproxValue u x L) (ht:t<L):
    strongApproxValue (superlevelIndicator u t) x 1:=by
  apply strongApproxValue_error_domination hu (div_nonneg (by norm_num:0≤(1:ℝ)) (sub_nonneg.mpr ht.le)) hL
  intro y
  unfold superlevelIndicator
  by_cases hy:t<u y
  · simp [hy]
    exact mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr ht.le)) (abs_nonneg _)
  · simp [hy]
    rw [mul_comm,←div_eq_mul_inv,le_div_iff₀ (sub_pos.mpr ht)]
    simpa [abs_of_neg (by linarith: u y-L<0)] using (by linarith:L-t≤-(u y-L))

theorem actualApproxUpper_eq_strong {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {x:BVSpace d} {L:ℝ} (hL:strongApproxValue u x L):actualApproxUpperRep u x=(L:EReal):=by
  unfold actualApproxUpperRep
  apply le_antisymm
  · by_contra! HH
    obtain ⟨t,hLt,hh⟩:=EReal.exists_between_coe_real HH
    have hT:L<t:=EReal.coe_lt_coe_iff.mp hLt
    exact (not_lt_of_ge (sInf_le (show (t:EReal)∈{z:EReal|∃ v:ℝ,z=(v:EReal) ∧ strongApproxValue (superlevelIndicator u v) x 0}
      from ⟨t,rfl,strongApprox_superlevel_zero hu hL hT⟩))) hh
  · apply le_sInf
    rintro _ ⟨t,rfl,hzero⟩
    rw [EReal.coe_le_coe_iff]
    by_contra! ht
    have hone:=strongApprox_superlevel_one hu hL ht
    have H:=strongApproxValue_order (superlevelIndicator_locallyIntegrable hu t) (fun _=>le_rfl) hone hzero
    norm_num at H
end
end R136
