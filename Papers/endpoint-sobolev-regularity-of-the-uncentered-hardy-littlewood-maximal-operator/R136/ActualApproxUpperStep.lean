import R136.ActualApproxUpper
import R136.ActualContinuousContact
import R136.BVStepTraceTail
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

/-- The upper approximate trace of an actual strong step is its high
trace, including the constant case. -/
theorem actualApproxUpper_eq_step_upper {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hm:Measurable u) (x e:BVSpace d) (he:‖e‖=1) {a b:ℝ} (hab:a≤b)
    (hE:Tendsto (fun r:ℝ=>posBallAvg (stepError u a b x e) x r) (𝓝[>] 0) (𝓝 0)):
    actualApproxUpperRep u x=(b:EReal):=by
  classical
  have hAbove(t:ℝ)(ht:b<t):strongApproxValue (superlevelIndicator u t) x 0:=by
    let C:ℝ:=1/(t-b)
    have hC:0≤C:=one_div_nonneg.mpr (sub_nonneg.mpr ht.le)
    have HT:Tendsto (fun r=>ENNReal.ofReal C*posBallAvg (stepError u a b x e) x r)
        (𝓝[>] (0:ℝ)) (𝓝 0):=by
      simpa using ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).continuousAt.tendsto.comp hE)
    unfold strongApproxValue
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds HT (fun _=>zero_le _)
    intro r
    change posBallAvg (fun y=>ENNReal.ofReal |superlevelIndicator u t y-0|) x r≤ENNReal.ofReal C*posBallAvg (stepError u a b x e) x r
    rw [←posAvg_mul_const (stepError_measurable hm a b x e).aemeasurable]
    unfold posBallAvg
    apply ENNReal.div_le_div_right
    apply lintegral_mono
    intro y
    change ENNReal.ofReal |superlevelIndicator u t y-0|≤ENNReal.ofReal C*stepError u a b x e y
    unfold stepError
    rw [←ENNReal.ofReal_mul hC]
    apply ENNReal.ofReal_le_ofReal
    unfold superlevelIndicator
    by_cases hy:t<u y
    · simp only [hy,if_true,_root_.sub_zero,abs_one]
      have H:(if y∈highHalf x e then b else a)≤b:=by split <;> first | exact le_rfl | exact hab
      unfold C
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (sub_pos.mpr ht),one_mul]
      exact (show t-b≤u y-(if y∈highHalf x e then b else a) by linarith).trans (le_abs_self _)
    · simp [hy,mul_nonneg hC (abs_nonneg _)]
  have hBelow(t:ℝ)(ht:t<b):¬strongApproxValue (superlevelIndicator u t) x 0:=by
    intro hzero
    let δ:ℝ:=b-t
    have hδ:0<δ:=by unfold δ;linarith
    let A:=fun r=>stepTail u x e a b δ r
    let B:=fun r:ℝ=>{y:BVSpace d|y∈ball x r ∧ t<u y}
    let C:=ENNReal.ofReal ((1/4:ℝ)^d)
    have hC:0<C:=ENNReal.ofReal_pos.mpr (by positivity)
    have HT:Tendsto (fun r:ℝ=>volume (A r)/volume (ball x r)+volume (B r)/volume (ball x r))
        (𝓝[>] 0) (𝓝 0):=by
      simpa only [add_zero] using ((stepTail_tends_zero hm x e a b hδ hE).add (strong_superlevelZero_density hm hzero))
    have H:∀ᶠ r:ℝ in 𝓝[>] 0,C≤volume (A r)/volume (ball x r)+volume (B r)/volume (ball x r):=by
      filter_upwards [self_mem_nhdsWithin] with r hr
      let Q:=ball (x+(r/2)•e) (r/4)
      have hQV:volume Q/volume (ball x r)=C:=subball_volume_ratio x _ hr
      have hSub:Q⊆A r∪B r:=by
        intro y hy
        have hY:=high_subball x e he hr hy
        by_cases h:t<u y
        · exact Or.inr ⟨hY.1,h⟩
        · refine Or.inl ⟨hY.1,?_⟩
          rw [if_pos hY.2]
          unfold δ
          exact (show b-t≤-(u y-b) by linarith).trans (neg_le_abs _)
      rw [←hQV,←ENNReal.add_div]
      exact ENNReal.div_le_div_right ((measure_mono hSub).trans (measure_union_le _ _)) _
    exact (not_le_of_gt hC) (ge_of_tendsto HT H)
  unfold actualApproxUpperRep
  apply le_antisymm
  · apply le_of_not_gt
    intro HH
    obtain ⟨t,hBt,hh⟩:=EReal.exists_between_coe_real HH
    have hT:b<t:=EReal.coe_lt_coe_iff.mp hBt
    exact (not_lt_of_ge (sInf_le (show (t:EReal)∈{z:EReal|∃ v:ℝ,z=(v:EReal) ∧ strongApproxValue (superlevelIndicator u v) x 0}
      from ⟨t,rfl,hAbove t hT⟩))) hh
  · apply le_sInf
    rintro _ ⟨t,rfl,hzero⟩
    rw [EReal.coe_le_coe_iff]
    exact le_of_not_gt (fun ht=>hBelow t ht hzero)

end
end R136
