import R136.PerimeterTraceHausdorff
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000

/-- Every actual finite measure has finite upper (d-1)-density at
codimension-one Hausdorff-almost every point. -/
theorem hausdorff_ae_finite_upper_density {d:ℕ} (μ:Measure (X d)) [IsFiniteMeasure μ] (n:ℕ):
    ∀ᵐ x ∂μH[(n:ℝ)],∃ C:ℝ,0<C ∧ ∃ ρ:ℝ,0<ρ ∧ ∀ r:ℝ,0 < r → r < ρ →
       μ (ball x r)≤ENNReal.ofReal C*(ENNReal.ofReal r)^n:=by
  let c:=fun k:ℕ=>(k:ℝ≥0∞)+1
  let S:=⋂ k,codimUpperDensitySet μ (c k) n
  have hC(k:ℕ):0<c k:=by unfold c; positivity
  have hCt(k:ℕ):c k≠⊤:=by simp [c]
  have hB(k:ℕ):μH[(n:ℝ)] S≤(6:ℝ≥0∞)^n*μ univ/c k:=
    (measure_mono (iInter_subset _ k)).trans (codimUpperDensitySet_hausdorff_le μ (hC k) (hCt k) n)
  have hT:Tendsto (fun k=>((6:ℝ≥0∞)^n*μ univ)/c k) atTop (𝓝 0):=by
    have hInv:Tendsto (fun k=>1/c k) atTop (𝓝 0):=by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (h:=fun k:ℕ=>(k:ℝ≥0∞)⁻¹) ENNReal.tendsto_inv_nat_nhds_zero
        (fun _=>zero_le _) (fun k=>by rw [one_div];exact ENNReal.inv_le_inv.mpr (le_self_add))
    have H:=((ENNReal.continuous_const_mul (a:=(6:ℝ≥0∞)^n*μ univ)
      (ENNReal.mul_ne_top (by simp) (measure_ne_top μ _))).continuousAt.tendsto.comp hInv)
    simpa only [div_eq_mul_inv,one_div,Function.comp_def,mul_zero,one_mul] using H
  have hNull:μH[(n:ℝ)] S=0:=le_antisymm (ge_of_tendsto' hT hB) (zero_le _)
  have hAE:∀ᵐ x ∂μH[(n:ℝ)],x∉S:=by rw [ae_iff];simpa only [mem_setOf_eq,not_not] using hNull
  filter_upwards [hAE] with x hx
  unfold S at hx
  rw [mem_iInter] at hx
  push_neg at hx
  obtain ⟨k,hk⟩:=hx
  unfold codimUpperDensitySet at hk
  simp only [mem_setOf_eq] at hk
  push_neg at hk
  obtain ⟨ρ,hρ,hB⟩:=hk
  exact ⟨(k:ℝ)+1,by positivity,ρ,hρ,fun r hr hrρ=>by
    have H:μ (ball x r)<c k*(ENNReal.ofReal r)^n:=hB r hr hrρ.le
    simpa [c,ENNReal.ofReal_add (Nat.cast_nonneg k) (by norm_num:0≤(1:ℝ))] using H.le⟩

end
end R136
