import R136.BVVanishingDensityBudget
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- On any positive upper density stratum, a null set of the actual finite
measure is Hausdorff-null. Localized outer regularity and the already proved
vanishing-density Vitali budget give the reverse absolute continuity, not
just a global density estimate. -/
theorem hausdorff_null_of_measure_null_on_density {d:ℕ} (μ:Measure (X d))
    [IsFiniteMeasure μ] {c:ℝ≥0∞} (hc:0<c) (hct:c≠⊤) (n:ℕ)
    {S:Set (X d)} (hS:S⊆codimUpperDensitySet μ c n) (hN:μ S=0):μH[(n:ℝ)] S=0:=by
  let r(k:ℕ):ℝ:=1/((k:ℝ)+1)
  have hr(k:ℕ):0<r k:=by unfold r;positivity
  have H(k:ℕ):∃ O:Set (X d),S⊆O ∧ IsOpen O ∧ μ O<ENNReal.ofReal (r k):=by
    obtain ⟨O,hSO,hO,hμO⟩:=S.exists_isOpen_lt_of_lt (μ:=μ) (ENNReal.ofReal (r k))
      (show μ S<ENNReal.ofReal (r k) by rw [hN];exact ENNReal.ofReal_pos.mpr (hr k))
    exact ⟨O,hSO,hO,hμO⟩
  choose O hSO hO hμO using H
  let μ'(k:ℕ):Measure (X d):=μ.restrict (O k)
  have hM:Tendsto (fun k=>(μ' k) univ) atTop (𝓝 0):=by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h:=fun k=>ENNReal.ofReal (r k)) ?_ (fun _=>zero_le _) 
      (fun k=>by unfold μ';rw [Measure.restrict_apply_univ];exact (hμO k).le)
    simpa [r,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp tendsto_one_div_add_atTop_nhds_zero_nat
  apply hausdorff_null_of_vanishing_density_budget μ' hM r hr tendsto_one_div_add_atTop_nhds_zero_nat S hc hct n
  intro k x hx
  obtain ⟨ε,hε,hB⟩:=Metric.mem_nhds_iff.mp ((hO k).mem_nhds (hSO k hx))
  obtain ⟨s,hs,hsR,hsD⟩:=hS hx (min ε (r k)) (lt_min hε (hr k))
  refine ⟨s,hs,hsR.trans (min_le_right _ _),?_⟩
  unfold μ'
  rw [Measure.restrict_apply measurableSet_ball,inter_eq_left.mpr ((ball_subset_ball (hsR.trans (min_le_left _ _))).trans hB)]
  exact hsD

end
end R136
