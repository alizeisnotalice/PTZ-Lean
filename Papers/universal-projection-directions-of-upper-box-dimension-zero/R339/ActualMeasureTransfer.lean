import R339.ActualRestriction
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

def BoundedMeasure {D:ℕ}(σ:Measure (Param D)):Prop:=
    ∃M:ℕ,σ (ball 0 (M:ℝ))ᶜ=0

lemma lowerMeasureDim_nonzero_map_le {D k:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ]
    (hσ:0<σ univ)(f:Param D→Param k){K:ℝ≥0}(hLip:LipschitzWith K f):
    lowerMeasureDim (σ.map f)≤ min (k:ℝ≥0∞) (lowerMeasureDim σ):=by
  have hF:Measurable f:=hLip.continuous.measurable
  apply le_min
  · have hmap:0<σ.map f univ:=by rw [Measure.map_apply hF MeasurableSet.univ,preimage_univ];exact hσ
    exact (lowerMeasureDim_le _ MeasurableSet.univ hmap).trans_eq (Real.dimH_univ_pi_fin k)
  · unfold lowerMeasureDim
    refine le_iInf fun F=>le_iInf fun hF₀=>le_iInf fun hPos=>?_
    obtain ⟨C,hCF,hComp,hC⟩:=PolishSpace.innerRegular_isCompact_isClosed_measurableSet σ hF₀ 0 hPos
    have hImg:IsCompact (f '' C):=hComp.1.image hLip.continuous
    have hμImg:0<σ.map f (f '' C):=by
      rw [Measure.map_apply hF hImg.measurableSet]
      exact hC.trans_le (measure_mono (subset_preimage_image _ _))
    exact (lowerMeasureDim_le _ hImg.measurableSet hμImg).trans ((hLip.dimH_image_le C).trans (dimH_mono hCF))

lemma positive_restriction_exists {D:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ]
    (t:NNReal)(ht:(t:ℝ≥0∞)<lowerMeasureDim σ)
    {F:Set (Param D)}(hF:MeasurableSet F)(hσ:0<σ F):
    ∃J M:ℕ,0<σ.restrict (goodRestriction σ t J M) F:=by
  have hNull:=highMassLimsup_null σ t ht
  have hMass:σ (F∩(highMassLimsup σ t)ᶜ)=σ F:=by
    apply measure_inter_conull
    simpa using hNull
  rw [goodRestriction_cover] at hMass
  have hEq:F∩(⋃p:ℕ×ℕ,goodRestriction σ t p.1 p.2)=
    ⋃p:ℕ×ℕ,F∩goodRestriction σ t p.1 p.2:=by rw [Set.inter_iUnion]
  rw [hEq] at hMass
  obtain ⟨⟨J,M⟩,hJM⟩:∃p:ℕ×ℕ,0<σ (F∩goodRestriction σ t p.1 p.2):=by
    by_contra! h
    have hzero:σ (⋃p:ℕ×ℕ,F∩goodRestriction σ t p.1 p.2)=0:=measure_iUnion_null fun p=>le_antisymm (h p) (zero_le _)
    rw [hMass] at hzero
    exact hσ.ne' hzero
  exact ⟨J,M,by rwa [Measure.restrict_apply hF]⟩

lemma bounded_goodRestriction {D:ℕ}(σ:Measure (Param D))[IsFiniteMeasure σ](t:NNReal)(J M:ℕ):
    BoundedMeasure (σ.restrict (goodRestriction σ t J M)):=by
  refine ⟨M,?_⟩
  rw [Measure.restrict_apply measurableSet_ball.compl]
  have h: (ball (0:Param D) (M:ℝ))ᶜ∩goodRestriction σ t J M=∅:=by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hx.1 hx.2.1
  rw [h,measure_empty]

/-- The passage from bounded true Frostman sources to arbitrary finite
positive Borel measures, at a fixed exponent. The single input is the
actual projection assertion for bounded Frostman sources; no
unverified concentration or covering bridge is hidden. -/
theorem actual_fixed_exponent_measure_transfer {Ω:Type*}[MeasurableSpace Ω]{D k:ℕ}
    (ν:Measure Ω)(f:Ω→Param D→Param k)(hf:∀θ,Measurable (f θ))(t:NNReal)
    (hFrost:∀σ:Measure (Param D),IsFiniteMeasure σ→BoundedMeasure σ→0<σ univ→Frostman σ t→
      ∀ᵐ θ∂ν,(t:ℝ≥0∞)≤ lowerMeasureDim (σ.map (f θ)))
    (σ:Measure (Param D))[IsFiniteMeasure σ](ht:(t:ℝ≥0∞)<lowerMeasureDim σ):
    ∀ᵐ θ∂ν,(t:ℝ≥0∞)≤ lowerMeasureDim (σ.map (f θ)):=by
  have hOne:∀p:ℕ×ℕ,∀ᵐ θ∂ν,
      0<σ.restrict (goodRestriction σ t p.1 p.2) univ →
      (t:ℝ≥0∞)≤ lowerMeasureDim ((σ.restrict (goodRestriction σ t p.1 p.2)).map (f θ)):=by
    intro ⟨J,M⟩
    by_cases h:0<σ.restrict (goodRestriction σ t J M) univ
    · exact (hFrost _ inferInstance (bounded_goodRestriction σ t J M) h
        (actual_restriction_frostman σ t J M)).mono fun _ hθ _=>hθ
    · exact Eventually.of_forall fun θ H=>(h H).elim
  have hAll:∀ᵐ θ∂ν,∀p:ℕ×ℕ,
      0<σ.restrict (goodRestriction σ t p.1 p.2) univ →
      (t:ℝ≥0∞)≤ lowerMeasureDim ((σ.restrict (goodRestriction σ t p.1 p.2)).map (f θ)):=ae_all_iff.mpr hOne
  filter_upwards [hAll] with θ H
  unfold lowerMeasureDim
  refine le_iInf fun F=>le_iInf fun hF=>le_iInf fun hMass=>?_
  have hFpre:MeasurableSet (f θ ⁻¹' F):=hF.preimage (hf θ)
  rw [Measure.map_apply (hf θ) hF] at hMass
  obtain ⟨J,M,hJM⟩:=positive_restriction_exists σ t ht hFpre hMass
  let τ:=σ.restrict (goodRestriction σ t J M)
  have hτ:0<τ univ:=hJM.trans_le (measure_mono (subset_univ _))
  have hR:=H (J,M) hτ
  have hτF:0<τ.map (f θ) F:=by rw [Measure.map_apply (hf θ) hF];exact hJM
  exact hR.trans (lowerMeasureDim_le _ hF hτF)

theorem actual_full_measure_transfer {Ω:Type*}[MeasurableSpace Ω]{D k:ℕ}
    (ν:Measure Ω)(f:Ω→Param D→Param k)(hf:∀θ,∃K:ℝ≥0,LipschitzWith K (f θ))
    (hFrost:∀t:ℚ,0 ≤ t→(Real.toNNReal t:ℝ≥0∞)<k→∀σ:Measure (Param D),IsFiniteMeasure σ→
      BoundedMeasure σ→0<σ univ→Frostman σ (Real.toNNReal t)→
      ∀ᵐ θ∂ν,(Real.toNNReal t:ℝ≥0∞)≤ lowerMeasureDim (σ.map (f θ)))
    (σ:Measure (Param D))[IsFiniteMeasure σ](hσ:0<σ univ):
    ∀ᵐ θ∂ν,lowerMeasureDim (σ.map (f θ))=min (k:ℝ≥0∞) (lowerMeasureDim σ):=by
  have hm:∀θ,Measurable (f θ):=fun θ=>(hf θ).choose_spec.continuous.measurable
  have hOne:∀t:ℚ,∀ᵐ θ∂ν,0 ≤ t→(Real.toNNReal t:ℝ≥0∞)< min (k:ℝ≥0∞) (lowerMeasureDim σ)→
      (Real.toNNReal t:ℝ≥0∞)≤ lowerMeasureDim (σ.map (f θ)):=by
    intro t
    by_cases ht:0 ≤ t
    · by_cases htk:(Real.toNNReal t:ℝ≥0∞)< min (k:ℝ≥0∞) (lowerMeasureDim σ)
      · exact (actual_fixed_exponent_measure_transfer ν f hm (Real.toNNReal t)
          (hFrost t ht (htk.trans_le (min_le_left _ _))) σ (htk.trans_le (min_le_right _ _))).mono fun _ H _ _=>H
      · exact Eventually.of_forall fun θ _ H=>(htk H).elim
    · exact Eventually.of_forall fun θ H _=>(ht H).elim
  have hAll:=ae_all_iff.mpr hOne
  filter_upwards [hAll] with θ H
  have hUpper:=lowerMeasureDim_nonzero_map_le σ hσ (f θ) (hf θ).choose_spec
  refine le_antisymm hUpper (le_of_not_gt fun h=>?_ )
  obtain ⟨q,hq,hqLo,hqHi⟩:=ENNReal.lt_iff_exists_rat_btwn.mp h
  exact hqLo.not_le (H q hq hqHi)
end
end R339.Actual
