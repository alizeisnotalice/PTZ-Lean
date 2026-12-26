import R339.ActualAffineNormalization
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4000000

theorem actual_pair_bounded_frostman {k m B:ℕ}{gaps:ℕ→ℕ}
    (hLaw:LawPairProperty k m B gaps)(p:RationalPair k)
    (σ:Measure (Param (k+m)))[IsFiniteMeasure σ](hBound:BoundedMeasure σ)
    (hσ:0<σ univ)(hF:Frostman σ (pairT p)):
    ∀ᵐ θ∂(digitLaw (2^B) (fun a=>activeLevel B gaps (a+1))),
      (pairU p:ℝ≥0∞)≤ lowerMeasureDim (σ.map (coordinateProjection θ)):=by
  obtain ⟨M,hM⟩:=hBound
  have hN:=hLaw p (normalizedMeasure σ M) (normalizedMeasure_probability σ hσ M)
    (normalizedMeasure_unit σ M hM) (normalizedMeasure_frostman σ hσ M _ hF)
  filter_upwards [hN] with θ H
  rwa [normalizedMeasure_projected_dim σ hσ M θ] at H

theorem actual_all_bounded_frostman {k m B:ℕ}{gaps:ℕ→ℕ}
    (hLaw:LawPairProperty k m B gaps)(t:ℚ)(ht:0≤t)(htk:(Real.toNNReal t:ℝ≥0∞)<k)
    (σ:Measure (Param (k+m)))(hFinite:IsFiniteMeasure σ)(hBound:BoundedMeasure σ)
    (hσ:0<σ univ)(hF:Frostman σ (Real.toNNReal t)):
    ∀ᵐ θ∂(digitLaw (2^B) (fun a=>activeLevel B gaps (a+1))),
      (Real.toNNReal t:ℝ≥0∞)≤ lowerMeasureDim (σ.map (coordinateProjection θ)):=by
  letI:IsFiniteMeasure σ:=hFinite
  let μ:=digitLaw (D:=k*m) (2^B) (fun a=>activeLevel B gaps (a+1))
  have htk':t<(k:ℚ):=by
    have H:((Real.toNNReal (t:ℝ):NNReal):ℝ)<(k:ℝ):=by exact_mod_cast htk
    rw [Real.coe_toNNReal _ (by exact_mod_cast ht)] at H
    exact_mod_cast H
  have hOne:∀q:ℚ,∀ᵐ θ∂μ,0<q→q<t→(Real.toNNReal q:ℝ≥0∞)≤ lowerMeasureDim (σ.map (coordinateProjection θ)):=by
    intro q
    by_cases hq:0<q
    · by_cases hqt:q<t
      · let p:RationalPair k:=⟨(q,t),hq,hqt,htk'⟩
        exact (actual_pair_bounded_frostman hLaw p σ hBound hσ hF).mono fun _ H _ _=>H
      · exact Eventually.of_forall fun _ _ H=>(hqt H).elim
    · exact Eventually.of_forall fun _ H _=>(hq H).elim
  have hAll:=ae_all_iff.mpr hOne
  filter_upwards [hAll] with θ H
  apply le_of_not_gt
  intro h
  obtain ⟨q,hq,hlo,hhi⟩:=ENNReal.lt_iff_exists_rat_btwn.mp h
  have hqReal:0<(Real.toNNReal (q:ℝ):ℝ):=by exact_mod_cast ((zero_le _).trans_lt hlo)
  have hq0:0<q:=by
    rw [Real.coe_toNNReal _ (by exact_mod_cast hq)] at hqReal
    exact_mod_cast hqReal
  have hqt: q<t:=by
    have H1:(Real.toNNReal (q:ℝ):ℝ)<Real.toNNReal (t:ℝ):=by exact_mod_cast hhi
    rw [Real.coe_toNNReal _ (by exact_mod_cast hq),Real.coe_toNNReal _ (by exact_mod_cast ht)] at H1
    exact_mod_cast H1
  exact hlo.not_le (H q hq0 hqt)

theorem actual_full_projected_measure {k m B:ℕ}{gaps:ℕ→ℕ}(hLaw:LawPairProperty k m B gaps)
    (σ:Measure (Param (k+m)))[IsFiniteMeasure σ](hσ:0<σ univ):
    ∀ᵐ θ∂(digitLaw (2^B) (fun a=>activeLevel B gaps (a+1))),
      lowerMeasureDim (σ.map (coordinateProjection θ))=min (k:ℝ≥0∞) (lowerMeasureDim σ):=
  actual_full_measure_transfer _ coordinateProjection coordinateProjection_lipschitz
    (actual_all_bounded_frostman hLaw) σ hσ

/-- Precisely the additional analytic-set Frostman lemma invoked from
Mattila in section 6 of the manuscript. Actual analytic sets, compact
subset and genuine probability measure, not an axiom. -/
def AnalyticFrostmanInput (D:ℕ):Prop:=
  ∀E:Set (Param D),AnalyticSet E→∀t:NNReal,0<t→(t:ℝ≥0∞)<dimH E→
    ∃K⊆E,IsCompact K∧∃σ:Measure (Param D),IsProbabilityMeasure σ∧
      σ Kᶜ=0∧Frostman σ t

lemma compact_support_bounded {D:ℕ}(σ:Measure (Param D)){K:Set (Param D)}
    (hK:IsCompact K)(hσ:σ Kᶜ=0):BoundedMeasure σ:=by
  obtain ⟨r,hr⟩:=hK.isBounded.subset_ball (0:Param D)
  obtain ⟨M,hM⟩:=exists_nat_gt r
  exact ⟨M,measure_mono_null (compl_subset_compl.mpr (hr.trans (ball_subset_ball hM.le))) hσ⟩

theorem actual_full_projected_set_of_analyticFrostman {k m B:ℕ}{gaps:ℕ→ℕ}
    (hExternal:AnalyticFrostmanInput (k+m))(hk:0<k)
    (hLaw:LawPairProperty k m B gaps)(E:Set (Param (k+m)))(hE:AnalyticSet E):
    ∀ᵐ θ∂(digitLaw (2^B) (fun a=>activeLevel B gaps (a+1))),
      dimH (coordinateProjection θ '' E)=min (k:ℝ≥0∞) (dimH E):=by
  let μ:=digitLaw (D:=k*m) (2^B) (fun a=>activeLevel B gaps (a+1))
  have hOne:∀p:RationalPair k,∀ᵐ θ∂μ,
      (pairT p:ℝ≥0∞)<dimH E→(pairU p:ℝ≥0∞)≤ dimH (coordinateProjection θ '' E):=by
    intro p
    by_cases ht:(pairT p:ℝ≥0∞)<dimH E
    · have htpos:0<pairT p:=by exact_mod_cast ((pairU_pos p).trans (pairUT_lt p))
      obtain ⟨K,hKE,hK,σ,hInst,hMass,hF⟩:=hExternal E hE (pairT p) htpos ht
      letI:IsProbabilityMeasure σ:=hInst
      have hσ:0<σ univ:=by simp
      have hPres:=actual_pair_bounded_frostman hLaw p σ (compact_support_bounded σ hK hMass) hσ hF
      filter_upwards [hPres] with θ H _
      let f:=coordinateProjection θ
      have hf:Continuous f:=(coordinateProjection_lipschitz θ).choose_spec.continuous
      have hComp:IsCompact (f '' K):=hK.image hf
      have hKfull:σ K=1:=by simpa using measure_inter_conull (μ:=σ) (s:=Set.univ) hMass
      have hImg:0<σ.map f (f '' K):=by
        rw [Measure.map_apply hf.measurable hComp.measurableSet]
        exact (show 0<σ K by rw [hKfull];norm_num).trans_le (measure_mono (subset_preimage_image _ _))
      exact H.trans ((lowerMeasureDim_le _ hComp.measurableSet hImg).trans (dimH_mono (Set.image_mono hKE)))
    · exact Eventually.of_forall fun θ H=>(ht H).elim
  have hAll:=ae_all_iff.mpr hOne
  filter_upwards [hAll] with θ H
  have hUpper1:dimH (coordinateProjection θ '' E)≤(k:ℝ≥0∞):=
    (dimH_mono (subset_univ _)).trans_eq (Real.dimH_univ_pi_fin k)
  have hUpper2:dimH (coordinateProjection θ '' E)≤ dimH E:=
    (coordinateProjection_lipschitz θ).choose_spec.dimH_image_le E
  refine le_antisymm (le_min hUpper1 hUpper2) (le_of_not_gt fun h=>?_ )
  obtain ⟨q,hq,hlo,hhi⟩:=ENNReal.lt_iff_exists_rat_btwn.mp h
  obtain ⟨t,ht,htlo,hthi⟩:=ENNReal.lt_iff_exists_rat_btwn.mp hhi
  have hqReal:0<(Real.toNNReal (q:ℝ):ℝ):=by exact_mod_cast ((zero_le _).trans_lt hlo)
  have hq0:0<q:=by rw [Real.coe_toNNReal _ (by exact_mod_cast hq)] at hqReal;exact_mod_cast hqReal
  have hqt:q<t:=by
    have H1:(Real.toNNReal (q:ℝ):ℝ)<(Real.toNNReal (t:ℝ):ℝ):=by exact_mod_cast htlo
    rw [Real.coe_toNNReal _ (by exact_mod_cast hq),Real.coe_toNNReal _ (by exact_mod_cast ht)] at H1
    exact_mod_cast H1
  have htk:t<(k:ℚ):=by
    have H1:(Real.toNNReal (t:ℝ):ℝ)<(k:ℝ):=by exact_mod_cast (hthi.trans_le (min_le_left _ _))
    rw [Real.coe_toNNReal _ (by exact_mod_cast ht)] at H1
    exact_mod_cast H1
  let p:RationalPair k:=⟨(q,t),hq0,hqt,htk⟩
  exact hlo.not_le (H p (hthi.trans_le (min_le_right _ _)))
end
end R339.Actual
