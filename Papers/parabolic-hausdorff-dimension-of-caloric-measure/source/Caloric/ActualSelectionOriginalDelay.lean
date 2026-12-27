import Caloric.ActualSelectionPhysicalDelay
import Caloric.ActualRenewalNormalizedInput

/-! Literal original finite eq:delay for the actual joint entrance law
and full finite iid clock environment. Both original parameter rows.
Source-only candidate, no verification claim. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical BigOperators
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1500000

/-- Actual finite→finite iid prefix marginal, no dummy tail variable. -/
theorem selectionForgetTail_measurePreserving {n:ℕ}(s:Fin (n+1)):
    MeasurePreserving (selectionForgetTail s) (renewalEnvironment (n+1)) (renewalEnvironment s.val) := by
  have hm:s.val≤n:=Nat.le_of_lt_succ s.isLt
  let T:=renewalPrefixTailJoin hm
  have hT:=renewalPrefixTailJoin_measurePreserving hm
  have he:selectionForgetTail s ∘ T = Prod.fst:=by
    funext v j
    exact renewalPrefixTailJoin_prefix hm v j
  refine ⟨selectionForgetTail_measurable s,?_⟩
  rw [←hT.map_eq,Measure.map_map (selectionForgetTail_measurable s) T.measurable,he,
    Measure.map_fst_prod,measure_univ,one_smul]

lemma selectionPhysicalHit_mass {D:Set (SpaceTime 1)}(hD:IsOpen D)(z:SpaceTime 1)
    (hFin:∀ᵐp∂wienerMeasure 1,exitTime .forward D z p≠⊤):
    actualPhysicalHitKernel hD z univ=1:=by
  have hm:Measurable (fun p:SpatialPath 1=>actualPhysicalExitRecord D (z,p)):=
    (actualPhysicalExitRecord_measurable hD).comp (measurable_const.prodMk measurable_id)
  rw [actualPhysicalHitKernel_measure hD z,Measure.restrict_eq_self_of_ae_mem hFin,
    Measure.map_apply hm MeasurableSet.univ,preimage_univ,measure_univ]

/-- Exact finite joint law, old j+1 clocks and any number of new clocks.
Entrance η is arbitrary finite; in the manuscript it is a probability
law at absolute time 0 outside C. The only old-law AC input is the
proved actual stage-power conclusion, not a delay or hazard premise. -/
theorem selection_original_finite_delay {n j K:ℕ}(hs:j+1<n+1)(hK:16≤K)
    {a:ℝ≥0}(ha:0<a){C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η]{x₀:ℝ}(hx₀:renewalScalarPoint x₀∈C)(w₀:RenewalPhase)
    (hAC:∀ᵐg∂renewalEnvironment (j+1),
      (renewalMixedHitKernel (n:=j) (by omega:0<2*K) ha hC.isClosed 0 renewalScalarReportCoord η g).fst
        ≪(volume:Measure ℝ))
    {H:ℝ}(hH:0<H)(hGeo:65537*√(√(((2*K:ℕ):ℝ)⁻¹))<1):
    let s:Fin (n+1):=⟨j+1,hs⟩
    (∫⁻w,∫⁻z,∫⁻p,renewalHazardWeight
      (((renewalTailRunTime (2*K) a C 0 (w,z,p)).toReal-
        (renewalTailRunTime (2*K) a C 0 (selectionForgetTail s w,z,p)).toReal)/H^2)
        ∂wienerMeasure 1∂η∂renewalEnvironment (n+1))≤
      ENNReal.ofReal (256*√(√(renewalListScale (2*K) a s.val)/H)/
        (1-65537*√(√(((2*K:ℕ):ℝ)⁻¹)))) * η univ:=by
  intro s
  have hB:0<2*K:=by omega
  let r:Fin (n+1)→ℝ:=fun i=>renewalListScale (2*K) a i.val
  let G:=renewalScalarCarrier C
  let hG:=renewalScalarCarrier_measurable hC.isClosed.measurableSet
  let κ:=renewalMixedGroupedHitKernel (n:=j) hB ha hC.isClosed 0 renewalScalarReportCoord η hG
  let f:=selectionOlderInputDensity s r κ
  let P:=selectionOlderLocationKernel s κ G x₀
  letI:IsMarkovKernel P:=selectionOlderLocationKernel_markov s κ G hG x₀
  obtain ⟨hf,hfp,hOld,hP,hPp⟩:=selectionMixedPrevious_inputs hs hB ha hC.isClosed
    renewalScalarReportCoord renewalScalarReportCoord_measurable η hG x₀
  have hProj:=selectionForgetTail_measurePreserving s
  have hGood:∀ᵐ w∂renewalEnvironment (n+1),
      (renewalMixedHitKernel (n:=j) hB ha hC.isClosed 0 renewalScalarReportCoord η (selectionForgetTail s w)).fst
        ≪(volume:Measure ℝ):=ae_of_ae_map hProj.measurable.aemeasurable (hProj.map_eq.symm▸hAC)
  have hEq: (fun w:RenewalFamily (n+1)=>∫⁻z,∫⁻p,renewalHazardWeight
      (((renewalTailRunTime (2*K) a C 0 (w,z,p)).toReal-
        (renewalTailRunTime (2*K) a C 0 (selectionForgetTail s w,z,p)).toReal)/H^2)∂wienerMeasure 1∂η)
      =ᵐ[renewalEnvironment (n+1)]
        (fun w=>∫⁻t,∫⁻u,∫⁻p,f (w,t)*renewalHazardWeight
        ((renewalExperimentElapsed (2*K) a P C x₀ 0 (w,t,u,p)).toReal/H^2)
        ∂wienerMeasure 1∂renewalUnitUniform∂(volume:Measure ℝ)):=by
    filter_upwards [hGood] with w hw
    exact selectionPhysicalDelay_fixed_environment hs hK ha hC hCn η hx₀ w hw H
  rw [lintegral_congr_ae hEq]
  let F:RenewalExperiment n→ℝ≥0∞:=fun v=>f (renewalExperimentParam v)
  let V:RenewalExperiment n→ℝ≥0∞:=fun v=>F v*renewalHazardWeight
      ((renewalExperimentElapsed (2*K) a P C x₀ 0 v).toReal/H^2)
  have hFm:Measurable F:=hf.comp (renewalExperimentParam_measurable n)
  have hVm:Measurable V:=hFm.mul (renewalHazardWeight_measurable.comp
    ((ENNReal.measurable_toReal.comp (renewalExperimentElapsed_measurable hB ha P hC.isClosed x₀ 0)).div_const _))
  have hW:(∫⁻v,F v∂renewalExperimentLaw n)=η univ:=by
    rw [renewal_experiment_Fubini F hFm]
    simp only [F,renewalExperimentParam,lintegral_const,measure_univ,mul_one]
    have hMass:∀ᵐw∂renewalEnvironment (n+1),(∫⁻t,f (w,t))=η univ:=by
      filter_upwards [hGood] with w hw
      let D:=renewalTailDomain (2*K) a (selectionForgetTail s w) C 0
      let hD:=renewalTailDomain_open (2*K) a (selectionForgetTail s w) hC.isClosed 0
      let X:ℝ×ℝ→SpaceTime 1:=fun v=>renewalReportLift
        (v.1,renewalKernelGroupQuantile P G x₀ ((w,v.1),v.2))
      let μ:Measure (ℝ×ℝ):=(volume.withDensity (fun t=>f (w,t))).prod renewalUnitUniform
      have hX:Measurable X:=renewalReportLift_measurable.comp (measurable_fst.prodMk
        ((renewalKernelGroupQuantile_measurable P hG x₀).comp
          ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)))
      have hMap:Measure.map X μ=η.bind (actualPhysicalHitKernel hD):=
        selectionMixedPrevious_physical_state_law hs hB ha hC.isClosed η hx₀ w hw
      have hm:=congrArg (fun ν:Measure (SpaceTime 1)=>ν univ) hMap
      rw [Measure.map_apply hX MeasurableSet.univ,preimage_univ] at hm
      change ((volume.withDensity (fun t=>f (w,t))).prod renewalUnitUniform) univ= _ at hm
      rw [←Set.univ_prod_univ,Measure.prod_prod,show renewalUnitUniform univ=1 from measure_univ,mul_one,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
        Measure.bind_apply MeasurableSet.univ (Kernel.measurable _).aemeasurable] at hm
      have hOne:∀z,actualPhysicalHitKernel hD z univ=1:=fun z=>
        selectionPhysicalHit_mass hD z (renewalTail_finite hK ha (selectionForgetTail s w) hC hCn 0 z)
      simpa [μ,hOne] using hm
    rw [lintegral_congr_ae hMass,lintegral_const]
    rw [show renewalEnvironment (n+1) univ=1 from measure_univ,mul_one]
  change (∫⁻w,∫⁻t,∫⁻u,∫⁻p,V (w,t,u,p)∂wienerMeasure 1∂renewalUnitUniform∂(volume:Measure ℝ)∂renewalEnvironment (n+1))≤_
  rw [←renewal_experiment_Fubini V hVm]
  have h:=selection_actual_finite_delay hK ha P hPp hC hCn hx₀ s w₀ f hf hfp hOld hH hGeo
  dsimp only at h
  change (∫⁻v,V v∂renewalExperimentLaw n)≤_*(∫⁻v,F v∂renewalExperimentLaw n) at h
  rw [hW] at h
  exact h

/-- Exact original row parameters M=43 or M=66 imply the required
geometric ratio at most 1/2. No numerical approximation. -/
theorem selection_source_row_geometric {M:ℕ}(hM:M=43∨M=66):
    65537*√(√(((2*sourceListK M:ℕ):ℝ)⁻¹))≤(1/2:ℝ):=by
  have hM1:1≤M:=by omega
  have hr:√(((2*sourceListK M:ℕ):ℝ)⁻¹)=contractRho M:=by
    have h:=renewalSourceYoungestSqrt M 1
    rw [renewalYoungestLength_coe (by positivity) (by norm_num:0<(1:ℝ≥0)) 1] at h
    rw [sourceListB_eq hM1]
    simpa [renewalListScale,anchorRad,contractRho] using h
  rw [hr]
  have hRho:contractRho M≤(2:ℝ)⁻¹^42:=by
    unfold contractRho
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have hS:√(contractRho M)≤(2:ℝ)⁻¹^21:=by
    have he : (2:ℝ)⁻¹^42 = ((2:ℝ)⁻¹^21)^2 := by rw [←pow_mul]
    rw [he] at hRho
    exact (Real.sqrt_le_sqrt hRho).trans_eq (Real.sqrt_sq (by positivity))
  exact (mul_le_mul_of_nonneg_left hS (by norm_num)).trans (by norm_num)

/-- The literal two original rows, original Cantor carrier, true actual
old source stage kernel, and probability entrance. Here the old stage
index is j+1, so λ_(j+2)=ρ^(j+1); rewrite k=j+1 to match eq:delay. -/
theorem selection_original_rows_finite_delay {n j M:ℕ}(hs:j+1<n+1)(hRow:M=43∨M=66)
    (η:Measure (SpaceTime 1))[IsProbabilityMeasure η](w₀:RenewalPhase)
    (hAC:∀ᵐg∂renewalEnvironment (j+1),
      (literalSourceStageKernel M (by omega:19≤M) η (j+1) g).fst≪(volume:Measure ℝ))
    {H:ℝ}(hH:0<H):
    let s:Fin (n+1):=⟨j+1,hs⟩
    let C:=renewalPhysicalCantor (contractRho M)
    (∫⁻w,∫⁻z,∫⁻p,renewalHazardWeight
      (((renewalTailRunTime (2*sourceListK M) 1 C 0 (w,z,p)).toReal-
        (renewalTailRunTime (2*sourceListK M) 1 C 0 (selectionForgetTail s w,z,p)).toReal)/H^2)
        ∂wienerMeasure 1∂η∂renewalEnvironment (n+1))≤
      ENNReal.ofReal (512*√((contractRho M)^(j+1)/H)):=by
  intro s C
  have hM:19≤M:=by omega
  have hM1:1≤M:=by omega
  obtain ⟨hρ,hSmall,hSep⟩:=sourceListRho_bounds hM
  have hρ1:contractRho M<1:=by linarith [hSmall]
  have hC:IsCompact C:=renewalPhysicalCantor_compact hρ.le hρ1
  have hCn:C.Nonempty:=renewalPhysicalCantor_nonempty _
  obtain ⟨z₀,hz₀⟩:=hCn
  have hx₀:renewalScalarPoint (z₀ 0)∈C:=by rwa [renewalScalarPoint_coord_inverse]
  have hK:=sourceListK_ge16 hM
  have hB:0<2*sourceListK M:=by omega
  have hG:=selection_source_row_geometric hRow
  have hGeo:65537*√(√(((2*sourceListK M:ℕ):ℝ)⁻¹))<1:=by linarith
  have hOld:∀ᵐg∂renewalEnvironment (j+1),
      (renewalMixedHitKernel (n:=j) hB (by norm_num:0<(1:ℝ≥0)) hC.isClosed 0 renewalScalarReportCoord η g).fst
        ≪(volume:Measure ℝ):=hAC
  have h:=selection_original_finite_delay hs hK (by norm_num:0<(1:ℝ≥0)) hC ⟨z₀,hz₀⟩ η hx₀ w₀ hOld hH hGeo
  dsimp only at h
  rw [measure_univ,mul_one] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hLen:√(renewalListScale (2*sourceListK M) 1 s.val)=(contractRho M)^(j+1):=by
    have hh:=renewalSourceYoungestSqrt M (j+1)
    rw [renewalYoungestLength_coe (by positivity) (by norm_num:0<(1:ℝ≥0)) (j+1)] at hh
    rw [sourceListB_eq hM1]
    exact hh
  rw [hLen,div_le_iff₀ (by linarith : 0<1-65537*√(√(((2*sourceListK M:ℕ):ℝ)⁻¹)))]
  nlinarith [mul_nonneg (Real.sqrt_nonneg ((contractRho M)^(j+1)/H))
    (show 0≤(1/2:ℝ)-65537*√(√(((2*sourceListK M:ℕ):ℝ)⁻¹)) from sub_nonneg.mpr hG)]

end Caloric.Actual
