import Caloric.ActualSelectionFiniteDelay
import Caloric.ActualLiteralSourceInduction

/-! Same-path physical old-hit delay law, including the real stopped
state + full future and the exact causal prefix density. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical BigOperators
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1500000

lemma selectionOldDomain_subset {n j B:ℕ}(hs:j+1<n+1)(hB:0<B){a:ℝ≥0}(ha:0<a)
    (w:RenewalFamily (n+1))(C:Set (Spatial 1)):
    renewalTailDomain B a (selectionForgetTail (⟨j+1,hs⟩:Fin (n+1)) w) C 0 ⊆
      renewalTailDomain B a w C 0 := by
  intro z hz
  by_contra hNot
  have h := (renewalTailDomain_notMem_iff hB ha w C 0 z).mp hNot
  exact ((renewalTailDomain_notMem_iff hB ha (selectionForgetTail (⟨j+1,hs⟩:Fin (n+1)) w) C 0 z).mpr
    ⟨h.1,fun i _=>h.2 (selectionOldIndex (⟨j+1,hs⟩:Fin (n+1)) i) (Nat.zero_le _)⟩) hz

/-- Test the actual physical remaining Wiener future with the physical
exponential defect; input includes absolute old contact time. -/
def selectionPhysicalDelayTest (Ω:Set (SpaceTime 1))(H:ℝ)(v:SpaceTime 1×SpatialPath 1):ℝ≥0∞:=
  renewalHazardWeight ((exitTime .forward Ω v.1 v.2).toReal/H^2)

theorem selectionPhysicalDelayTest_measurable {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(H:ℝ):
    Measurable (selectionPhysicalDelayTest Ω H):=
  renewalHazardWeight_measurable.comp ((ENNReal.measurable_toReal.comp
    (actual_exitTime_joint_measurable (c:=.forward) hΩ)).div_const _)

/-- Exact law of the same-path difference of finite nested first times.
Includes true immediate exits through the already-verified static
physical-frame theorem. The independent continuation is a proved
identity of measures, not an independence hypothesis at a later time. -/
theorem selection_same_path_delay_integral {D Ω:Set (SpaceTime 1)}(hD:IsOpen D)(hDc:Dᶜ.Nonempty)
    (hΩ:IsOpen Ω)(hSub:D⊆Ω)(z:SpaceTime 1)
    (hDFin:∀ᵐp∂wienerMeasure 1,exitTime .forward D z p≠⊤)
    (hΩFin:∀ᵐp∂wienerMeasure 1,exitTime .forward Ω z p≠⊤)(H:ℝ):
    (∫⁻p,renewalHazardWeight (((exitTime .forward Ω z p).toReal-
      (exitTime .forward D z p).toReal)/H^2)∂wienerMeasure 1)=
      ∫⁻v,selectionPhysicalDelayTest Ω H v∂(actualPhysicalHitKernel hD z).prod (wienerMeasure 1) := by
  let P:=wienerMeasure 1
  let τ (p:SpatialPath 1):=(exitTime .forward D z p).toNNReal
  let F (p:SpatialPath 1):=(actualPhysicalExitRecord D (z,p),spatialPathShift (τ p) p)
  have hLaw := actualPhysicalHitKernel_frame hD hDc z
  change Measure.map F (P.restrict (finiteExitSet .forward D z)) = _ at hLaw
  have hR : P.restrict (finiteExitSet .forward D z)=P:=Measure.restrict_eq_self_of_ae_mem hDFin
  rw [hR] at hLaw
  have hF:Measurable F:=
    ((actualPhysicalExitRecord_measurable hD).comp (measurable_const.prodMk measurable_id)).prodMk
      (((spatialPathShift_joint_continuous 1).measurable).comp ((exitNNReal_measurable hD z).prodMk measurable_id))
  rw [←hLaw,lintegral_map (selectionPhysicalDelayTest_measurable hΩ H) hF]
  apply lintegral_congr_ae
  filter_upwards [hDFin,hΩFin] with p hp hq
  have h:=renewal_nested_exit_real_delay hD hΩ hSub z p hp hq
  change renewalHazardWeight (((exitTime .forward Ω z p).toReal-(exitTime .forward D z p).toReal)/H^2)=
      renewalHazardWeight ((exitTime .forward Ω (trajectory .forward z p (τ p))
        (spatialPathShift (τ p) p)).toReal/H^2)
  rw [h.2]

/-- Equality between old-hit law then fresh future and exact original
same-path delay, integrated over the original entrance η. -/
theorem selection_same_path_delay_entrance {D Ω:Set (SpaceTime 1)}(hD:IsOpen D)(hDc:Dᶜ.Nonempty)
    (hΩ:IsOpen Ω)(hSub:D⊆Ω)(η:Measure (SpaceTime 1))
    (hDFin:∀z,∀ᵐp∂wienerMeasure 1,exitTime .forward D z p≠⊤)
    (hΩFin:∀z,∀ᵐp∂wienerMeasure 1,exitTime .forward Ω z p≠⊤)(H:ℝ):
    (∫⁻z,∫⁻p,renewalHazardWeight (((exitTime .forward Ω z p).toReal-
      (exitTime .forward D z p).toReal)/H^2)∂wienerMeasure 1∂η)=
      ∫⁻v,selectionPhysicalDelayTest Ω H v∂(η.bind (actualPhysicalHitKernel hD)).prod (wienerMeasure 1) := by
  let G:SpaceTime 1→ℝ≥0∞:=fun z=>∫⁻p,selectionPhysicalDelayTest Ω H (z,p)∂wienerMeasure 1
  have hG:Measurable G:=(selectionPhysicalDelayTest_measurable hΩ H).lintegral_prod_right'
  rw [lintegral_prod _ (selectionPhysicalDelayTest_measurable hΩ H).aemeasurable,
      Measure.lintegral_bind (Kernel.measurable (actualPhysicalHitKernel hD)).aemeasurable hG.aemeasurable]
  apply lintegral_congr
  intro z
  rw [selection_same_path_delay_integral hD hDc hΩ hSub z (hDFin z) (hΩFin z) H,
    lintegral_prod _ (selectionPhysicalDelayTest_measurable hΩ H).aemeasurable]

/-- For each full finite clock configuration with AC actual old contact
time, the exact conditional location experiment recovers the SAME-PATH
delay distribution, not just the terminal position marginal. -/
theorem selectionPhysicalDelay_fixed_environment {n j K:ℕ}(hs:j+1<n+1)
    (hK:16≤K){a:ℝ≥0}(ha:0<a){C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η]{x₀:ℝ}(hx₀:renewalScalarPoint x₀∈C)
    (w:RenewalFamily (n+1))
    (hAC:(renewalMixedHitKernel (n:=j) (by omega:0<2*K) ha hC.isClosed 0 renewalScalarReportCoord η
      (selectionForgetTail (⟨j+1,hs⟩:Fin (n+1)) w)).fst≪(volume:Measure ℝ))(H:ℝ):
    let s:Fin (n+1):=⟨j+1,hs⟩
    let hB:0<2*K:=by omega
    let r:Fin (n+1)→ℝ:=fun i=>renewalListScale (2*K) a i.val
    let G:=renewalScalarCarrier C
    let hG:=renewalScalarCarrier_measurable hC.measurableSet
    let κ:=renewalMixedGroupedHitKernel (n:=j) hB ha hC.isClosed 0 renewalScalarReportCoord η hG
    let f:=selectionOlderInputDensity s r κ
    let P:=selectionOlderLocationKernel s κ G x₀
    letI:IsMarkovKernel P:=selectionOlderLocationKernel_markov s κ G hG x₀
    let D:=renewalTailDomain (2*K) a (selectionForgetTail s w) C 0
    let Ω:=renewalTailDomain (2*K) a w C 0
    (∫⁻z,∫⁻p,renewalHazardWeight (((exitTime .forward Ω z p).toReal-
      (exitTime .forward D z p).toReal)/H^2)∂wienerMeasure 1∂η)=
      ∫⁻t,∫⁻u,∫⁻p,f (w,t)*renewalHazardWeight
        ((renewalExperimentElapsed (2*K) a P C x₀ 0 (w,t,u,p)).toReal/H^2)
        ∂wienerMeasure 1∂renewalUnitUniform∂(volume:Measure ℝ):=by
  intro s hB r G hG κ f P
  letI:IsMarkovKernel P:=selectionOlderLocationKernel_markov s κ G hG x₀
  intro D Ω
  have hD:IsOpen D:=renewalTailDomain_open _ _ _ hC.isClosed _
  have hΩ:IsOpen Ω:=renewalTailDomain_open _ _ _ hC.isClosed _
  have hDc:Dᶜ.Nonempty:=renewalTail_complement_nonempty hK ha (selectionForgetTail s w) hC hCn 0 (0,timeMake 0)
  have hSub:D⊆Ω:=selectionOldDomain_subset hs hB ha w C
  have hDf:∀z,∀ᵐp∂wienerMeasure 1,exitTime .forward D z p≠⊤:=fun z=>
    renewalTail_finite hK ha (selectionForgetTail s w) hC hCn 0 z
  have hΩf:∀z,∀ᵐp∂wienerMeasure 1,exitTime .forward Ω z p≠⊤:=fun z=>
    renewalTail_finite hK ha w hC hCn 0 z
  rw [selection_same_path_delay_entrance hD hDc hΩ hSub η hDf hΩf H]
  let X:ℝ×ℝ→SpaceTime 1:=fun v=>renewalReportLift
    (v.1,renewalKernelGroupQuantile P G x₀ ((w,v.1),v.2))
  let μ:Measure (ℝ×ℝ):=(volume.withDensity (fun t=>f (w,t))).prod renewalUnitUniform
  have hX:Measurable X:=renewalReportLift_measurable.comp (measurable_fst.prodMk
    ((renewalKernelGroupQuantile_measurable P hG x₀).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)))
  have hMap:Measure.map X μ=η.bind (actualPhysicalHitKernel hD):=
    selectionMixedPrevious_physical_state_law hs hB ha hC.isClosed η hx₀ w hAC
  let J:SpaceTime 1→ℝ≥0∞:=fun z=>∫⁻p,selectionPhysicalDelayTest Ω H (z,p)∂wienerMeasure 1
  have hJ:Measurable J:=(selectionPhysicalDelayTest_measurable hΩ H).lintegral_prod_right'
  rw [lintegral_prod _ (selectionPhysicalDelayTest_measurable hΩ H).aemeasurable,←hMap,
    lintegral_map hJ hX]
  change (∫⁻v,J (X v)∂μ)=_
  have hJXm:Measurable (fun v:ℝ×ℝ=>J (X v)):=hJ.comp hX
  change (∫⁻v,J (X v)∂(volume.withDensity (fun t=>f (w,t))).prod renewalUnitUniform)=_
  rw [lintegral_prod _ hJXm.aemeasurable]
  have hf:Measurable f:=selectionOlderInputDensity_measurable s r κ
  have hft:Measurable (fun t=>f (w,t)):=hf.comp (measurable_const.prodMk measurable_id)
  have hJX:Measurable (fun t:ℝ=>∫⁻u,J (X (t,u))∂renewalUnitUniform):=(hJ.comp hX).lintegral_prod_right'
  rw [lintegral_withDensity_eq_lintegral_mul _ hft hJX]
  apply lintegral_congr
  intro t
  change f (w,t)*(∫⁻u,J (X (t,u))∂renewalUnitUniform)=_
  have hU:Measurable (fun u:ℝ=>J (X (t,u))):=hJXm.comp (measurable_const.prodMk measurable_id)
  rw [←lintegral_const_mul (f (w,t)) hU]
  apply lintegral_congr
  intro u
  have hF:Measurable (fun p:SpatialPath 1=>selectionPhysicalDelayTest Ω H (X (t,u),p)):=
    (selectionPhysicalDelayTest_measurable hΩ H).comp (measurable_const.prodMk measurable_id)
  unfold J
  rw [←lintegral_const_mul (f (w,t)) hF]
  rfl

end Caloric.Actual
