import Caloric.ActualRenewalLiteralInputs
import Caloric.ActualRenewalFirstRunOpenGate
import Caloric.ActualRenewalStaticFirstStageBudget

/-! Original actual labelled next-stage measure is dominated by
physical first-run plus all earlier terminal corrections,
weighted by precisely the projected OLD canonical child density.
This includes zero old clocks and arbitrary finite independent
entrance. All geometry, positivity and adapted inputs are the
concrete old stage law. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1200000

theorem actualLiteralReport_label_eq {n k:ℕ}(ρ:ℝ)(d:ℝ≥0):
    renewalAnalyticPhysicalReport (n:=n) (k:=k) ρ d=
      (fun v=>(v.1,v.2.1,renewalPhysicalCantorLabel ρ d (renewalScalarReportCoord v.2.2))):=by
  funext v
  unfold renewalAnalyticPhysicalReport renewalPhysicalCantorLabel renewalScalarReportCoord
  rw [renewalScalarPoint_coord_inverse]

theorem actualLiteralStage_full_domination {n k K₀:ℕ}(hK₀:16≤K₀){a:ℝ≥0}(ha:0<a)
    {ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (hd:Real.sqrt (renewalYoungestLength (2*K₀) a n:ℝ)=ρ^(k-1))
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η]
    (hAC:∀ᵐw∂renewalEnvironment n,
      (actualLiteralStageKernel (by omega:0<2*K₀) ha
        (renewalPhysicalCantor_compact hρ.le (by linarith)).isClosed η n w).fst≪(volume:Measure ℝ)):
    let B:=2*K₀
    let hB:0<B:=by omega
    let C:=renewalPhysicalCantor ρ
    let hC:=(renewalPhysicalCantor_compact hρ.le (by linarith:ρ<1)).isClosed
    let I:=Fin k→Bool
    let d:=renewalYoungestLength B a n
    let L:=renewalAnalyticPhysicalReport (n:=n) (k:=k) ρ d
    let K(e:I):=actualLiteralStageLocation (n:=n) hB ha hρ (by linarith) hC η e
    let f:=actualLiteralFullDensity (n:=n) (k:=k) hB ha hρ (by linarith) hC η
    (renewalEnvironment (n+1))⊗ₘactualLocationLabelKernel
        (actualLiteralStageKernel hB ha hC η (n+1)) (renewalPhysicalCantorLabel ρ d)≤
      Measure.map Prod.fst ((renewalAggregateJointFirstRun (B:=B) a K C (renewalLiteralRep ρ) L).withDensity (f∘Prod.snd))+
      Measure.sum (fun i:Fin n=>Measure.map Prod.fst
        ((renewalAggregateJointCorrection (B:=B) a K C (renewalLiteralRep ρ) i.castSucc L).withDensity (f∘Prod.snd))):=by
  intro B hB C hC I d L K f
  have hρ1:ρ<1:=by linarith
  have hK:∀e:I,IsMarkovKernel (K e):=fun e=>inferInstance
  have hComp:IsCompact C:=renewalPhysicalCantor_compact hρ.le hρ1
  have hCn:C.Nonempty:=renewalPhysicalCantor_nonempty ρ
  let G:I→Set ℝ:=renewalLiteralGroup ρ
  let x₀:I→ℝ:=renewalLiteralRep ρ
  have hG:∀e:I,MeasurableSet (G e):=renewalLiteralGroup_measurable hρ hρ1
  have hGC:∀e:I,G e⊆renewalScalarCarrier C:=renewalLiteralGroup_subset ρ
  have hDis:Pairwise (Disjoint on G):=renewalLiteralGroup_disjoint hρ hρ3 hd
  have hCover:renewalScalarCarrier C⊆⋃i,G i:=(renewalLiteralGroup_cover (k:=k) ρ).le
  have hx₀:∀i,x₀ i∈G i:=renewalLiteralRep_mem hρ hρ1
  let label:ℝ→I:=renewalPhysicalCantorLabel ρ d
  have hl:Measurable label:=renewalPhysicalCantorLabel_measurable hρ hρ3 d
  have hL:L=(fun v=>(v.1,v.2.1,label (renewalScalarReportCoord v.2.2))):=actualLiteralReport_label_eq ρ d
  rw [hL]
  cases n with
  | zero =>
      have hAC0:(actualStaticBaseScalar hC η).fst≪(volume:Measure ℝ):=by
        by_contra hNot
        have hFalse:∀ᵐw∂renewalEnvironment 0,False:=hAC.mono (fun w hw=>hNot hw)
        have hZ:renewalEnvironment 0=0:=by simpa using hFalse
        have hM:=congrArg (fun μ:Measure (RenewalFamily 0)=>μ univ) hZ
        simp at hM
      have h:=actualStaticFirst_stage_budget hK₀ ha hComp hCn η G hG hDis hCover hGC x₀ hx₀ hAC0 label hl
      change _≤_+Measure.sum _ 
      have hEmpty:(Measure.sum (fun i:Fin 0=>Measure.map Prod.fst
        ((renewalAggregateJointCorrection (B:=B) a K C x₀ i.castSucc
          (fun v=>(v.1,v.2.1,label (renewalScalarReportCoord v.2.2)))).withDensity (f∘Prod.snd))))=0:=by
        ext S hS
        rw [Measure.sum_apply _ hS]
        simp
      rw [hEmpty,add_zero]
      unfold K f actualLiteralStageLocation actualLiteralFullDensity
      simp_rw [actualLiteralStage_group_zero hB ha hρ hρ1 hC η]
      exact h
  | succ n =>
      have h:=renewalMixed_actual_stage_budget (n:=n) hK₀ ha hComp hCn η G hG hDis hCover hGC x₀ hx₀ hAC label hl
      unfold K f actualLiteralStageLocation actualLiteralFullDensity
      simp_rw [actualLiteralStage_group_succ hB ha hρ hρ1 hC η]
      exact h

/-- FULL original stage measure domination expressed on old-only
input records, as used in actual isolated/TV and correction
interpolation. Neither newborn phase nor any old input pow is
lost from the output law. -/
theorem actualLiteralStage_projected_domination {n k K₀:ℕ}(hK₀:16≤K₀){a:ℝ≥0}(ha:0<a)
    {ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (hd:Real.sqrt (renewalYoungestLength (2*K₀) a n:ℝ)=ρ^(k-1))
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](w₀:RenewalPhase)
    (hAC:∀ᵐw∂renewalEnvironment n,
      (actualLiteralStageKernel (by omega:0<2*K₀) ha
        (renewalPhysicalCantor_compact hρ.le (by linarith)).isClosed η n w).fst≪(volume:Measure ℝ)):
    let B:=2*K₀
    let hB:0<B:=by omega
    let C:=renewalPhysicalCantor ρ
    let hC:=(renewalPhysicalCantor_compact hρ.le (by linarith:ρ<1)).isClosed
    let I:=Fin k→Bool
    let d:=renewalYoungestLength B a n
    let L:=renewalAnalyticPhysicalReport (n:=n) (k:=k) ρ d
    let K(e:I):=actualLiteralStageLocation (n:=n) hB ha hρ (by linarith) hC η e
    let f:=actualLiteralOldDensity (n:=n) (k:=k) hB ha hρ (by linarith) hC η w₀
    let T:=actualJointInputMap (renewalAggregateJointFirstRun (B:=B) a K C (renewalLiteralRep ρ) L) renewalOldInputRecord
    let R(i:Fin n):=actualJointInputMap (renewalAggregateJointCorrection (B:=B) a K C (renewalLiteralRep ρ) i.castSucc L)
      renewalOldInputRecord
    (renewalEnvironment (n+1))⊗ₘactualLocationLabelKernel
        (actualLiteralStageKernel hB ha hC η (n+1)) (renewalPhysicalCantorLabel ρ d)≤
      Measure.map Prod.fst (T.withDensity (f∘Prod.snd))+
      Measure.sum (fun i:Fin n=>Measure.map Prod.fst ((R i).withDensity (f∘Prod.snd))):=by
  intro B hB C hC I d L K f T R
  let F:=actualLiteralFullDensity (n:=n) (k:=k) hB ha hρ (by linarith:ρ<1) hC η
  have hF:Measurable F:=actualLiteralFullDensity_measurable hB ha hρ (by linarith) hC η
  have hInd:∀i:I,renewalNewestIndependent (fun v=>F (v,i)):=actualLiteralFullDensity_ind hB ha hρ (by linarith) hC η
  have hf:Measurable f:=actualLiteralOldDensity_measurable hB ha hρ (by linarith) hC η w₀
  have he:f∘renewalOldInputRecord=F:=funext (renewalDescendedInput_eq w₀ F hInd)
  have h:=actualLiteralStage_full_domination hK₀ ha hρ hρ3 hd η hAC
  have hFirst:Measure.map Prod.fst (T.withDensity (f∘Prod.snd))=
      Measure.map Prod.fst ((renewalAggregateJointFirstRun (B:=B) a K C (renewalLiteralRep ρ) L).withDensity (F∘Prod.snd)):=by
    rw [actualJointInputMap_weighted _ _ renewalOldInputRecord_measurable f hf,←Function.comp_assoc,he]
  have hCorr(i:Fin n):Measure.map Prod.fst ((R i).withDensity (f∘Prod.snd))=
      Measure.map Prod.fst ((renewalAggregateJointCorrection (B:=B) a K C (renewalLiteralRep ρ) i.castSucc L).withDensity (F∘Prod.snd)):=by
    rw [actualJointInputMap_weighted _ _ renewalOldInputRecord_measurable f hf,←Function.comp_assoc,he]
  rw [hFirst]
  simp_rw [hCorr]
  exact h

end Caloric.Actual
