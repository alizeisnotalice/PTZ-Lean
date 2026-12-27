import Caloric.ActualRenewalIsolatedJoint
import Caloric.ActualWeightedRecordTest
import Caloric.ActualRenewalSiblingRecords
import Caloric.ActualRenewalIsolatedPhysicalTests

/-! Actual recorded isolated output: eliminate the genuinely
irrelevant uniform location sample and rearrange the true old
input into parent/phase/time/bit coordinates. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1100000

abbrev RenewalSiblingOldPhase (n k:ℕ):=(RenewalOldInput n×(Fin (k+1)→Bool))×RenewalPhase

def renewalIsolatedSimpleKernel {n k:ℕ}(d:ℝ≥0)(ρ:ℝ):
    Kernel (RenewalSiblingOldPhase n k) (ℝ×(Fin (k+1)→Bool)):=
  (actualNormalizedIsolatedOutput ρ).comap
    (fun z=>((z.1.2,(z.1.1.2/(d:ℝ),0)),z.2))
    ((measurable_fst.snd.prodMk ((measurable_fst.fst.snd.div_const _).prodMk measurable_const)).prodMk measurable_snd)

instance {n k:ℕ}(d:ℝ≥0)(ρ:ℝ):IsFiniteKernel (renewalIsolatedSimpleKernel (n:=n) (k:=k) d ρ):=by
  unfold renewalIsolatedSimpleKernel
  infer_instance

def renewalIsolatedSimpleReport {n k:ℕ}(d:ℝ≥0)
    (z:RenewalSiblingOldPhase n k×(ℝ×(Fin (k+1)→Bool))):
    RenewalFamily (n+1)×(ℝ×(Fin (k+1)→Bool)):=
  ((renewalRestoreInput z.1).1.1,(d:ℝ)*z.2.1,z.2.2)

theorem renewalIsolatedSimpleReport_measurable {n k:ℕ}(d:ℝ≥0):
    Measurable (renewalIsolatedSimpleReport (n:=n) (k:=k) d):=
  ((renewalRestoreInput_measurable.comp measurable_fst).fst.fst).prodMk
    ((measurable_const.mul measurable_snd.fst).prodMk measurable_snd.snd)

theorem renewalComparisonIsolatedKernel_simple {n k:ℕ}(d:ℝ≥0){ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:(Fin (k+1)→Bool)→ℝ)(w₀:RenewalPhase)
    (v:RenewalComparisonSample n k):
    renewalComparisonIsolatedKernel d (ρ:=ρ) K hC x₀ w₀ v=
      renewalIsolatedSimpleKernel d ρ (v.1.1,v.2):=by
  unfold renewalComparisonIsolatedKernel renewalIsolatedSimpleKernel
  rw [Kernel.comap_apply,Kernel.comap_apply]
  change actualNormalizedIsolatedOutput ρ ((v.1.1.2,(v.1.1.1.2/(d:ℝ),_)),v.2)=
    actualNormalizedIsolatedOutput ρ ((v.1.1.2,(v.1.1.1.2/(d:ℝ),0)),v.2)
  unfold actualNormalizedIsolatedOutput
  rw [renewalLabelAcceptedOutputKernel_apply _ _ _ _ _ (actualSpatialLabel_measurable hρ hρ3),
    renewalLabelAcceptedOutputKernel_apply _ _ _ _ _ (actualSpatialLabel_measurable hρ hρ3)]
  rfl

def renewalIsolatedSimpleTest {n k:ℕ}(d:ℝ≥0)(ρ:ℝ)
    (f:RenewalOldInput n×(Fin (k+1)→Bool)→ℝ≥0∞)
    (H:RenewalFamily (n+1)×(ℝ×(Fin (k+1)→Bool))→ℝ≥0∞)
    (v:RenewalSiblingOldPhase n k):ℝ≥0∞:=
  f v.1*(∫⁻y,H (renewalIsolatedSimpleReport d (v,y))∂renewalIsolatedSimpleKernel d ρ v)

theorem renewalIsolatedSimpleTest_measurable {n k:ℕ}(d:ℝ≥0)(ρ:ℝ)
    {f:RenewalOldInput n×(Fin (k+1)→Bool)→ℝ≥0∞}(hf:Measurable f)
    {H:RenewalFamily (n+1)×(ℝ×(Fin (k+1)→Bool))→ℝ≥0∞}(hH:Measurable H):
    Measurable (renewalIsolatedSimpleTest d ρ f H):=
  (hf.comp measurable_fst).mul
    ((hH.comp (renewalIsolatedSimpleReport_measurable d)).lintegral_kernel_prod_right')

theorem renewalIsolatedWeighted_simple_test {n k:ℕ}(d:ℝ≥0){ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (K:(Fin (k+1)→Bool)→Kernel (RenewalIncomingParam n) ℝ)[∀i,IsMarkovKernel (K i)]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:(Fin (k+1)→Bool)→ℝ)(w₀:RenewalPhase)
    (f:RenewalOldInput n×(Fin (k+1)→Bool)→ℝ≥0∞)(hf:Measurable f)
    (H:RenewalFamily (n+1)×(ℝ×(Fin (k+1)→Bool))→ℝ≥0∞)(hH:Measurable H):
    (∫⁻v,H v∂Measure.map Prod.fst ((renewalComparisonIsolatedJoint d ρ K hC x₀ w₀).withDensity (f∘Prod.snd)))=
      ∫⁻z,renewalIsolatedSimpleTest d ρ f H z
        ∂((renewalOldParameterLaw n).prod (Measure.count:Measure (Fin (k+1)→Bool))).prod renewalClockMeasure:=by
  unfold renewalComparisonIsolatedJoint
  rw [actualWeightedRecordTest _ _ _ _ (renewalComparisonOutRecord_measurable d)
    renewalComparisonInRecord_measurable f hf H hH]
  let F:=renewalIsolatedSimpleTest d ρ f H
  have hF:Measurable F:=renewalIsolatedSimpleTest_measurable d ρ hf hH
  have he:(fun v:RenewalComparisonSample n k=>f (renewalComparisonInRecord v)*
      (∫⁻y,H (renewalComparisonOutRecord d (v,y))∂renewalComparisonIsolatedKernel d (ρ:=ρ) K hC x₀ w₀ v))=
      fun v=>F (v.1.1,v.2):=by
    funext v
    rw [renewalComparisonIsolatedKernel_simple d hρ hρ3 K hC x₀ w₀]
    rfl
  rw [he]
  let μ:Measure (RenewalOldInput n×(Fin (k+1)→Bool)):=(renewalOldParameterLaw n).prod Measure.count
  let τ:=renewalClockMeasure
  let U:=renewalUnitUniform
  let P:(((RenewalOldInput n×(Fin (k+1)→Bool))×RenewalPhase)×ℝ)→ℝ≥0∞:=F∘Prod.fst
  have hP:Measurable P:=hF.comp measurable_fst
  have hE:=actualSwapMiddle_preserving μ U τ
  change (∫⁻v,P ((v.1.1,v.2),v.1.2)∂(μ.prod U).prod τ)=_
  calc
    _=∫⁻v,P v∂(μ.prod τ).prod U:=by
      rw [←hE.map_eq,lintegral_map hP hE.measurable]
    _=_:=by
      rw [lintegral_prod _ hP.aemeasurable]
      simp only [P,Function.comp_apply,lintegral_const,measure_univ,mul_one] <;> rfl

theorem renewalIsolatedSimpleTest_sibling {n k:ℕ}{d:ℝ≥0}(hd:0<d){ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (hD:√(d:ℝ)=ρ^k)
    (f:RenewalOldInput n×(Fin (k+1)→Bool)→ℝ≥0∞)
    (H:RenewalFamily (n+1)×(ℝ×(Fin (k+1)→Bool))→ℝ≥0∞)(hH:Measurable H)
    (z:RenewalSiblingFamily n k×RenewalPhase)(t:ℝ)(b:Bool):
    renewalIsolatedSimpleTest d ρ f H (((z.1.1,t),actualCantorChild z.1.2 b),z.2)=
      renewalSiblingInput f b (z.1,t)*
       ((∫⁻v,physicalSiblingTest d (actualCantorSiblingCenter ρ z.1.2) false
            (fun s=>H (renewalSiblingOutput z s false)) v
            ∂physicalSiblingStateKernel hd (actualCantorSiblingCenter ρ z.1.2) z.2 b t)+
        ∫⁻v,physicalSiblingTest d (actualCantorSiblingCenter ρ z.1.2) true
            (fun s=>H (renewalSiblingOutput z s true)) v
            ∂physicalSiblingStateKernel hd (actualCantorSiblingCenter ρ z.1.2) z.2 b t):=by
  let e:=actualCantorChild z.1.2 b
  let Q:ℝ×(Fin (k+1)→Bool)→ℝ≥0∞:=fun y=>H (renewalInsertClock (Fin.last n) z.1.1 z.2,y)
  have hQ:Measurable Q:=hH.comp (measurable_const.prodMk measurable_id)
  have ht:=actualNormalizedIsolatedOutput_physical_test hρ hρ3 hd hD e t 0 z.2 Q hQ
  have hB: e (Fin.last k)=b:=congrArg Prod.snd ((actualBinaryWordSplit k).apply_symm_apply (z.1.2,b))
  have hP:actualWordParent e=z.1.2:=congrArg Prod.fst ((actualBinaryWordSplit k).apply_symm_apply (z.1.2,b))
  change f ((z.1.1,t),e)*
    (∫⁻y,Q ((d:ℝ)*y.1,y.2)∂actualNormalizedIsolatedOutput ρ ((e,(t/(d:ℝ),0)),z.2))=_
  rw [ht,hB,hP] <;> rfl

end Caloric.Actual
