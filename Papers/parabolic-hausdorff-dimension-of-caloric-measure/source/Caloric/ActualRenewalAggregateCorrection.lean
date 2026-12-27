import Caloric.ActualRenewalGlobalOutputPooling

/-! Actual aggregate correction across all child-input labels,
with original full input clocks/time and label retained. The
same positive joint measure receives all zero-preserving input
powers. Its L1 coefficient is the literal Lemma9 coefficient,
without any number-of-labels loss; its full joint domination
is by actual open-tail joint transport pooled over those same
labels, ready for the original Lemma7 Schur bound. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1000000

variable {I Y:Type*}[MeasurableSpace I][Countable I][MeasurableSingletonClass I][MeasurableSpace Y]

def renewalAggregateJointCorrection {n B:ℕ}(a:ℝ≥0)
    (K:I→Kernel (RenewalIncomingParam n) ℝ)(C:Set (Spatial 1))(x₀:I→ℝ)(i:Fin (n+1))
    (L:RenewalFamily (n+1)×RenewalReleaseState→Y):
    Measure (Y×(RenewalIncomingParam n×I)):=
  Measure.sum (fun j=>renewalActualJointCorrection (B:=B) a (K j) C (x₀ j) i L (fun v=>(v,j)))

def renewalAggregateJointLiveTail {n B:ℕ}(a:ℝ≥0)
    (K:I→Kernel (RenewalIncomingParam n) ℝ)(C:Set (Spatial 1))(x₀:I→ℝ)(m:ℕ)
    (L:RenewalFamily (n+1)×RenewalReleaseState→Y):
    Measure (Y×(RenewalIncomingParam n×I)):=
  Measure.sum (fun j=>renewalActualJointLiveTail (B:=B) a (K j) C (x₀ j) m L (fun v=>(v,j)))

theorem renewalAggregateJointCorrection_le {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (K:I→Kernel (RenewalIncomingParam n) ℝ)[∀j,IsMarkovKernel (K j)]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:I→ℝ)(i:Fin (n+1))
    (L:RenewalFamily (n+1)×RenewalReleaseState→Y)(hL:Measurable L):
    renewalAggregateJointCorrection (B:=B) a K C x₀ i L≤
      renewalAggregateJointLiveTail (B:=B) a K C x₀ i.val L:=by
  apply Measure.le_iff.mpr
  intro S hS
  unfold renewalAggregateJointCorrection renewalAggregateJointLiveTail
  rw [Measure.sum_apply _ hS,Measure.sum_apply _ hS]
  exact tsum_le_tsum (fun j=>Measure.le_iff'.mp
    (renewalActualJointCorrection_le_live hB ha (K j) hC (x₀ j) i L _
      hL (measurable_id.prodMk measurable_const)) S)

theorem renewalAggregateJointCorrection_weighted {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (K:I→Kernel (RenewalIncomingParam n) ℝ)[∀j,IsMarkovKernel (K j)]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:I→ℝ)(hx₀:∀j,renewalScalarPoint (x₀ j)∈C)
    (i:Fin (n+1))(hi:i<Fin.last n)
    (L:RenewalFamily (n+1)×RenewalReleaseState→Y)(hL:Measurable L)
    (f:RenewalIncomingParam n×I→ℝ≥0∞)(hf:Measurable f)
    (hOlder:∀ (j:I) (w:RenewalFamily (n+1)) (t:ℝ) (l:Fin (n+1)), l.val<n → renewalActualOpenAt (t/renewalListScale B a l.val) (w l) → f ((w,t),j)=0):
    Measure.map Prod.fst ((renewalAggregateJointCorrection (B:=B) a K C x₀ i L).withDensity (f∘Prod.snd))=
      Measure.sum (fun j=>Measure.map L
        (renewalActualFinalSubmeasure (B:=B) a (K j) C (x₀ j) i (fun v=>f (v,j)))):=by
  unfold renewalAggregateJointCorrection
  rw [withDensity_sum,Measure.map_sum measurable_fst.aemeasurable]
  congr 1
  funext j
  exact renewalActualJointCorrection_weighted hB ha (K j) hC (hx₀ j) i hi L _
    hL (measurable_id.prodMk measurable_const) f hf (hOlder j)

/-- Aggregate exact adapted L1 bound. It is the original finite
correction coefficient times total weighted group input norm;
summation over labels creates no extra cardinal factor. -/
theorem renewalAggregateJointCorrection_L1 {n M:ℕ}(hM:16≤M){a:ℝ≥0}(ha:0<a)
    (K:I→Kernel (RenewalIncomingParam n) ℝ)[∀j,IsMarkovKernel (K j)]
    (hK:∀j,renewalInputLawAdapted (fun l=>renewalListScale (2*M) a l.val)
          (fun l=>renewalListScale_pos (by omega) ha l.val) (K j))
    (hKInd:∀j,renewalNewestIndependent (fun v=>K j v))
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)
    (x₀:I→ℝ)(hx₀:∀j,renewalScalarPoint (x₀ j)∈C)(w₀:RenewalPhase)
    (i:Fin (n+1))(hi:i<Fin.last n)
    (L:RenewalFamily (n+1)×RenewalReleaseState→Y)(hL:Measurable L)
    (f:RenewalIncomingParam n×I→ℝ≥0∞)(hf:Measurable f)
    (hfPast:∀j,renewalInputDensityAdapted (fun l=>renewalListScale (2*M) a l.val)
          (fun l=>renewalListScale_pos (by omega) ha l.val) (fun v=>f (v,j)))
    (hfInd:∀j,renewalNewestIndependent (fun v=>f (v,j)))
    (hOlder:∀ (j:I) (w:RenewalFamily (n+1)) (t:ℝ) (l:Fin (n+1)), l.val<n → renewalActualOpenAt (t/renewalListScale (2*M) a l.val) (w l) → f ((w,t),j)=0):
    ((renewalAggregateJointCorrection (B:=2*M) a K C x₀ i L).withDensity (f∘Prod.snd)) univ≤
      ENNReal.ofReal ((3/(27*65537):ℝ)*(65537*Real.sqrt (((2*M:ℕ):ℝ)⁻¹))^(n-i.val))*
        (∫⁻z,f z∂(renewalParameterLaw n).prod (Measure.count:Measure I)):=by
  have hB:0<2*M:=by omega
  let μ:=renewalParameterLaw n
  letI:SigmaFinite μ:=by unfold μ renewalParameterLaw;infer_instance
  let Q:ℝ≥0∞:=ENNReal.ofReal ((3/(27*65537):ℝ)*(65537*Real.sqrt (((2*M:ℕ):ℝ)⁻¹))^(n-i.val))
  let A:=renewalAggregateJointCorrection (B:=2*M) a K C x₀ i L
  have he:=renewalAggregateJointCorrection_weighted hB ha K hC.isClosed x₀ hx₀ i hi L hL f hf hOlder
  have hMass:=congrArg (fun ν:Measure Y=>ν univ) he
  rw [Measure.map_apply measurable_fst MeasurableSet.univ,preimage_univ,Measure.sum_apply _ MeasurableSet.univ] at hMass
  have hSingle(j:I):
      Measure.map L (renewalActualFinalSubmeasure (B:=2*M) a (K j) C (x₀ j) i (fun v=>f (v,j))) univ≤
        Q*(∫⁻v,f (v,j)∂μ):=by
    let g:RenewalIncomingParam n→ℝ≥0∞:=fun v=>f (v,j)
    have hg:Measurable g:=hf.comp (measurable_id.prodMk measurable_const)
    have hQ:=renewalActualFinalKernel_L1 hM ha (K j) (hK j) (hKInd j) hC hCn (hx₀ j)
      w₀ g hg (hfPast j) (hfInd j) (hOlder j) i hi
    rw [renewalActualFinalKernel_bind hB ha (K j) hC.isClosed (x₀ j) i g hg,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at hQ
    rw [Measure.map_apply hL MeasurableSet.univ,preimage_univ]
    exact hQ
  change (A.withDensity (f∘Prod.snd)) univ≤Q*(∫⁻z,f z∂μ.prod Measure.count)
  rw [hMass]
  apply (tsum_le_tsum hSingle).trans_eq
  rw [ENNReal.tsum_mul_left,lintegral_prod_symm' _ hf,lintegral_count]

/-- Literal actual mixed-source aggregate, with arbitrary common
measurable zero-preserving scalar transform (including both
interpolation powers) and one fixed underlying joint measure.
All actual adapted and older-closed premises are constructed
by the physical mixed source rather than assumed. -/
theorem renewalMixedAggregateCorrection_L1 {n M:ℕ}(hM:16≤M){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)
    (η:Measure (SpaceTime 1))[IsFiniteMeasure η](G:I→Set ℝ)(hG:∀j,MeasurableSet (G j))
    (x₀:I→ℝ)(hx₀:∀j,renewalScalarPoint (x₀ j)∈C)(w₀:RenewalPhase)
    (i:Fin (n+2))(hi:i<Fin.last (n+1))
    (L:RenewalFamily (n+2)×RenewalReleaseState→Y)(hL:Measurable L)
    (F:ℝ≥0∞→ℝ≥0∞)(hF:Measurable F)(hF0:F 0=0):
    let r:Fin (n+2)→ℝ:=fun l=>renewalListScale (2*M) a l.val
    let κ(j:I):=renewalMixedGroupedHitKernel (n:=n) (by omega:0<2*M) ha hC.isClosed 0
      renewalScalarReportCoord η (hG j)
    let K(j:I):=renewalOlderLocationKernel (κ j) (G j) (x₀ j)
    let f:RenewalIncomingParam (n+1)×I→ℝ≥0∞:=fun v=>F (renewalOlderInputDensity r (κ v.2) v.1)
    ((renewalAggregateJointCorrection (B:=2*M) a K C x₀ i L).withDensity (f∘Prod.snd)) univ≤
      ENNReal.ofReal ((3/(27*65537):ℝ)*(65537*Real.sqrt (((2*M:ℕ):ℝ)⁻¹))^(n+1-i.val))*
        (∫⁻z,f z∂(renewalParameterLaw (n+1)).prod (Measure.count:Measure I)):=by
  intro r κ K f
  letI (j:I):IsMarkovKernel (K j):=renewalOlderLocationKernel_markov (κ j) (G j) (hG j) (x₀ j)
  have hf:Measurable f:=by
    apply measurable_from_prod_countable_left
    intro j
    change Measurable (F∘renewalOlderInputDensity r (κ j))
    exact hF.comp (renewalOlderInputDensity_measurable r (κ j))
  have hκ' (j:I):=renewalMixedPrevious_inputs (n:=n) (by omega:0<2*M) ha hC.isClosed
    renewalScalarReportCoord renewalScalarReportCoord_measurable η (hG j) (x₀ j)
  have hK(j:I):renewalInputLawAdapted r
      (fun l=>renewalListScale_pos (by omega:0<2*M) ha l.val) (K j):=(hκ' j).2.2.2.2.2.1
  have hKInd(j:I):renewalNewestIndependent (fun v=>K j v):=(hκ' j).2.2.2.2.2.2
  have hTrans(j:I):=renewalInput_transform r
    (fun l=>renewalListScale_pos (by omega:0<2*M) ha l.val)
    (renewalOlderInputDensity r (κ j))
    (hκ' j).1 (hκ' j).2.1 (hκ' j).2.2.1 (hκ' j).2.2.2.1 F hF hF0
  exact renewalAggregateJointCorrection_L1 hM ha K hK hKInd hC hCn x₀ hx₀ w₀ i hi L hL f hf
    (fun j=>(hTrans j).2.1) (fun j=>(hTrans j).2.2.1) (fun j=>(hTrans j).2.2.2)

end Caloric.Actual
