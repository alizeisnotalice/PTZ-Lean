import Caloric.ActualRenewalGroupedContinuationSum

/-! The positive subkernel in the source Proposition 2 is not a
proxy for the terminal chain. On every weighted older-closed
start, terminal corrections with oldest index i<n occur only on
newest-open input. Their full output joint measure is dominated
by the actual unrestricted i,...,n-list output on exactly that
newest-open input. The same (density-independent) positive
kernel can therefore receive both the adapted L1 estimate and
the open-list L^(3/2) estimate. Source-only until kernel. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 900000

theorem renewalFinalList_open_weight {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ){C:Set (Spatial 1)}(hC:IsClosed C)
    {x₀:ℝ}(hx₀:renewalScalarPoint x₀∈C)
    (f:RenewalIncomingParam n→ℝ≥0∞)
    (hOlder:∀w t i,i.val<n→ renewalActualOpenAt (t/renewalListScale B a i.val) (w i)→ f (w,t)=0)
    (i:Fin (n+1))(hi:i<Fin.last n):
    (renewalFinalListFinite (B:=B) a κ C x₀ i).indicator
      (fun v=>f (renewalExperimentParam v))=ᵐ[renewalExperimentLaw n]
    (renewalFinalListFinite (B:=B) a κ C x₀ i).indicator
      (fun v=>renewalNewestOpenInput (B:=B) a f (renewalExperimentParam v)):=by
  let A:=renewalFinalListFinite (B:=B) a κ C x₀ i
  let g:=renewalNewestOpenInput (B:=B) a f
  have hPrefix:∀j:Fin (n+1),∀L:List (Fin (n+1)),∀ᵐv∂renewalExperimentLaw n,
    ({u:RenewalExperiment n|renewalActualChain (B:=B) a κ C x₀ u (Fin.last n::j::L)}).indicator
      (fun v=>f (renewalExperimentParam v)) v=
    ({u:RenewalExperiment n|renewalActualChain (B:=B) a κ C x₀ u (Fin.last n::j::L)}).indicator
      (fun v=>g (renewalExperimentParam v)) v:=fun j L=>
    renewalCorrection_prefix_weight_open hB ha κ hC hx₀ f hOlder j L
  have hAll:∀ᵐv∂renewalExperimentLaw n,∀j:Fin (n+1),∀L:List (Fin (n+1)),
    ({u:RenewalExperiment n|renewalActualChain (B:=B) a κ C x₀ u (Fin.last n::j::L)}).indicator
      (fun v=>f (renewalExperimentParam v)) v=
    ({u:RenewalExperiment n|renewalActualChain (B:=B) a κ C x₀ u (Fin.last n::j::L)}).indicator
      (fun v=>g (renewalExperimentParam v)) v:=
    ae_all_iff.mpr (fun j=>ae_all_iff.mpr (hPrefix j))
  filter_upwards [hAll] with v hv
  change A.indicator (fun v=>f (renewalExperimentParam v)) v=
    A.indicator (fun v=>g (renewalExperimentParam v)) v
  by_cases hA:v∈A
  · rw [indicator_of_mem hA,indicator_of_mem hA]
    obtain ⟨⟨L,hChain,hLast⟩,hTerminal⟩:=hA.1
    cases L with
    | nil=>
      have he:Fin.last n=i:=by simpa using hLast
      exact (hi.ne he.symm).elim
    | cons j L=>
      have hMem:v∈{u:RenewalExperiment n|renewalActualChain (B:=B) a κ C x₀ u
          (Fin.last n::j::L)}:=hChain
      have h:=hv j L
      rwa [indicator_of_mem hMem,indicator_of_mem hMem] at h
  · rw [indicator_of_notMem hA,indicator_of_notMem hA]

theorem renewalActualFinalSubmeasure_open {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsClosed C){x₀:ℝ}(hx₀:renewalScalarPoint x₀∈C)
    (f:RenewalIncomingParam n→ℝ≥0∞)
    (hOlder:∀w t i,i.val<n→ renewalActualOpenAt (t/renewalListScale B a i.val) (w i)→ f (w,t)=0)
    (i:Fin (n+1))(hi:i<Fin.last n):
    renewalActualFinalSubmeasure (B:=B) a κ C x₀ i f=
      renewalActualFinalSubmeasure (B:=B) a κ C x₀ i (renewalNewestOpenInput (B:=B) a f):=by
  let A:=renewalFinalListFinite (B:=B) a κ C x₀ i
  let g:=renewalNewestOpenInput (B:=B) a f
  let F:=renewalExperimentRecord B a κ C x₀ 0
  let ν:=renewalExperimentLaw n
  have hA:=renewalFinalListFinite_measurable hB ha κ hC x₀ i
  have he:=renewalFinalList_open_weight hB ha κ hC hx₀ f hOlder i hi
  change Measure.map F ((ν.withDensity (fun v=>f (renewalExperimentParam v))).restrict A)=
    Measure.map F ((ν.withDensity (fun v=>g (renewalExperimentParam v))).restrict A)
  congr 1
  ext E hE
  rw [Measure.restrict_apply hE,Measure.restrict_apply hE,withDensity_apply _ (hE.inter hA),
    withDensity_apply _ (hE.inter hA),←lintegral_indicator (hE.inter hA),←lintegral_indicator (hE.inter hA)]
  apply lintegral_congr_ae
  filter_upwards [he] with v hv
  by_cases h:v∈E∩A
  · rw [indicator_of_mem h,indicator_of_mem h]
    rwa [indicator_of_mem h.2,indicator_of_mem h.2] at hv
  · rw [indicator_of_notMem h,indicator_of_notMem h]

/-- Actual finite live list event. The newest-only gate is part of
the original analytic Lemma7 transport, rather than a new
independence hypothesis. -/
def renewalExperimentLiveTail {n:ℕ}(B:ℕ)(a:ℝ≥0)
    (κ:Kernel (RenewalIncomingParam n) ℝ)(C:Set (Spatial 1))(x₀:ℝ)(m:ℕ):
    Set (RenewalExperiment n):=
  {v|renewalActualOpenAt (v.2.1/renewalListScale B a n) (v.1 (Fin.last n))∧
     renewalExperimentElapsed B a κ C x₀ m v≠⊤}

theorem renewalExperimentLiveTail_measurable {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsClosed C)(x₀:ℝ)(m:ℕ):
    MeasurableSet (renewalExperimentLiveTail B a κ C x₀ m):=by
  let H:RenewalExperiment n→ℝ×RenewalPhase:=fun v=>
    (v.2.1/renewalListScale B a n,v.1 (Fin.last n))
  have hH:Measurable H:=(measurable_snd.fst.div_const _).prodMk
    ((measurable_pi_apply _).comp measurable_fst)
  exact (hH renewalActualOpenAt_joint_measurable).inter
    (measurableSet_eq_fun (renewalExperimentElapsed_measurable hB ha κ hC x₀ m)
      measurable_const).compl

def renewalActualLiveTailSubmeasure {n B:ℕ}(a:ℝ≥0)
    (κ:Kernel (RenewalIncomingParam n) ℝ)(C:Set (Spatial 1))(x₀:ℝ)(m:ℕ)
    (f:RenewalIncomingParam n→ℝ≥0∞):Measure (RenewalFamily (n+1)×RenewalReleaseState):=
  Measure.map (renewalExperimentRecord B a κ C x₀ m)
    ((renewalWeightedExperiment f).restrict (renewalExperimentLiveTail B a κ C x₀ m))

/-- Domination by the actual finite *open* tail, not the larger
unrestricted output containing a possibly singular immediate
component. This is an exact measure inequality before taking a
time marginal or any Borel group labels. -/
theorem renewalActualFinalSubmeasure_le_live_tail {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (κ:Kernel (RenewalIncomingParam n) ℝ)[IsMarkovKernel κ]
    {C:Set (Spatial 1)}(hC:IsClosed C){x₀:ℝ}(hx₀:renewalScalarPoint x₀∈C)
    (f:RenewalIncomingParam n→ℝ≥0∞)
    (hOlder:∀w t i,i.val<n→ renewalActualOpenAt (t/renewalListScale B a i.val) (w i)→ f (w,t)=0)
    (i:Fin (n+1))(hi:i<Fin.last n):
    renewalActualFinalSubmeasure (B:=B) a κ C x₀ i f≤
      renewalActualLiveTailSubmeasure (B:=B) a κ C x₀ i.val f:=by
  let A:=renewalFinalListFinite (B:=B) a κ C x₀ i
  let g:=renewalNewestOpenInput (B:=B) a f
  let U:=renewalExperimentLiveTail B a κ C x₀ i.val
  let F:=renewalExperimentRecord B a κ C x₀ 0
  let G:=renewalExperimentRecord B a κ C x₀ i.val
  let ν:=renewalExperimentLaw n
  have hA:=renewalFinalListFinite_measurable hB ha κ hC x₀ i
  have hU:=renewalExperimentLiveTail_measurable hB ha κ hC x₀ i.val
  have hG:=renewalExperimentRecord_measurable hB ha κ hC x₀ i.val
  have hEq:F=ᵐ[((renewalWeightedExperiment g).restrict A)]G:=
    (ae_restrict_mem hA).mono (fun v hv=>renewalFinalList_record_eq hB ha κ hC x₀ i v hv.1 hv.2)
  rw [renewalActualFinalSubmeasure_open hB ha κ hC hx₀ f hOlder i hi]
  change Measure.map F (((ν.withDensity (fun v=>g (renewalExperimentParam v))).restrict A))≤
    Measure.map G (((ν.withDensity (fun v=>f (renewalExperimentParam v))).restrict U))
  change F=ᵐ[(ν.withDensity (fun v=>g (renewalExperimentParam v))).restrict A]G at hEq
  rw [Measure.map_congr hEq]
  apply Measure.map_mono _ hG
  apply Measure.le_iff.mpr
  intro E hE
  rw [Measure.restrict_apply hE,Measure.restrict_apply hE,
    withDensity_apply _ (hE.inter hA),withDensity_apply _ (hE.inter hU),
    ←lintegral_indicator (hE.inter hA),←lintegral_indicator (hE.inter hU)]
  apply lintegral_mono
  intro v
  by_cases hv:v∈E∩A
  · rw [indicator_of_mem hv]
    by_cases hO:renewalActualOpenAt (v.2.1/renewalListScale B a n) (v.1 (Fin.last n))
    · have hMem:v∈E∩U:=⟨hv.1,hO,hv.2.2⟩
      rw [indicator_of_mem hMem]
      change renewalNewestOpenInput (B:=B) a f (renewalExperimentParam v)≤f (renewalExperimentParam v)
      unfold renewalNewestOpenInput
      rw [indicator_of_mem (show renewalExperimentParam v∈
          {q:RenewalIncomingParam n|renewalActualOpenAt (q.2/renewalListScale B a n)
            (q.1 (Fin.last n))} from hO)]
    · rw [show g (renewalExperimentParam v)=0 from renewalNewestOpenInput_zero_if_closed a f _ _ hO]
      exact bot_le
  · rw [indicator_of_notMem hv]
    exact bot_le

end Caloric.Actual
