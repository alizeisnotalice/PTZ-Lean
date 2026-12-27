import Caloric.ActualSelectionTailVisit
import Caloric.ActualRenewalGroupedContinuationSum
import Caloric.ActualRenewalSampledContinuation
import Caloric.ActualRenewalLiteralStages

/-! Arbitrary old prefix projection of the actual causal conditional law.
All fresh levels at or above s are ignored by the input; the old law is
identified with the actual physical mixed hit law under η. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical BigOperators
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1200000

def selectionOldIndex {n : ℕ} (s : Fin (n+1)) (j : Fin s.val) : Fin (n+1) :=
  ⟨j.val,j.isLt.trans s.isLt⟩

def selectionForgetTail {n : ℕ} (s : Fin (n+1)) (w : RenewalFamily (n+1)) : RenewalFamily s.val :=
  fun j => w (selectionOldIndex s j)

theorem selectionForgetTail_measurable {n : ℕ} (s : Fin (n+1)) :
    Measurable (selectionForgetTail s) :=
  measurable_pi_iff.mpr (fun j=>measurable_pi_apply (selectionOldIndex s j))

theorem selectionForgetTail_commonPast {n:ℕ}(s:Fin (n+1))(r:Fin (n+1)→ℝ)(hr:∀j,0<r j)(t:ℝ):
    Measurable[renewalFamilyFiltration r hr t,
      renewalFamilyFiltration (fun j:Fin s.val=>r (selectionOldIndex s j)) (fun j=>hr (selectionOldIndex s j)) t]
      (selectionForgetTail s):=by
  change Measurable[renewalFamilyFiltration r hr t,
    MeasurableSpace.comap (renewalFamilyHistory (fun j:Fin s.val=>r (selectionOldIndex s j)) t) inferInstance]
    (selectionForgetTail s)
  apply measurable_comap_iff.mpr
  let F:RenewalFamilyPast (n+1)→ RenewalFamilyPast s.val:=fun h j=>h (selectionOldIndex s j)
  have hF:Measurable F:=measurable_pi_iff.mpr (fun j=>measurable_pi_apply (selectionOldIndex s j))
  have hHist:Measurable[renewalFamilyFiltration r hr t] (renewalFamilyHistory r t):=
    measurable_iff_comap_le.mpr le_rfl
  exact hF.comp hHist

def selectionOlderAllClosed {n:ℕ}(s:Fin (n+1))(r:Fin (n+1)→ℝ)(v:RenewalIncomingParam n):Prop:=
  ∀j:Fin s.val,¬renewalActualOpenAt (v.2/r (selectionOldIndex s j)) (v.1 (selectionOldIndex s j))

theorem selectionOlderAllClosed_measurable {n:ℕ}(s:Fin (n+1))(r:Fin (n+1)→ℝ):
    MeasurableSet {v:RenewalIncomingParam n|selectionOlderAllClosed s r v}:=by
  have h:{v:RenewalIncomingParam n|selectionOlderAllClosed s r v}=
    ⋂j:Fin s.val,{v|¬renewalActualOpenAt (v.2/r (selectionOldIndex s j)) (v.1 (selectionOldIndex s j))}:=by
      ext v;simp [selectionOlderAllClosed]
  rw [h]
  apply MeasurableSet.iInter
  intro j
  let F:RenewalIncomingParam n→ℝ×RenewalPhase:=fun v=>
    (v.2/r (selectionOldIndex s j),v.1 (selectionOldIndex s j))
  have hF:Measurable F:=(measurable_snd.div_const (r (selectionOldIndex s j))).prodMk
    ((measurable_pi_apply (selectionOldIndex s j)).comp measurable_fst)
  exact (hF renewalActualOpenAt_joint_measurable).compl

theorem selectionOlderAllClosed_past {n:ℕ}(s:Fin (n+1))(r:Fin (n+1)→ℝ)(hr:∀j,0<r j)(t:ℝ):
    MeasurableSet[renewalFamilyFiltration r hr t]
      {w|selectionOlderAllClosed s r (w,t)}:=by
  let H:=renewalFamilyHistory r t
  have hH:Measurable[renewalFamilyFiltration r hr t] H:=measurable_iff_comap_le.mpr le_rfl
  have he:{w:RenewalFamily (n+1)|selectionOlderAllClosed s r (w,t)}=
    ⋂j:Fin s.val,{w|¬(0<(H w (selectionOldIndex s j)).2∧(H w (selectionOldIndex s j)).2<1)}:=by
      ext w;simp only [selectionOlderAllClosed,mem_setOf_eq,mem_iInter]
      exact forall_congr' (fun j:Fin s.val=>
        not_congr (renewalActualOpenAt_age (t/r (selectionOldIndex s j)) (w (selectionOldIndex s j))))
  rw [he]
  apply MeasurableSet.iInter
  intro j
  have hA:Measurable[renewalFamilyFiltration r hr t] (fun w=>(H w (selectionOldIndex s j)).2):=
    measurable_snd.comp ((measurable_pi_apply (selectionOldIndex s j)).comp hH)
  change MeasurableSet[renewalFamilyFiltration r hr t]
    ({w|0<(H w (selectionOldIndex s j)).2}∩{w|(H w (selectionOldIndex s j)).2<1})ᶜ
  exact ((measurableSet_lt (measurable_const : Measurable[renewalFamilyFiltration r hr t]
    (fun _:RenewalFamily (n+1)=>(0:ℝ))) hA).inter
    (measurableSet_lt hA (measurable_const : Measurable[renewalFamilyFiltration r hr t]
    (fun _:RenewalFamily (n+1)=>(1:ℝ))))).compl

def selectionOlderInputDensity {n:ℕ}(s:Fin (n+1))(r:Fin (n+1)→ℝ)
    (κ:Kernel (RenewalFamily s.val) (ℝ×ℝ))(v:RenewalIncomingParam n):ℝ≥0∞:=
  {v|selectionOlderAllClosed s r v}.indicator
    (fun v=>renewalLeftDensity (κ.fst (selectionForgetTail s v.1)) v.2) v

theorem selectionOlderInputDensity_measurable {n:ℕ}(s:Fin (n+1))(r:Fin (n+1)→ℝ)
    (κ:Kernel (RenewalFamily s.val) (ℝ×ℝ))[IsFiniteKernel κ]:
    Measurable (selectionOlderInputDensity s r κ):=
  ((renewalKernel_leftDensity_measurable κ.fst).comp
    (((selectionForgetTail_measurable s).comp measurable_fst).prodMk measurable_snd)).indicator
      (selectionOlderAllClosed_measurable s r)

theorem selectionOlderInputDensity_adapted {n:ℕ}(s:Fin (n+1))(r:Fin (n+1)→ℝ)(hr:∀j,0<r j)
    (κ:Kernel (RenewalFamily s.val) (ℝ×ℝ))[IsFiniteKernel κ]
    (hT:∀t,Measurable[renewalFamilyFiltration (fun j:Fin s.val=>r (selectionOldIndex s j))
      (fun j=>hr (selectionOldIndex s j)) t] (fun w=>κ.fst w (Iic t))):
    renewalInputDensityAdapted r hr (selectionOlderInputDensity s r κ):=by
  intro t
  let A:Set (RenewalFamily (n+1)):={w|selectionOlderAllClosed s r (w,t)}
  have hA:=selectionOlderAllClosed_past s r hr t
  have h:=adaptedKernel_leftDensity (renewalFamilyFiltration (fun j:Fin s.val=>r (selectionOldIndex s j))
    (fun j=>hr (selectionOldIndex s j))) κ.fst hT t
  change Measurable[renewalFamilyFiltration r hr t]
    (A.indicator (fun w=>renewalLeftDensity (κ.fst (selectionForgetTail s w)) t))
  exact (h.comp (selectionForgetTail_commonPast s r hr t)).indicator hA

theorem selectionOlderInputDensity_closed {n:ℕ}(s:Fin (n+1))(r:Fin (n+1)→ℝ)
    (κ:Kernel (RenewalFamily s.val) (ℝ×ℝ))(w:RenewalFamily (n+1))(t:ℝ)
    (i:Fin (n+1))(hi:i.val<s.val)
    (ho:renewalActualOpenAt (t/r i) (w i)):
    selectionOlderInputDensity s r κ (w,t)=0:=by
  let j:Fin s.val:=⟨i.val,hi⟩
  have he:(selectionOldIndex s j)=i:=Fin.ext rfl
  unfold selectionOlderInputDensity
  refine indicator_of_notMem (show (w,t)∉{v|selectionOlderAllClosed s r v} from ?_) _
  intro h
  exact (h j) (by simpa only [he] using ho)

def selectionOlderLocationKernel {n:ℕ}(s:Fin (n+1))(κ:Kernel (RenewalFamily s.val) (ℝ×ℝ))[IsFiniteKernel κ]
    (G:Set ℝ)(x₀:ℝ):Kernel (RenewalIncomingParam n) ℝ:=
  (renewalGroupLocation κ G x₀).comap
    (fun v=>(selectionForgetTail s v.1,v.2))
    (((selectionForgetTail_measurable s).comp measurable_fst).prodMk measurable_snd)

theorem selectionOlderLocationKernel_markov {n:ℕ}(s:Fin (n+1))(κ:Kernel (RenewalFamily s.val) (ℝ×ℝ))[IsFiniteKernel κ]
    (G:Set ℝ)(hG:MeasurableSet G)(x₀:ℝ):
    IsMarkovKernel (selectionOlderLocationKernel s κ G x₀):=by
  letI:=renewalGroupLocation_markov κ G hG x₀
  unfold selectionOlderLocationKernel
  infer_instance

theorem selectionOlderLocationKernel_adapted {n:ℕ}(s:Fin (n+1))(r:Fin (n+1)→ℝ)(hr:∀j,0<r j)
    (κ:Kernel (RenewalFamily s.val) (ℝ×ℝ))[IsFiniteKernel κ]
    {G:Set ℝ}(hG:MeasurableSet G)(x₀:ℝ)
    (hT:∀t,Measurable[renewalFamilyFiltration (fun j:Fin s.val=>r (selectionOldIndex s j))
      (fun j=>hr (selectionOldIndex s j)) t] (fun w=>κ.fst w (Iic t)))
    (hQ:∀q:ℚ,∀t,Measurable[renewalFamilyFiltration (fun j:Fin s.val=>r (selectionOldIndex s j))
      (fun j=>hr (selectionOldIndex s j)) t] (fun w=>renewalLocationRestricted κ q w (Iic t))):
    renewalInputLawAdapted r hr (selectionOlderLocationKernel s κ G x₀):=by
  intro t
  unfold selectionOlderLocationKernel
  simp_rw [Kernel.comap_apply]
  exact (adaptedGroupLocation_past (renewalFamilyFiltration (fun j:Fin s.val=>r (selectionOldIndex s j))
    (fun j=>hr (selectionOldIndex s j))) κ hG x₀ hT hQ t).comp (selectionForgetTail_commonPast s r hr t)

theorem selectionOlderInputDensity_law {n:ℕ}(s:Fin (n+1))(r:Fin (n+1)→ℝ)
    (κ:Kernel (RenewalFamily s.val) (ℝ×ℝ))[IsFiniteKernel κ](w:RenewalFamily (n+1))
    (hν:(κ (selectionForgetTail s w)).fst≪(volume:Measure ℝ))
    (hSupp:∀ᵐt∂(κ (selectionForgetTail s w)).fst,selectionOlderAllClosed s r (w,t)):
    volume.withDensity (fun t=>selectionOlderInputDensity s r κ (w,t))=
      (κ (selectionForgetTail s w)).fst:=by
  let ν:Measure ℝ:=(κ (selectionForgetTail s w)).fst
  let A:Set ℝ:={t|selectionOlderAllClosed s r (w,t)}
  have hA:MeasurableSet A:=(measurable_const.prodMk measurable_id) (selectionOlderAllClosed_measurable s r)
  have hFull:(volume:Measure ℝ).withDensity (renewalLeftDensity ν)=ν:=by
    rw [withDensity_congr_ae (renewalLeftDensity_ae_rnDeriv ν hν),
      Measure.withDensity_rnDeriv_eq _ _ hν]
  change volume.withDensity (A.indicator (renewalLeftDensity ν))=ν
  rw [withDensity_indicator hA,←restrict_withDensity hA,hFull,
    Measure.restrict_eq_self_of_ae_mem hSupp]

theorem selectionOlderInput_joint_law {n:ℕ}(s:Fin (n+1))(r:Fin (n+1)→ℝ)
    (κ:Kernel (RenewalFamily s.val) (ℝ×ℝ))[IsFiniteKernel κ](w:RenewalFamily (n+1))
    (hν:(κ (selectionForgetTail s w)).fst≪(volume:Measure ℝ))
    (hSupp:∀ᵐt∂(κ (selectionForgetTail s w)).fst,selectionOlderAllClosed s r (w,t))
    {G:Set ℝ}(hG:MeasurableSet G){x₀:ℝ}(hx₀:x₀∈G)
    (hκ:κ (selectionForgetTail s w) (univ×ˢ Gᶜ)=0):
    letI:IsMarkovKernel (selectionOlderLocationKernel s κ G x₀):=
      selectionOlderLocationKernel_markov s κ G hG x₀
    Measure.map (fun v:ℝ×ℝ=>(v.1,renewalKernelGroupQuantile
        (selectionOlderLocationKernel s κ G x₀) G x₀ ((w,v.1),v.2)))
      ((volume.withDensity (fun t=>selectionOlderInputDensity s r κ (w,t))).prod renewalUnitUniform)=
      κ (selectionForgetTail s w):=by
  letI:IsMarkovKernel (selectionOlderLocationKernel s κ G x₀):=
    selectionOlderLocationKernel_markov s κ G hG x₀
  letI:IsMarkovKernel (renewalGroupLocation κ G x₀):=renewalGroupLocation_markov κ G hG x₀
  let g:=selectionForgetTail s w
  let K:=selectionOlderLocationKernel s κ G x₀
  let Q:ℝ×ℝ→ℝ×ℝ:=fun v=>(v.1,renewalKernelGroupQuantile K G x₀ ((w,v.1),v.2))
  have hQ:Measurable Q:=measurable_fst.prodMk
    ((renewalKernelGroupQuantile_measurable K hG x₀).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  have hEq:∀t,K (w,t)=renewalGroupLocation κ G x₀ (g,t):=by
    intro t;simp [K,g,selectionOlderLocationKernel,Kernel.comap_apply]
  have hS:∀t,K (w,t) Gᶜ=0:=by
    intro t
    rw [hEq,measure_compl hG (by finiteness),renewalGroupLocation_support κ hG hx₀,
      measure_univ,tsub_self]
  have hTime:=selectionOlderInputDensity_law s r κ w hν hSupp
  change Measure.map Q ((volume.withDensity (fun t=>selectionOlderInputDensity s r κ (w,t))).prod
    renewalUnitUniform)=κ g
  rw [hTime]
  refine Eq.trans ?_ (renewalGroupLocation_disintegrates_at κ g hν hG x₀ hκ)
  ext A hA
  rw [Measure.map_apply hQ hA,Measure.prod_apply (hQ hA),Kernel.compProd_apply hA,
    renewalTimeMarginal_apply]
  apply lintegral_congr
  intro t
  let Y:ℝ→ℝ:=fun u=>renewalKernelGroupQuantile K G x₀ ((w,t),u)
  have hY:Measurable Y:=(renewalKernelGroupQuantile_measurable K hG x₀).comp
    (measurable_const.prodMk measurable_id)
  have hB:MeasurableSet (Prod.mk t ⁻¹' A):=(measurable_const.prodMk measurable_id) hA
  have H:=congrArg (fun ν:Measure ℝ=>ν (Prod.mk t ⁻¹' A))
    (renewalKernelGroupQuantile_law K hG x₀ (w,t) (hS t))
  rw [Measure.map_apply hY hB,hEq] at H
  exact H

/-- Original old positive-stage conditional law in an arbitrary larger
finite environment (old index j+1; all fresh levels j+1,...,n omitted).
This is the actual observed hit under η, not an input axiom. -/
theorem selectionMixedPrevious_inputs {n j B : ℕ} (hs : j+1 < n+1)
    (hB : 0 < B) {a : ℝ≥0} (ha : 0 < a) {C : Set (Spatial 1)} (hC : IsClosed C)
    (L : Spatial 1 → ℝ) (hL : Measurable L) (η : Measure (SpaceTime 1)) [IsFiniteMeasure η]
    {G : Set ℝ} (hG : MeasurableSet G) (x₀ : ℝ) :
    let s : Fin (n+1) := ⟨j+1,hs⟩
    let r : Fin (n+1) → ℝ := fun i=>renewalListScale B a i.val
    let hr : ∀i,0<r i := fun i=>renewalListScale_pos hB ha i.val
    let κ := renewalMixedGroupedHitKernel (n:=j) hB ha hC 0 L η hG
    let f := selectionOlderInputDensity s r κ
    let K := selectionOlderLocationKernel s κ G x₀
    Measurable f ∧ renewalInputDensityAdapted r hr f ∧
    (∀w t i, i.val < s.val → renewalActualOpenAt (t/r i) (w i) → f (w,t)=0) ∧
    IsMarkovKernel K ∧ renewalInputLawAdapted r hr K := by
  intro s r hr κ f K
  have hCDF := renewalMixedGroupedHitKernel_CDF_past (n:=j) hB ha hC 0 L hL η hG
  exact ⟨selectionOlderInputDensity_measurable s r κ,
    selectionOlderInputDensity_adapted s r hr κ hCDF.1,
    selectionOlderInputDensity_closed s r κ,
    selectionOlderLocationKernel_markov s κ G hG x₀,
    selectionOlderLocationKernel_adapted s r hr κ hG x₀ hCDF.1 hCDF.2⟩

/-- Actual positive old-stage finite contact law restored on every
realization with AC old time marginal, regardless of how many fresh
clocks are appended. -/
theorem selectionMixedPrevious_joint_law {n j B : ℕ} (hs : j+1 < n+1)
    (hB : 0 < B) {a : ℝ≥0} (ha : 0 < a) {C : Set (Spatial 1)} (hC : IsClosed C)
    (L : Spatial 1 → ℝ) (hL : Measurable L) (η : Measure (SpaceTime 1)) [IsFiniteMeasure η]
    {G : Set ℝ} (hG : MeasurableSet G) {x₀ : ℝ} (hx₀ : x₀∈G) (w : RenewalFamily (n+1))
    (hAC : (renewalMixedHitKernel (n:=j) hB ha hC 0 L η
      (selectionForgetTail (⟨j+1,hs⟩:Fin (n+1)) w)).fst ≪ (volume:Measure ℝ)) :
    let s : Fin (n+1) := ⟨j+1,hs⟩
    let r : Fin (n+1)→ℝ := fun i=>renewalListScale B a i.val
    let κ := renewalMixedGroupedHitKernel (n:=j) hB ha hC 0 L η hG
    let f := selectionOlderInputDensity s r κ
    let K := selectionOlderLocationKernel s κ G x₀
    letI : IsMarkovKernel K := selectionOlderLocationKernel_markov s κ G hG x₀
    Measure.map (fun v:ℝ×ℝ=>(v.1,renewalKernelGroupQuantile K G x₀ ((w,v.1),v.2)))
      ((volume.withDensity (fun t=>f (w,t))).prod renewalUnitUniform) = κ (selectionForgetTail s w) := by
  intro s r κ f K
  letI : IsMarkovKernel K := selectionOlderLocationKernel_markov s κ G hG x₀
  let g := selectionForgetTail s w
  have hν : (κ g).fst ≪ (volume:Measure ℝ) :=
    (Measure.absolutelyContinuous_of_le (renewalMixedGroupedHitKernel_time_le hB ha hC 0 L η hG g)).trans hAC
  have hSupp : ∀ᵐ t ∂ (κ g).fst, selectionOlderAllClosed s r (w,t) := by
    filter_upwards [renewalMixedGroupedHitKernel_closed_support hB ha hC 0 L hL η hG g] with t ht
    intro i
    exact ht i (Nat.zero_le i.val)
  exact selectionOlderInput_joint_law s r κ w hν hSupp hG hx₀
    (renewalMixedGroupedHitKernel_group_support hB ha hC 0 L η hG g)

/-- Whole physical old-stage carrier G=C coordinates: report-lift of the
canonical conditional old state equals exactly the old finite hitting
kernel applied to η. There is no separate law chosen from the future. -/
theorem selectionMixedPrevious_physical_state_law {n j B : ℕ} (hs : j+1 < n+1)
    (hB : 0 < B) {a : ℝ≥0} (ha : 0 < a) {C : Set (Spatial 1)} (hC : IsClosed C)
    (η : Measure (SpaceTime 1)) [IsFiniteMeasure η] {x₀ : ℝ} (hx₀ : renewalScalarPoint x₀∈C)
    (w : RenewalFamily (n+1))
    (hAC : (renewalMixedHitKernel (n:=j) hB ha hC 0 renewalScalarReportCoord η
      (selectionForgetTail (⟨j+1,hs⟩:Fin (n+1)) w)).fst ≪ (volume:Measure ℝ)) :
    let s : Fin (n+1) := ⟨j+1,hs⟩
    let G := renewalScalarCarrier C
    let hG := renewalScalarCarrier_measurable hC.measurableSet
    let r : Fin (n+1)→ℝ := fun i=>renewalListScale B a i.val
    let κ := renewalMixedGroupedHitKernel (n:=j) hB ha hC 0 renewalScalarReportCoord η hG
    let f := selectionOlderInputDensity s r κ
    let K := selectionOlderLocationKernel s κ G x₀
    letI : IsMarkovKernel K := selectionOlderLocationKernel_markov s κ G hG x₀
    let X : ℝ×ℝ→SpaceTime 1 := fun v=>renewalReportLift
      (v.1,renewalKernelGroupQuantile K G x₀ ((w,v.1),v.2))
    let D := renewalTailDomain B a (selectionForgetTail s w) C 0
    let hD := renewalTailDomain_open B a (selectionForgetTail s w) hC 0
    Measure.map X ((volume.withDensity (fun t=>f (w,t))).prod renewalUnitUniform) =
      η.bind (actualPhysicalHitKernel hD) := by
  intro s G hG r κ f K
  letI : IsMarkovKernel K := selectionOlderLocationKernel_markov s κ G hG x₀
  intro X D hD
  let Q : ℝ×ℝ→ℝ×ℝ := fun v=>(v.1,renewalKernelGroupQuantile K G x₀ ((w,v.1),v.2))
  have hQ : Measurable Q := measurable_fst.prodMk
    ((renewalKernelGroupQuantile_measurable K hG x₀).comp
      ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  change Measure.map (renewalReportLift ∘ Q) _ = _
  rw [←Measure.map_map renewalReportLift_measurable hQ,
    selectionMixedPrevious_joint_law hs hB ha hC renewalScalarReportCoord
      renewalScalarReportCoord_measurable η hG (show x₀∈G from hx₀) w hAC,
    renewalMixedPrevious_group_physical hB ha hC η hG (selectionForgetTail s w)]
  apply Measure.restrict_eq_self_of_ae_mem
  filter_upwards [actualPhysicalHitKernel_spatial_support hD hC.measurableSet
    (fun z hz=>renewalTailDomain_outside_C hB ha (selectionForgetTail s w) C 0 z hz) η] with z hz
  change renewalScalarPoint (z.1 0) ∈ C
  rwa [renewalScalarPoint_coord_inverse]

end Caloric.Actual
