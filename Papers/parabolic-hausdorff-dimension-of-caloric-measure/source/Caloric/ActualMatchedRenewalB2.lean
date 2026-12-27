import Caloric.ActualMatchedRenewalSeries
import Caloric.ActualReleaseVisitBudget
import Caloric.ActualReferenceVisitScalar
import Caloric.ActualLiteralL8Adapter

/-! Literal source Lemma 8 (b2): couple the entire released time/label
laws while retaining both physical locations, then charge loss to the
actual reference stationary release visits. No bound on a hypothetical
coupled path or normalized density is assumed. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Function intervalIntegral
set_option maxHeartbeats 3000000

lemma actualCanonicalPointArray_compact (ρ:ℝ)(k:ℕ):
    IsCompact (actualCanonicalPointArray ρ k):=(Set.finite_range _).isCompact

lemma actualCanonicalPoint_identify {k:ℕ}{ρ:ℝ}(hρ:0 < ρ)(hρ3:ρ≤1/3)
    {x:Spatial 1}(hx:x∈actualCanonicalPointArray ρ k):
    x=actualCanonicalPoint ρ (actualSpatialLabel (k:=k) ρ x):=by
  obtain ⟨i,rfl⟩:=hx
  rw [actualSpatialLabel_eq hρ hρ3 (actualCanonicalPoint_mem hρ (by linarith) i)]

lemma actual_label_output_closed {k:ℕ}{C D:Set (Spatial 1)}
    (hC:IsClosed C)(hD:IsClosed D){ρ:ℝ}(hρ:0 < ρ)(hρ3:ρ≤1/3)
    (w:RenewalPhase)(t:ℝ){x y:Spatial 1}(hx:x∈C)(hy:y∈D)
    (hL:actualSpatialLabel ρ (k:=k) x=actualSpatialLabel ρ y)
    (ht:¬renewalActualOpenAt t w):
    Measure.map (actualAttemptMark (actualSpatialLabel ρ (k:=k))) (renewalPointOutput C w (t,x))=
      Measure.map (actualAttemptMark (actualSpatialLabel ρ (k:=k))) (renewalPointOutput D w (t,y)):=by
  have hm:=actualAttemptMark_measurable (actualSpatialLabel_measurable (k:=k) hρ hρ3)
  unfold renewalPointOutput
  rw [←renewalAcceptedStateKernel_apply hC w (t,x),←renewalAcceptedStateKernel_apply hD w (t,y),
    renewalAcceptedStateKernel_closed hC w _ hx ht,renewalAcceptedStateKernel_closed hD w _ hy ht,
    Measure.map_dirac' hm,Measure.map_dirac' hm]
  simp only [actualAttemptMark,hL]

lemma actual_reference_attempt_charge {k:ℕ}(hk:0 < k){ρ:ℝ}
    (hρ:0 < ρ)(hρ3:ρ≤1/3)(hSep:2*ρ≤(1/2:ℝ)^18)
    (w:RenewalPhase)(v:MatchedRenewalState)
    (hv:v∈matchedRenewalValid (actualCanonicalPointArray ρ k) (actualRescaledCantor ρ k)
      (actualSpatialLabel (k:=k) ρ) (actualSpatialLabel (k:=k) ρ) w):
    signedMeasureTV (Measure.map (actualAttemptMark (actualSpatialLabel ρ (k:=k)))
      (actualRenewalAttemptKernel (actualCanonicalPointArray ρ k) (actualCanonicalPointArray_closed ρ k) w (matchedRenewalLeft v)))
      (Measure.map (actualAttemptMark (actualSpatialLabel ρ (k:=k)))
      (actualRenewalAttemptKernel (actualRescaledCantor ρ k)
        (actualRescaledCantor_compact hρ (by linarith)).isClosed w (matchedRenewalRight v)))≤
        ENNReal.ofReal (256*groupHullWidth ((1/2:ℝ)^18) ρ*
          ((renewalResidualOpen v.1 w)^(-1/2:ℝ)+1/((1/2:ℝ)^18))) := by
  let j:=actualSpatialLabel ρ (k:=k) v.2.1
  have he:v.2.1=actualCanonicalPoint ρ j:=actualCanonicalPoint_identify hρ hρ3 hv.1
  obtain ⟨i,hi⟩:=mem_iUnion.mp hv.2.1
  have hiL:actualSpatialLabel ρ v.2.2=i:=actualSpatialLabel_eq hρ hρ3 hi
  have hij:i=j:=hiL.symm.trans hv.2.2.1.symm
  have hGroup:v.2.2∈actualSpatialGroup ρ j:=by simpa only [hij] using hi
  have hLive:(v.1,v.2.2)∈renewalReleaseLive (actualRescaledCantor ρ k) w:=⟨hv.2.1,hv.2.2.2⟩
  have h:=actual_cantor_attempt_mark_tv hk hρ hρ3 hSep hGroup w v.1 hv.2.2.2
  rw [renewalStateResidual_exact hLive] at h
  rw [signedMeasureTV_comm]
  simpa only [matchedRenewalLeft,matchedRenewalRight,he] using h

theorem actual_cantor_reference_output_point_bound {k:ℕ}(hk:0 < k){ρ:ℝ}
    (hρ:0 < ρ)(hρ3:ρ≤1/3)(hSep:2*ρ≤(1/2:ℝ)^18)
    {e:Fin k→Bool}{x:Spatial 1}(hx:x∈actualSpatialGroup ρ e)(t:ℝ)
    (w:RenewalPhase):
    let b:ℝ:=(1/2:ℝ)^18
    let ξ:=groupHullWidth b ρ
    let f:=sourceGapVisitCost b ξ
    signedMeasureTV
      (Measure.map (actualAttemptMark (actualSpatialLabel ρ (k:=k)))
        (renewalPointOutput (actualCanonicalPointArray ρ k) w (t,actualCanonicalPoint ρ e)))
      (Measure.map (actualAttemptMark (actualSpatialLabel ρ (k:=k)))
        (renewalPointOutput (actualRescaledCantor ρ k) w (t,x)))≤
      2*actualReleaseVisitCost (actualCanonicalPointArray ρ k) (actualCanonicalPointArray_closed ρ k)
        (actualCanonicalPoint ρ e) (fun v u=>f (renewalResidualOpen u v)) w t:=by
  let b:ℝ:=(1/2:ℝ)^18
  let ξ:=groupHullWidth b ρ
  let C:=actualCanonicalPointArray ρ k
  let D:=actualRescaledCantor ρ k
  let z:=actualCanonicalPoint ρ e
  let L:=actualSpatialLabel ρ (k:=k)
  let f:=sourceGapVisitCost b ξ
  have hb:0 < b:=by unfold b;positivity
  have hξ:0≤ξ:=by unfold ξ groupHullWidth;exact div_nonneg (mul_nonneg hb.le hρ.le) (by linarith)
  have hf:Measurable f:=sourceGapVisitCost_measurable b ξ
  have hC:IsCompact C:=actualCanonicalPointArray_compact ρ k
  have hD:IsCompact D:=actualRescaledCantor_compact hρ (by linarith)
  have hz:z∈C:=⟨e,rfl⟩
  have hxD:x∈D:=mem_iUnion.mpr ⟨e,hx⟩
  have hL:L z=L x:= (actualSpatialLabel_eq hρ hρ3 (actualCanonicalPoint_mem hρ (by linarith) e)).trans
    (actualSpatialLabel_eq hρ hρ3 hx).symm
  have hLm:Measurable L:=actualSpatialLabel_measurable hρ hρ3
  change signedMeasureTV (Measure.map (actualAttemptMark L) (renewalPointOutput C w (t,z)))
    (Measure.map (actualAttemptMark L) (renewalPointOutput D w (t,x)))≤
      2*actualReleaseVisitCost C hC.isClosed z (fun v u=>f (renewalResidualOpen u v)) w t
  by_cases ht:renewalActualOpenAt t w
  · let q:MatchedRenewalState:=(t,z,x)
    have hq:q∈matchedRenewalValid C D L L w:=⟨hz,hxD,hL,ht⟩
    let R₀(v:RenewalReleaseState):ℝ×RenewalPhase:=(v.1,w)
    have hR₀:Measurable R₀:=measurable_fst.prodMk measurable_const
    let G₀:= (fun v:ℝ×RenewalPhase=>renewalResidualOpen v.1 v.2)∘R₀
    have hG₀:Measurable G₀:=renewalResidualOpen_joint_measurable.comp hR₀
    let c₀:=f∘G₀
    have hc:Measurable c₀:=hf.comp hG₀
    have h:=actual_matched_physical_output_tv hC.isClosed hD.isClosed ⟨z,hz⟩ ⟨x,hxD⟩ hLm hLm w q hq (cost:=c₀) hc
      (fun v hv=>actual_reference_attempt_charge hk hρ hρ3 hSep w v hv)
    unfold actualReleaseVisitCost
    rw [if_pos ht]
    simp_rw [renewalPhaseReleaseIterate_section hC.isClosed]
    exact h
  · have he:=actual_label_output_closed hC.isClosed hD.isClosed hρ hρ3 w t hz hxD hL ht
    rw [signedMeasureTV_congr he rfl,actual_ordered_submeasure_tv (le_refl _),tsub_self]
    exact zero_le

/-- Average any physical pointwise visit cost bounded by the true stationary
release measure. The separate declaration avoids expanding the whole coupled
output proof in the outer integral's kernel check. -/
theorem actual_average_reference_release_charge {C:Set (Spatial 1)}(hC:IsCompact C)
    {z:Spatial 1}(hz:z∈C)(t:ℝ){b ξ:ℝ}(hb:0<b)(hξ:0≤ξ)
    (U:RenewalPhase→ℝ≥0∞)
    (hU:∀w,U w≤2*actualReleaseVisitCost C hC.isClosed z
      (fun v u=>sourceGapVisitCost b ξ (renewalResidualOpen u v)) w t):
    (∫⁻w,U w∂renewalClockMeasure)≤ENNReal.ofReal (2048*ξ/26*(2+1/b)):=by
  let f:=sourceGapVisitCost b ξ
  let c:RenewalPhase→ℝ→ℝ≥0∞:=fun v u=>f (renewalResidualOpen u v)
  have hf:Measurable f:=sourceGapVisitCost_measurable b ξ
  let S:RenewalPhase×ℝ→ℝ×RenewalPhase:=Prod.swap
  have hS:Measurable S:=measurable_swap
  let R:RenewalPhase×ℝ→ℝ:=(fun v:ℝ×RenewalPhase=>renewalResidualOpen v.1 v.2)∘S
  have hR:Measurable R:=renewalResidualOpen_joint_measurable.comp hS
  have hc:Measurable (Function.uncurry c):=hf.comp hR
  let Q:RenewalPhase×ℝ→ℝ≥0∞:=fun w=>actualReleaseVisitCost C hC.isClosed z c w.1 w.2
  have hQ:Measurable Q:=actualReleaseVisitCost_joint_measurable hC.isClosed z c hc
  let F(w:RenewalPhase):ℝ≥0∞:=Q (w,t)
  have hFm:Measurable F:=hQ.comp (measurable_id.prodMk measurable_const)
  have hBound:(∫⁻w,F w∂renewalClockMeasure)≤(2/27:ℝ≥0∞)*∫⁻h in Ioo (0:ℝ) 1,f h:=
    actual_release_visit_cost_bound hC hz f hf t
  exact actual_gap_visit_average_scalar renewalClockMeasure U F hFm hb hξ hU hBound

theorem actual_cantor_reference_output_b2 {k:ℕ}(hk:0 < k){ρ:ℝ}
    (hρ:0 < ρ)(hρ3:ρ≤1/3)(hSep:2*ρ≤(1/2:ℝ)^18)
    {e:Fin k→Bool}{x:Spatial 1}(hx:x∈actualSpatialGroup ρ e)(t:ℝ):
    (∫⁻w,signedMeasureTV
      (Measure.map (actualAttemptMark (actualSpatialLabel ρ (k:=k)))
        (renewalPointOutput (actualCanonicalPointArray ρ k) w (t,actualCanonicalPoint ρ e)))
      (Measure.map (actualAttemptMark (actualSpatialLabel ρ (k:=k)))
        (renewalPointOutput (actualRescaledCantor ρ k) w (t,x)))∂renewalClockMeasure)≤
      ENNReal.ofReal (2048*groupHullWidth ((1/2:ℝ)^18) ρ/26*(2+1/((1/2:ℝ)^18))) := by
  let b:ℝ:=(1/2:ℝ)^18
  let ξ:=groupHullWidth b ρ
  have hb:0<b:=by unfold b;positivity
  have hξ:0≤ξ:=by unfold ξ groupHullWidth;exact div_nonneg (mul_nonneg hb.le hρ.le) (by linarith)
  have hC:=actualCanonicalPointArray_compact ρ k
  have hz:actualCanonicalPoint ρ e∈actualCanonicalPointArray ρ k:=⟨e,rfl⟩
  exact actual_average_reference_release_charge hC hz t hb hξ _ (fun w=>
    actual_cantor_reference_output_point_bound hk hρ hρ3 hSep hx t w)

theorem actualSourceB2Comparison_proved {M:ℕ}(hM:19≤M):actualSourceB2Comparison M hM:=by
  intro k e s hs
  have hρ:0 < contractRho M:=(sourceListRho_bounds hM).1
  have hSep:= (sourceListRho_bounds hM).2.2
  have hρ3:contractRho M≤1/3:=by have h:=hSep;norm_num at h;linarith
  simp_rw [actualNormalizedAllRepsOutput_point hρ hρ3,actualNormalizedCompactOutput_point hρ hρ3 _ _ hs]
  change (∫⁻w,signedMeasureTV
    (Measure.map (actualAttemptMark (actualSpatialLabel (contractRho M))) (renewalPointOutput
      (actualCanonicalPointArray (contractRho M) (k+1)) w (s.1,actualCanonicalPoint (contractRho M) e)))
    (Measure.map (actualAttemptMark (actualSpatialLabel (contractRho M))) (renewalPointOutput
      (actualRescaledCantor (contractRho M) (k+1)) w s))∂renewalClockMeasure)≤_
  have h:=actual_cantor_reference_output_b2 (by omega:0<k+1) hρ hρ3 hSep hs s.1
  have hb: ((1/2:ℝ)^18)=contractB:=by norm_num [contractB]
  rw [hb] at h
  have he:groupHullWidth contractB (contractRho M)=contractXi M:=rfl
  rw [he] at h
  exact h

theorem actualSourceAveragedTV_proved {M:ℕ}(hM:19≤M):actualSourceAveragedTV M hM:=
  actualSourceAveragedTV_after_b2 hM (actualSourceB2Comparison_proved hM)

end Caloric.Actual
