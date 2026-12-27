import Caloric.ActualNormalizedForeignGeometry
import Caloric.ActualNormalizedSiblingComparison
import Caloric.ActualRenewalForeignTV
import Caloric.ActualVariationJointTransport
import Caloric.ActualListSourceScale

/-! Literal isolated pair, all representatives, compact carrier
true finite-hit time+label law. The first comparison uses actual
verified physical b1 plus exact parent gap; the second is the
explicit remaining primary physical L8 comparison, NOT assumed
as a theorem of the manuscript. Source-only until checked. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1200000

def actualNormalizedAllRepsOutput {k:ℕ}(ρ:ℝ):
    Kernel (ActualNormalizedSiblingInput k) (ℝ×(Fin (k+1)→Bool)):=
  renewalLabelAcceptedOutputKernel (fun _:Fin (k+1)→Bool=>actualNormalizedRepresentativeArray (k+1) ρ)
    (fun _=>(actualNormalizedRepresentativeArray_compact _ _).isClosed)
    (actualNormalizedIsolatedStart ρ) (actualNormalizedIsolatedStart_measurable ρ) (actualSpatialLabel ρ)

instance {k:ℕ}(ρ:ℝ):IsFiniteKernel (actualNormalizedAllRepsOutput (k:=k) ρ):=by
  unfold actualNormalizedAllRepsOutput
  infer_instance

theorem actualNormalizedIsolatedOutput_point {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (e:Fin (k+1)→Bool)(s:RenewalReleaseState)(w:RenewalPhase):
    actualNormalizedIsolatedOutput ρ ((e,s),w)=
      Measure.map (renewalStateLabelRecord (actualSpatialLabel ρ))
        (renewalPointOutput (actualNormalizedSibling ρ e) w (actualNormalizedIsolatedStart ρ e s)):=by
  unfold actualNormalizedIsolatedOutput
  rw [renewalLabelAcceptedOutputKernel_apply _ _ _ _ _ (actualSpatialLabel_measurable hρ hρ3),
    renewalAcceptedStateKernel_apply]
  rfl

theorem actualNormalizedAllRepsOutput_point {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (e:Fin (k+1)→Bool)(s:RenewalReleaseState)(w:RenewalPhase):
    actualNormalizedAllRepsOutput ρ ((e,s),w)=
      Measure.map (renewalStateLabelRecord (actualSpatialLabel ρ))
        (renewalPointOutput (actualNormalizedRepresentativeArray (k+1) ρ) w (actualNormalizedIsolatedStart ρ e s)):=by
  unfold actualNormalizedAllRepsOutput
  rw [renewalLabelAcceptedOutputKernel_apply _ _ _ _ _ (actualSpatialLabel_measurable hρ hρ3),
    renewalAcceptedStateKernel_apply]
  rfl

theorem actualNormalizedCompactOutput_point {k:ℕ}{ρ:ℝ}(hρ:0<ρ)(hρ3:ρ≤1/3)
    (e:Fin (k+1)→Bool)(s:RenewalReleaseState)(hx:s.2∈actualSpatialGroup ρ e)(w:RenewalPhase):
    actualNormalizedCompactOutput hρ (by linarith) ((e,s),w)=
      Measure.map (renewalStateLabelRecord (actualSpatialLabel ρ))
        (renewalPointOutput (actualRescaledCantor ρ (k+1)) w s):=by
  unfold actualNormalizedCompactOutput
  rw [renewalLabelAcceptedOutputKernel_apply _ _ _ _ _ (actualSpatialLabel_measurable hρ hρ3),
    renewalAcceptedStateKernel_apply]
  have h:actualNormalizedCompactStart ρ e s=s:=by
    unfold actualNormalizedCompactStart actualNormalizedGroupClamp
    rw [if_pos hx]
  rw [h]
  rfl

theorem actualNormalized_b1 {k M:ℕ}(hM:19≤M)(e:Fin (k+1)→Bool)(s:RenewalReleaseState):
    (∫⁻w,signedMeasureTV (actualNormalizedIsolatedOutput (contractRho M) ((e,s),w))
      (actualNormalizedAllRepsOutput (contractRho M) ((e,s),w))∂renewalClockMeasure)
      ≤ENNReal.ofReal (contractB1 M):=by
  obtain ⟨hρ,hSmall,hSep⟩:=sourceListRho_bounds hM
  have hρ3:contractRho M≤1/3:=by norm_num at hSmall;linarith
  let ρ:=contractRho M
  have hB:contractB=(1/2:ℝ)^18:=by norm_num [contractB]
  have hG:0<contractG M:=by
    unfold contractG
    rw [hB]
    have h2:2≤(1/2:ℝ)^18/ρ:=(le_div_iff₀ hρ).2 hSep
    change 0<(1/2:ℝ)^18/ρ-1
    linarith
  let A:=actualNormalizedSibling ρ e
  let F:=actualNormalizedForeignArray ρ e
  let z:=actualNormalizedIsolatedStart ρ e s
  let f:=renewalStateLabelRecord (actualSpatialLabel (k:=k+1) ρ)
  have hf:Measurable f:=renewalStateLabelRecord_measurable _ (actualSpatialLabel_measurable hρ hρ3)
  have hz:z.2∈A:=actualNormalizedSibling_rep_mem ρ e
  have hb1:=literal_L8_b1_labels (actualNormalizedSibling_compact ρ e).isClosed
    (actualNormalizedForeignArray_compact ρ e).isClosed z hz hG
    (actualNormalized_foreign_array_gap hM e) hf
  change (∫⁻w,signedMeasureTV (actualNormalizedIsolatedOutput ρ ((e,s),w))
    (actualNormalizedAllRepsOutput ρ ((e,s),w))∂renewalClockMeasure)≤_
  calc
    _=∫⁻w,signedMeasureTV (Measure.map f (renewalPointOutput A w z))
      (Measure.map f (renewalPointOutput (A∪F) w z))∂renewalClockMeasure:=by
      apply lintegral_congr
      intro w
      apply signedMeasureTV_congr
      · exact actualNormalizedIsolatedOutput_point (ρ:=ρ) hρ hρ3 e s w
      · rw [actualNormalizedAllRepsOutput_point (ρ:=ρ) hρ hρ3 e s w]
        unfold A F
        rw [actualNormalizedRep_array_split ρ e]
    _≤_:=hb1

/-- Exact measurable mean-TV triangle; b2 remains literal
physical comparison supplied by independent source proof. -/
theorem actualNormalized_total_after_b2 {M:ℕ}(hM:19≤M)
    (hB2:∀k (i:Fin (k+1)→Bool)(s:RenewalReleaseState),s.2∈actualSpatialGroup (contractRho M) i→
      (∫⁻w,signedMeasureTV
        (actualNormalizedAllRepsOutput (contractRho M) ((i,s),w))
        (actualNormalizedCompactOutput (sourceListRho_bounds hM).1
          (by have h:=(sourceListRho_bounds hM).2.1;norm_num at h;linarith) ((i,s),w))∂renewalClockMeasure)
      ≤ENNReal.ofReal (contractB2 M)):
    ∀k (i:Fin (k+1)→Bool)(s:RenewalReleaseState),s.2∈actualSpatialGroup (contractRho M) i→
      (∫⁻w,signedMeasureTV
        (actualNormalizedCompactOutput (sourceListRho_bounds hM).1
          (by have h:=(sourceListRho_bounds hM).2.1;norm_num at h;linarith) ((i,s),w))
        (actualNormalizedIsolatedOutput (contractRho M) ((i,s),w))∂renewalClockMeasure)
      ≤ENNReal.ofReal (contractB1 M+contractB2 M):=by
  intro k i s hs
  let ρ:=contractRho M
  obtain ⟨hρ,hSmall,hSep⟩:=sourceListRho_bounds hM
  have hρ1:ρ<1:=by change contractRho M<1;norm_num at hSmall;linarith
  let A:=actualNormalizedIsolatedOutput (k:=k) ρ
  let R:=actualNormalizedAllRepsOutput (k:=k) ρ
  let C:=actualNormalizedCompactOutput (k:=k) hρ hρ1
  let z:RenewalPhase→ActualNormalizedSiblingInput k:=fun w=>((i,s),w)
  have hz:Measurable z:=measurable_const.prodMk measurable_id
  let B1:RenewalPhase→ℝ≥0∞:=fun w=>signedMeasureTV (A (z w)) (R (z w))
  let B2:RenewalPhase→ℝ≥0∞:=fun w=>signedMeasureTV (R (z w)) (C (z w))
  have h1:Measurable B1:=by
    unfold B1
    simp_rw [←actualVariationKernel_mass A R]
    exact (Kernel.measurable_coe _ MeasurableSet.univ).comp hz
  have h2:Measurable B2:=by
    unfold B2
    simp_rw [←actualVariationKernel_mass R C]
    exact (Kernel.measurable_coe _ MeasurableSet.univ).comp hz
  have hG:0<contractG M:=by
    unfold contractG contractB
    have hB:((2:ℝ)⁻¹)^18=(1/2:ℝ)^18:=by norm_num
    rw [hB]
    have h:= (le_div_iff₀ hρ).2 hSep
    change 2≤(1/2:ℝ)^18/contractRho M at h
    linarith
  have hb1:0≤contractB1 M:=by unfold contractB1;positivity
  have hb2:0≤contractB2 M:=by
    have hDen:0<1-contractRho M:=sub_pos.2 hρ1
    unfold contractB2 contractXi contractB
    positivity
  change (∫⁻w,signedMeasureTV (C (z w)) (A (z w))∂renewalClockMeasure)≤_
  calc
    _≤∫⁻w,B1 w+B2 w∂renewalClockMeasure:=by
      apply lintegral_mono
      intro w
      change signedMeasureTV (C (z w)) (A (z w))≤
        signedMeasureTV (A (z w)) (R (z w))+signedMeasureTV (R (z w)) (C (z w))
      exact (signedMeasureTV_comm (μ:=C (z w)) (ν:=A (z w))).le.trans
        (actual_signed_tv_triangle _ (R (z w)) _)
    _=(∫⁻w,B1 w∂renewalClockMeasure)+(∫⁻w,B2 w∂renewalClockMeasure):=lintegral_add_left h1 _
    _≤ENNReal.ofReal (contractB1 M)+ENNReal.ofReal (contractB2 M):=
      add_le_add (actualNormalized_b1 hM i s) (hB2 k i s hs)
    _=_:=(ENNReal.ofReal_add hb1 hb2).symm

end Caloric.Actual
