import Caloric.ActualSteadyReleaseCap
import Caloric.ActualReleaseTimeCovariance

/-! Source b2 release occupancy: the summed actual time measure is
uniformly bounded by twice Lebesgue on all true open windows. This
retains an arbitrary fixed origin point and all outgoing locations. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 900000

lemma actual_steady_release_occupancy_live {C:Set (Spatial 1)}(hC:IsCompact C)(w:RenewalPhase)
    {x:Spatial 1}(hx:x∈C):∀ᵐs∂actualSteadyReleaseOccupancy C hC.isClosed w x,s∈renewalReleaseLive C w:=by
  rw [ae_iff]
  change (Measure.sum (fun n=>iterateSubkernel (renewalCompactReleaseKernel C hC.isClosed w) (steadyOpenInput w x) n))
    (renewalReleaseLive C w)ᶜ=0
  rw [Measure.sum_apply _ (renewalReleaseLive_measurable hC.isClosed w).compl]
  apply ENNReal.tsum_eq_zero.mpr
  intro n
  cases n with
  | zero=>exact ae_iff.mp (steadyOpenInput_support hC.isClosed w hx)
  | succ n=>rw [iterateSubkernel_succ];exact ae_iff.mp (actual_release_state_support_bind hC.isClosed w _)

/-- The true global time marginal bound on the full open set, obtained
by first the physical single-window density cap, then disjoint union. -/
theorem actual_steady_release_time_measure_le {C:Set (Spatial 1)}(hC:IsCompact C)(w:RenewalPhase)
    {x:Spatial 1}(hx:x∈C):
    Measure.map Prod.fst (actualSteadyReleaseOccupancy C hC.isClosed w x)≤
      (2:ℝ≥0∞)•volume.restrict {t|renewalActualOpenAt t w}:=by
  let μ:=actualSteadyReleaseOccupancy C hC.isClosed w x
  let ν:=Measure.map Prod.fst μ
  let O:Set ℝ:={t|renewalActualOpenAt t w}
  have hM:MeasurableSet O:=(measurable_id.prodMk measurable_const) renewalActualOpenAt_joint_measurable
  have hAE:∀ᵐt∂ν,t∈O:=by
    change ∀ᵐt∂Measure.map Prod.fst μ,renewalActualOpenAt t w
    rw [ae_map_iff measurable_fst.aemeasurable (show MeasurableSet {t:ℝ|renewalActualOpenAt t w} from hM)]
    exact (actual_steady_release_occupancy_live hC w hx).mono (fun _ h=>h.2)
  have hν:ν.restrict O=ν:=Measure.restrict_eq_self_of_ae_mem hAE
  apply Measure.le_iff.mpr
  intro B hB
  have hI:ν B=ν (B∩O):=by
    exact (congrArg (fun Q:Measure ℝ=>Q B) hν).symm.trans (Measure.restrict_apply hB)
  have hUnion:B∩O=⋃i:ℤ,B∩actualRenewalWindow w i:=by unfold O;rw [actualRenewalWindow_union];exact Set.inter_iUnion _ _
  have hDis:Pairwise (Disjoint on fun i:ℤ=>B∩actualRenewalWindow w i):=by
    intro i j hij
    exact (actualRenewalWindow_disjoint w hij).mono inter_subset_right inter_subset_right
  have hMeas:∀i:ℤ,MeasurableSet (B∩actualRenewalWindow w i):=fun i=>hB.inter (actualRenewalWindow_measurable w i)
  change ν B≤(2:ℝ≥0∞)*volume.restrict O B
  rw [hI,hUnion,measure_iUnion hDis hMeas,Measure.restrict_apply hB,hUnion,measure_iUnion hDis hMeas,
    ENNReal.tsum_mul_left.symm]
  apply tsum_le_tsum
  intro i
  have h:=actual_steady_release_occupancy_cap hC w hx i B
  rw [Measure.restrict_apply hB,Measure.smul_apply,Measure.restrict_apply hB] at h
  exact h

/-- Test the true received mass (at actual later release times), not
an input-stage density. The weighted transport has the same occupancy
measure as the actual steady release cap. -/
theorem actual_received_release_cost {C:Set (Spatial 1)}(hC:IsCompact C)(w:RenewalPhase)
    {x:Spatial 1}(hx:x∈C)(cost:RenewalPhase → ℝ → ℝ≥0∞)(hCost:Measurable (Function.uncurry cost))
    {B:Set ℝ}(hB:MeasurableSet B):
    renewalFullTravelKernel C hC.isClosed x cost w (univ×ˢ B)≤
      2*(∫⁻t in B∩{t|renewalActualOpenAt t w},cost w t):=by
  let g:ℝ → ℝ≥0∞:=B.indicator (cost w)
  have hg:Measurable g:=(hCost.comp (measurable_const.prodMk measurable_id)).indicator hB
  let μ:=steadyOpenInput w x
  let R:=renewalCompactReleaseKernel C hC.isClosed w
  have he(n:ℕ):
      renewalWeightedTravelKernel C hC.isClosed x cost n w (univ×ˢ B)=
        ∫⁻s,g s.1∂iterateSubkernel R μ n:=by
    let F:(ℝ×ℝ) → ℝ≥0∞:=(univ×ˢ B).indicator (fun _=>1)
    have hF:Measurable F:=measurable_const.indicator (MeasurableSet.univ.prod hB)
    calc
      _=∫⁻z,F z∂renewalWeightedTravelKernel C hC.isClosed x cost n w:=by
        unfold F;rw [lintegral_indicator_const (MeasurableSet.univ.prod hB),one_mul]
      _=∫⁻t in {t|renewalActualOpenAt t w},∫⁻s,cost w s.1*F (t,s.1)∂renewalPhaseReleaseIterate C hC.isClosed n (w,(t,x)):=
        renewalWeightedTravelKernel_test hC.isClosed x n cost hCost w hF
      _=∫⁻t in {t|renewalActualOpenAt t w},∫⁻s,g s.1∂renewalPhaseReleaseIterate C hC.isClosed n (w,(t,x)):=by
        apply lintegral_congr;intro t;apply lintegral_congr;intro s
        unfold F g;by_cases hs:s.1∈B <;> simp [hs]
      _=_:=by
        rw [←renewalPhaseReleaseIterate_bind_eq hC.isClosed w μ n]
        have hK:Measurable (fun s:RenewalReleaseState=>renewalPhaseReleaseIterate C hC.isClosed n (w,s)):=
          (Kernel.measurable _).comp (measurable_const.prodMk measurable_id)
        rw [Measure.lintegral_bind hK.aemeasurable (show AEMeasurable (fun s:RenewalReleaseState=>g s.1) _ from (hg.comp measurable_fst).aemeasurable)]
        let K:Kernel RenewalReleaseState RenewalReleaseState:=(renewalPhaseReleaseIterate C hC.isClosed n).comap
          (fun s=>(w,s)) (measurable_const.prodMk measurable_id)
        let H(s:RenewalReleaseState):ℝ≥0∞:=∫⁻y,g y.1∂K s
        have hH:Measurable H:=(hg.comp measurable_fst).lintegral_kernel
        change _=∫⁻s,H s∂μ
        unfold μ steadyOpenInput
        rw [lintegral_map hH (show Measurable (fun t:ℝ=>(t,x)) from measurable_id.prodMk measurable_const)]
        rfl
  unfold renewalFullTravelKernel
  rw [Kernel.sum_apply' _ _ (MeasurableSet.univ.prod hB)]
  -- The literal sum identity is stated on every actual rate test.
  simp_rw [he]
  rw [←lintegral_sum_measure]
  change (∫⁻s,g s.1∂actualSteadyReleaseOccupancy C hC.isClosed w x)≤_
  rw [←lintegral_map hg measurable_fst]
  apply (lintegral_mono' (actual_steady_release_time_measure_le hC w hx) le_rfl).trans_eq
  rw [lintegral_smul_measure,lintegral_indicator hB,Measure.restrict_restrict hB]
  rfl

end Caloric.Actual
