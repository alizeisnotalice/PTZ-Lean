import Caloric.ActualReleaseOccupancyGlobal
import Caloric.ActualRenewalResidualAtTime

/-! Actual fixed incoming time/point release-cost budget via stationary
mass transport. The expected summed cost over all physical release
visits equals expected outgoing unit-cell and incoming unit-cell
mass, then uses the actual steady time measure cap two. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1000000

def actualReleaseVisitCost (C:Set (Spatial 1))(hC:IsClosed C)(x:Spatial 1)
    (cost:RenewalPhase → ℝ → ℝ≥0∞)(w:RenewalPhase)(t:ℝ):ℝ≥0∞:=
  if renewalActualOpenAt t w then
    ∑'n:ℕ,∫⁻s,cost w s.1∂renewalPhaseReleaseIterate C hC n (w,(t,x))
  else 0

lemma actualReleaseVisitCost_joint_measurable {C:Set (Spatial 1)}(hC:IsClosed C)(x:Spatial 1)
    (cost:RenewalPhase → ℝ → ℝ≥0∞)(hc:Measurable (Function.uncurry cost)):
    Measurable (Function.uncurry (actualReleaseVisitCost C hC x cost)):=by
  let E:Set (RenewalPhase×ℝ):={v|renewalActualOpenAt v.2 v.1}
  have hE:MeasurableSet E:=measurable_swap renewalActualOpenAt_joint_measurable
  let K(n:ℕ):Kernel (RenewalPhase×ℝ) RenewalReleaseState:=(renewalPhaseReleaseIterate C hC n).comap
    (fun v=>(v.1,(v.2,x))) (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))
  let F(v:(RenewalPhase×ℝ)×RenewalReleaseState):ℝ≥0∞:=cost v.1.1 v.2.1
  have hF:Measurable F:=hc.comp (measurable_fst.fst.prodMk measurable_snd.fst)
  have hJ(n:ℕ):Measurable (fun v:RenewalPhase×ℝ=>∫⁻s,F (v,s)∂K n v):=hF.lintegral_kernel_prod_right'
  change Measurable (E.indicator (fun v=>∑'n:ℕ,∫⁻s,F (v,s)∂K n v))
  exact (Measurable.tsum hJ).indicator hE

lemma actualReleaseVisitCost_translate {C:Set (Spatial 1)}(hC:IsClosed C)(x:Spatial 1)
    (cost:RenewalPhase → ℝ → ℝ≥0∞)(hc:Measurable (Function.uncurry cost))
    (hCov:∀w h t,cost (renewalPhaseShift h w) (t-h)=cost w t)(w:RenewalPhase)(h t:ℝ):
    actualReleaseVisitCost C hC x cost (renewalPhaseShift h w) (t-h)=actualReleaseVisitCost C hC x cost w t:=by
  unfold actualReleaseVisitCost
  rw [renewalActualOpenAt_covariance,show h+(t-h)=t by ring]
  by_cases hO:renewalActualOpenAt t w
  · simp only [if_pos hO]
    apply tsum_congr
    intro n
    rw [show (t-h,x)=renewalReleaseStateTranslate h (t,x) from rfl,
      renewalPhaseReleaseIterate_translate hC w h (t,x) n]
    let J(s:RenewalReleaseState):ℝ≥0∞:=cost (renewalPhaseShift h w) s.1
    have hJ:Measurable J:=hc.comp (measurable_const.prodMk measurable_fst)
    change (∫⁻s,J s∂Measure.map (renewalReleaseStateTranslate h) (renewalPhaseReleaseIterate C hC n (w,(t,x))))=_
    rw [lintegral_map hJ (renewalReleaseStateTranslate_measurable h)]
    apply lintegral_congr
    intro s
    exact hCov w h s.1
  · simp only [if_neg hO]

lemma actualReleaseVisitCost_average_eq {C:Set (Spatial 1)}(hC:IsClosed C)(x:Spatial 1)
    (cost:RenewalPhase → ℝ → ℝ≥0∞)(hc:Measurable (Function.uncurry cost))
    (hCov:∀w h t,cost (renewalPhaseShift h w) (t-h)=cost w t)(t u:ℝ):
    (∫⁻w,actualReleaseVisitCost C hC x cost w t∂renewalClockMeasure)=
      ∫⁻w,actualReleaseVisitCost C hC x cost w u∂renewalClockMeasure:=by
  let P:RenewalPhase×ℝ→ℝ≥0∞:=Function.uncurry (actualReleaseVisitCost C hC x cost)
  have hP:Measurable P:=actualReleaseVisitCost_joint_measurable hC x cost hc
  let U:RenewalPhase→RenewalPhase×ℝ:=fun w=>(w,u)
  have hU:Measurable U:=measurable_id.prodMk measurable_const
  let f:=P∘U
  have hf:Measurable f:=hP.comp hU
  let h:=t-u
  have hs:∀w,actualReleaseVisitCost C hC x cost w t=f (renewalPhaseShift h w):=by
    intro w;unfold f h P U;change actualReleaseVisitCost C hC x cost w t=actualReleaseVisitCost C hC x cost (renewalPhaseShift (t-u) w) u
    simpa only [show t-(t-u)=u by ring] using (actualReleaseVisitCost_translate hC x cost hc hCov w (t-u) t).symm
  simp_rw [hs]
  rw [←lintegral_map hf (renewalPhaseShift_measurable h),renewalClock_stationary]
  rfl

/-- Exact send-side formula for every measurable input-time set. -/
lemma actual_release_visit_send_test {C:Set (Spatial 1)}(hC:IsClosed C)(x:Spatial 1)
    (cost:RenewalPhase → ℝ → ℝ≥0∞)(hc:Measurable (Function.uncurry cost))(w:RenewalPhase)
    {B:Set ℝ}(hB:MeasurableSet B):
    renewalFullTravelKernel C hC x cost w (B×ˢ univ)=
      ∫⁻t in B,actualReleaseVisitCost C hC x cost w t:=by
  let O:Set ℝ:={t|renewalActualOpenAt t w}
  have hO:MeasurableSet O:=(measurable_id.prodMk measurable_const) renewalActualOpenAt_joint_measurable
  let F:ℝ×ℝ → ℝ≥0∞:=(B×ˢ univ).indicator (fun _=>1)
  have hF:Measurable F:=measurable_const.indicator (hB.prod MeasurableSet.univ)
  let K(n:ℕ):Kernel ℝ RenewalReleaseState:=(renewalPhaseReleaseIterate C hC n).comap
    (fun t=>(w,(t,x))) (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  let J(n:ℕ)(t:ℝ):ℝ≥0∞:=∫⁻s,cost w s.1∂K n t
  have hJ(n:ℕ):Measurable (J n):=(hc.comp (measurable_const.prodMk measurable_fst)).lintegral_kernel
  have he(n:ℕ):renewalWeightedTravelKernel C hC x cost n w (B×ˢ univ)=∫⁻t in B∩O,J n t:=by
    calc
      _=∫⁻z,F z∂renewalWeightedTravelKernel C hC x cost n w:=by
        unfold F;rw [lintegral_indicator_const (hB.prod MeasurableSet.univ),one_mul]
      _=∫⁻t in O,∫⁻s,cost w s.1*F (t,s.1)∂K n t:=renewalWeightedTravelKernel_test hC x n cost hc w hF
      _=∫⁻t in O,B.indicator (J n) t:=by
        apply lintegral_congr;intro t
        by_cases ht:t∈B
        · rw [indicator_of_mem ht];unfold J
          apply lintegral_congr;intro s;simp [F,ht]
        · rw [indicator_of_notMem ht]
          have h0:(fun s:RenewalReleaseState=>cost w s.1*F (t,s.1))=0:=by funext s;simp [F,ht]
          rw [h0];exact lintegral_zero
      _=_:=by rw [lintegral_indicator hB,Measure.restrict_restrict hB]
  unfold renewalFullTravelKernel
  rw [Kernel.sum_apply' _ _ (hB.prod MeasurableSet.univ)]
  simp_rw [he]
  rw [←lintegral_tsum (fun n=>(hJ n).aemeasurable)]
  change _=∫⁻t in B,O.indicator (fun t=>∑'n,J n t) t
  rw [lintegral_indicator hO,Measure.restrict_restrict hO,inter_comm]

/-- Fixed incoming time and location: sum of the true costs at every
release visit, averaged over the newest clock, has the density-two
budget in the source. Holds for arbitrary nonnegative measurable
function of the actual residual (incl the inverse square-root). -/
theorem actual_release_visit_cost_bound {C:Set (Spatial 1)}(hC:IsCompact C){x:Spatial 1}(hx:x∈C)
    (f:ℝ → ℝ≥0∞)(hf:Measurable f)(s:ℝ):
    (∫⁻w,actualReleaseVisitCost C hC.isClosed x (fun w t=>f (renewalResidualOpen t w)) w s∂renewalClockMeasure)
      ≤(2/27:ℝ≥0∞)*∫⁻h in Ioo (0:ℝ) 1,f h:=by
  let R0:ℝ×RenewalPhase→ℝ:=fun v=>renewalResidualOpen v.1 v.2
  have hR0:Measurable R0:=renewalResidualOpen_joint_measurable
  let U:RenewalPhase×ℝ→ℝ×RenewalPhase:=Prod.swap
  have hU:Measurable U:=measurable_swap
  let R:=R0∘U
  have hR:Measurable R:=hR0.comp hU
  let cost:=Function.curry (f∘R)
  have hc:Measurable (Function.uncurry cost):=hf.comp hR
  have hCov:∀w h t,cost (renewalPhaseShift h w) (t-h)=cost w t:=by intro w h t;unfold cost;change f (renewalResidualOpen (t-h) (renewalPhaseShift h w))=f (renewalResidualOpen t w);rw [renewalResidualOpen_translate]
  let B:=renewalUnitCell 0
  have hB:MeasurableSet B:=renewalUnitCell_measurable 0
  let Q:=renewalFullTravelKernel C hC.isClosed x cost
  let F(v:RenewalPhase×ℝ):ℝ≥0∞:=actualReleaseVisitCost C hC.isClosed x cost v.1 v.2
  have hF:Measurable F:=actualReleaseVisitCost_joint_measurable hC.isClosed x cost hc
  have hVol:volume B=1:=by unfold B renewalUnitCell;rw [Real.volume_Ico];norm_num
  have hSend:(∫⁻w,Q w (B×ˢ univ)∂renewalClockMeasure)=∫⁻w,F (w,s)∂renewalClockMeasure:=by
    unfold Q
    simp_rw [actual_release_visit_send_test hC.isClosed x cost hc _ hB]
    change (∫⁻w,∫⁻t in B,F (w,t)∂volume∂renewalClockMeasure)=_
    rw [lintegral_lintegral_swap hF.aemeasurable]
    unfold F
    simp_rw [actualReleaseVisitCost_average_eq hC.isClosed x cost hc hCov _ s]
    rw [lintegral_const,Measure.restrict_apply_univ,hVol,mul_one]
  have hTransport:=actual_release_visit_mass_transport hC.isClosed x cost hc hCov
  change (∫⁻w,Q w (B×ˢ univ)∂renewalClockMeasure)=∫⁻w,Q w (univ×ˢ B)∂renewalClockMeasure at hTransport
  change (∫⁻w,F (w,s)∂renewalClockMeasure)≤_
  rw [←hSend,hTransport]
  unfold Q
  apply (lintegral_mono (fun w=>actual_received_release_cost hC w hx cost hc hB)).trans_eq
  let H(v:RenewalPhase×ℝ):ℝ≥0∞:=(if renewalActualOpenAt v.2 v.1 then cost v.1 v.2 else 0)
  have hH:Measurable H:=hc.indicator (measurable_swap renewalActualOpenAt_joint_measurable)
  have hInner(w:RenewalPhase):(∫⁻t in B∩{t|renewalActualOpenAt t w},cost w t)=∫⁻t in B,H (w,t):=by
    change _=∫⁻t in B,{t|renewalActualOpenAt t w}.indicator (cost w) t
    have hO:MeasurableSet {t:ℝ|renewalActualOpenAt t w}:=(measurable_id.prodMk measurable_const) renewalActualOpenAt_joint_measurable
    rw [lintegral_indicator hO,Measure.restrict_restrict hO,inter_comm]
  simp_rw [hInner]
  rw [lintegral_const_mul _ hH.lintegral_prod_right',lintegral_lintegral_swap hH.aemeasurable]
  have he(t:ℝ):(∫⁻w,H (w,t)∂renewalClockMeasure)=(1/27:ℝ≥0∞)*∫⁻h in Ioo (0:ℝ) 1,f h:=by
    change (∫⁻w,{w|renewalActualOpenAt t w}.indicator (fun w=>f (renewalResidualOpen t w)) w∂renewalClockMeasure)=_
    exact renewalResidualOpen_lintegral t f hf
  simp_rw [he]
  rw [lintegral_const,Measure.restrict_apply_univ,hVol,mul_one,←mul_assoc]
  simp only [div_eq_mul_inv,one_mul]

end Caloric.Actual
