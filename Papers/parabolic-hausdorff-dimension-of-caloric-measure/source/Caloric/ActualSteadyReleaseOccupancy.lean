import Caloric.ActualSteadyWindowScalar
import Caloric.ActualRenewalInfiniteInput
import Caloric.ActualWindowTransfer

/-! Actual measure-valued whole-past release occupancy. Work with the
scalar time marginal to avoid assuming an output density at every
point, and sum labels automatically. For arbitrary fixed closed
compact point array the actual steady release time density is bounded
by two on every open window. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Finset Function
set_option maxHeartbeats 1000000

def windowState (w:RenewalPhase)(j:ℤ):Set RenewalReleaseState:=Prod.fst ⁻¹' actualRenewalWindow w j

def windowTimeCap (w:RenewalPhase)(A:ℝ≥0∞)(μ:Measure RenewalReleaseState):Prop:=
  ∀j:ℤ,(Measure.map Prod.fst μ).restrict (actualRenewalWindow w j)≤A•volume.restrict (actualRenewalWindow w j)

lemma actual_windowState_measurable (w:RenewalPhase)(j:ℤ):MeasurableSet (windowState w j):=
  measurable_fst (actualRenewalWindow_measurable w j)

lemma actual_windowState_disjoint (w:RenewalPhase):Pairwise (Disjoint on (windowState w)):=by
  intro i j hij
  exact (actualRenewalWindow_disjoint w hij).preimage _

lemma actual_windowState_cover {C:Set (Spatial 1)}(w:RenewalPhase):renewalReleaseLive C w⊆⋃i:ℤ,windowState w i:=by
  intro s hs
  have h:renewalActualOpenAt s.1 w:=hs.2
  change s.1∈⋃i:ℤ,actualRenewalWindow w i at h
  obtain ⟨i,hi⟩:=mem_iUnion.mp h
  exact mem_iUnion.mpr ⟨i,hi⟩

lemma actual_windowTimeCap_integral (w:RenewalPhase)(μ:Measure RenewalReleaseState){A:ℝ≥0∞}
    (hA:windowTimeCap w A μ)(i:ℤ){g:ℝ→ℝ≥0∞}(hg:Measurable g):
    (∫⁻s in windowState w i,g s.1∂μ)≤A*∫⁻t in actualRenewalWindow w i,g t:=by
  change (∫⁻s in Prod.fst⁻¹'actualRenewalWindow w i,g s.1∂μ)≤_
  rw [←lintegral_map hg measurable_fst,←Measure.restrict_map measurable_fst (actualRenewalWindow_measurable w i)]
  exact (lintegral_mono' (hA i) le_rfl).trans_eq (lintegral_smul_measure _ _)

lemma actual_renewal_earlier_test_zero {C:Set (Spatial 1)}(hC:IsCompact C)(w:RenewalPhase)
    (s:RenewalReleaseState)(hx:s.2∈C){i j:ℤ}(hi:s.1∈actualRenewalWindow w i)(hji:j ≤ i)
    {g:ℝ→ℝ≥0∞}(hg:Measurable g)(hSupp:∀t,t∉actualRenewalWindow w j→g t=0):
    (∫⁻q,g q.1∂renewalCompactReleaseKernel C hC.isClosed w s)=0:=by
  let Q(p:SpatialPath 1):RenewalReleaseState:=renewalStateNext C w (s,p)
  have hQ:Measurable Q:=(renewalStateNext_measurable hC.isClosed w).comp (measurable_const.prodMk measurable_id)
  rw [renewalCompactReleaseKernel_as_map hC.isClosed w s]
  change (∫⁻q,(g∘Prod.fst) q∂Measure.map Q _) = 0
  rw [lintegral_map (hg.comp measurable_fst) hQ]
  apply lintegral_eq_zero_of_ae_eq_zero
  filter_upwards with p
  change g (renewalStateNext C w (s,p)).1=0
  apply hSupp
  intro hp
  change renewalOnset w j<(renewalStateNext C w (s,p)).1∧(renewalStateNext C w (s,p)).1<renewalOnset w j+1 at hp
  have he:(renewalStateNext C w (s,p)).1=renewalOnset w i+1+(renewalStateStaticReturn C w (s,p)).toReal:=by
    unfold renewalStateNext;rw [actual_window_residual w i s hx hi];ring
  rw [he] at hp
  have hOn:renewalOnset w j≤renewalOnset w i:=by
    unfold renewalOnset
    exact sub_le_sub_right ((palmOnset_strictMono w.1).monotone hji) _
  linarith [ENNReal.toReal_nonneg (a:=renewalStateStaticReturn C w (s,p))]

lemma actual_release_state_support_bind {C:Set (Spatial 1)}(hC:IsClosed C)(w:RenewalPhase)
    (μ:Measure RenewalReleaseState):∀ᵐs∂μ.bind (renewalCompactReleaseKernel C hC w),s∈renewalReleaseLive C w:=by
  rw [ae_iff]
  change μ.bind (renewalCompactReleaseKernel C hC w) (renewalReleaseLive C w)ᶜ=0
  rw [Measure.bind_apply (renewalReleaseLive_measurable hC w).compl (Kernel.measurable _).aemeasurable]
  simp_rw [renewalCompactReleaseKernel_support hC w,lintegral_zero]

/-- All labels are counted through the true time-projected measure,
not separately capped (which would cost the number of points).
Any actual live state distribution with time-window cap A has
post-continuation cap A/2 by the earlier-delay sum. -/
theorem actual_release_occupancy_step {C:Set (Spatial 1)}(hC:IsCompact C)(w:RenewalPhase)
    (μ:Measure RenewalReleaseState){A:ℝ≥0∞}(hA:windowTimeCap w A μ)
    (hLive:∀ᵐs∂μ,s∈renewalReleaseLive C w):
    windowTimeCap w (A*(1/2)) (μ.bind (renewalCompactReleaseKernel C hC.isClosed w)):=by
  intro j
  apply Measure.le_iff.mpr
  intro B hB
  let K:=renewalCompactReleaseKernel C hC.isClosed w
  let E:=B∩actualRenewalWindow w j
  let g:ℝ→ℝ≥0∞:=E.indicator (fun _=>1)
  have hE:MeasurableSet E:=hB.inter (actualRenewalWindow_measurable w j)
  have hg:Measurable g:=measurable_const.indicator hE
  have hSupp:∀t,t∉actualRenewalWindow w j→g t=0:=by
    intro t ht
    have he:t∉E:=fun (h:t∈E)=>ht h.2
    exact indicator_of_notMem he _
  let F(s:RenewalReleaseState):ℝ≥0∞:=∫⁻q,g q.1∂K s
  have hTest:(Measure.map Prod.fst (μ.bind K)).restrict (actualRenewalWindow w j) B=∫⁻s,F s∂μ:=by
    calc
      _=(Measure.map Prod.fst (μ.bind K)) E:=Measure.restrict_apply hB
      _=∫⁻t,g t∂Measure.map Prod.fst (μ.bind K):=by unfold g;rw [lintegral_indicator_const hE,one_mul]
      _=∫⁻s,F s∂μ:=by
        rw [lintegral_map hg measurable_fst]
        change (∫⁻q,(g∘Prod.fst) q∂μ.bind K)=_
        rw [Measure.lintegral_bind (Kernel.measurable K).aemeasurable (hg.comp measurable_fst).aemeasurable]
        rfl
  have hUnion:∀ᵐs∂μ,s∈⋃i:ℤ,windowState w i:=hLive.mono (fun _ h=>actual_windowState_cover w h)
  have hFull: (∫⁻s,F s∂μ)=∫⁻s in ⋃i:ℤ,windowState w i,F s∂μ:=by
    have he:(⋃i:ℤ,windowState w i)=ᵐ[μ]univ:=hUnion.mono (fun s hs=>by simp [hs])
    rw [Measure.restrict_congr_set he,Measure.restrict_univ]
  rw [hTest,hFull,lintegral_iUnion (actual_windowState_measurable w) (actual_windowState_disjoint w)]
  have hZero:∀i:ℤ,j ≤ i →(∫⁻s in windowState w i,F s∂μ)=0:=by
    intro i hi
    apply lintegral_eq_zero_of_ae_eq_zero
    have hL:∀ᵐs∂μ.restrict (windowState w i),s∈renewalReleaseLive C w:=ae_restrict_of_ae hLive
    filter_upwards [hL,ae_restrict_mem (actual_windowState_measurable w i)] with s hs hI
    exact actual_renewal_earlier_test_zero hC w s hs.1 hI hi hg hSupp
  rw [earlierWindow_tsum j hZero]
  let c(n:ℕ):ℝ≥0∞:=steadyWindowCoefficient n
  have hRow:∀k:ℕ,(∫⁻s in windowState w (j-((k+1:ℕ):ℤ)),F s∂μ)≤
      c k * (A*ENNReal.ofReal (2/3:ℝ))*(∫⁻t,g t):=by
    intro k
    let i:ℤ:=j-((k+1:ℕ):ℤ)
    have hij:i < j :=by dsimp[i];omega
    have hEq:((j-i-1).toNat)=k:=by dsimp[i];omega
    let r(t:ℝ):ℝ≥0∞:=ENNReal.ofReal (√(renewalOnset w i+1-t))
    have hr:Measurable r:=ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp (measurable_const.sub measurable_id))
    have hL:∀ᵐs∂μ.restrict (windowState w i),s∈renewalReleaseLive C w:=ae_restrict_of_ae hLive
    have hDom:∀ᵐs∂μ.restrict (windowState w i),F s≤c k*r s.1*(∫⁻t,g t):=by
      filter_upwards [hL,ae_restrict_mem (actual_windowState_measurable w i)] with s hs hI
      have hB:=actual_renewal_window_transition_test hC w s hs.1 hI hij hg hSupp
      have hC:=actual_steady_window_coeff hij (show 0≤((renewalStateResidual w s):ℝ) from NNReal.coe_nonneg _)
      rw [hEq,actual_window_residual w i s hs.1 hI] at hC
      rw [actual_window_residual w i s hs.1 hI] at hB
      exact hB.trans (mul_le_mul_left hC _)
    change (∫⁻s in windowState w i,F s∂μ)≤_
    apply (lintegral_mono_ae hDom).trans
    have hcr:Measurable (fun s:RenewalReleaseState=>c k*r s.1):=measurable_const.mul (hr.comp measurable_fst)
    have hrF:Measurable (fun s:RenewalReleaseState=>r s.1):=hr.comp measurable_fst
    rw [lintegral_mul_const _ hcr,lintegral_const_mul _ hrF]
    apply mul_le_mul_left
    apply mul_le_mul_right
    exact (actual_windowTimeCap_integral w μ hA i hr).trans_eq (by rw [actual_window_sqrt_integral])
  calc
    _≤∑'k:ℕ,c k*(A*ENNReal.ofReal (2/3:ℝ))*(∫⁻t,g t):=ENNReal.tsum_le_tsum hRow
    _=(∑'k:ℕ,c k)*ENNReal.ofReal (2/3:ℝ)*A*(∫⁻t,g t):=by
      simp_rw [show ∀k:ℕ,c k*(A*ENNReal.ofReal (2/3:ℝ))*(∫⁻t,g t)=
        c k*(ENNReal.ofReal (2/3:ℝ)*(A*(∫⁻t,g t))) from fun k=>by ac_rfl]
      rw [ENNReal.tsum_mul_right];ac_rfl
    _≤(1/2:ℝ≥0∞)*A*(∫⁻t,g t):=mul_le_mul_left (mul_le_mul_left actual_steady_coeff_sum_bound _) _
    _=_:=by
      unfold g
      rw [lintegral_indicator_const hE,one_mul,Measure.smul_apply,Measure.restrict_apply hB]
      change (1/2:ℝ≥0∞)*A*volume E=(A*(1/2))*volume E
      ac_rfl

end Caloric.Actual
