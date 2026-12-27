import Caloric.ActualStaticLateTest
import Caloric.ActualRenewalReleaseFrame
import Caloric.ActualJitterExpectation

/-! Actual continuation kernel's scalar late-time marginal, without
choosing a pointwise-in-age density representative. The bound holds
for every Borel receiving test and every live source spatial point,
so arbitrary label weights can be integrated against it. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter Real MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 1000000

def actualRenewalWindow (w:RenewalPhase)(j:ℤ):Set ℝ:=Ioo (renewalOnset w j) (renewalOnset w j+1)

lemma actualRenewalWindow_measurable (w:RenewalPhase)(j:ℤ):MeasurableSet (actualRenewalWindow w j):=measurableSet_Ioo

lemma actualRenewalWindow_disjoint (w:RenewalPhase):Pairwise (Disjoint on actualRenewalWindow w):=by
  intro i j hne
  apply Set.disjoint_left.mpr
  intro t hi hj
  rcases lt_or_gt_of_ne hne with hij|hji
  · have h:=palmOnset_gap w.1 hij
    have hN:(1:ℝ)≤(j:ℝ)-(i:ℝ):=by exact_mod_cast (show (1:ℤ) ≤ j-i by omega)
    change renewalOnset w i<t∧t<renewalOnset w i+1 at hi
    change renewalOnset w j<t∧t<renewalOnset w j+1 at hj
    unfold renewalOnset at hi hj
    linarith
  · have h:=palmOnset_gap w.1 hji
    have hN:(1:ℝ)≤(i:ℝ)-(j:ℝ):=by exact_mod_cast (show (1:ℤ) ≤ i-j by omega)
    change renewalOnset w i<t∧t<renewalOnset w i+1 at hi
    change renewalOnset w j<t∧t<renewalOnset w j+1 at hj
    unfold renewalOnset at hi hj
    linarith

lemma actualRenewalWindow_union (w:RenewalPhase):{t|renewalActualOpenAt t w}=⋃j:ℤ,actualRenewalWindow w j:=rfl

/-- At any actual time in a fixed open window, the physical
closure is exactly onset+1, not an independently sampled time. -/
lemma actual_window_residual {C:Set (Spatial 1)}(w:RenewalPhase)(j:ℤ)(s:RenewalReleaseState)
    (hs:s.2∈C)(ht:s.1∈actualRenewalWindow w j):
    ((renewalStateResidual w s):ℝ)=renewalOnset w j+1-s.1:=by
  have hLive:s∈renewalReleaseLive C w:=⟨hs,by change s.1∈clockOpenWindows 1 (renewalOnset w);exact mem_iUnion.mpr ⟨j,ht⟩⟩
  have hCycle:palmCycle w.1 (w.2+s.1)=j:=by
    apply (palmCycle_eq_iff _ _ _).mpr
    change renewalOnset w j<s.1∧s.1<renewalOnset w j+1 at ht
    unfold renewalOnset at ht
    have hGap:=renewalGap_ge w.1 j
    rw [palmOnset_succ]
    constructor <;> linarith
  rw [renewalStateResidual_exact hLive]
  unfold renewalResidualOpen renewalHistory renewalOnset renewalPastView renewalPhaseShift
  rw [hCycle]
  unfold renewalBranch
  ring

lemma actual_older_window_age (w:RenewalPhase){i j:ℤ}(hij:i<j){t:ℝ}(ht:t∈actualRenewalWindow w j):
    25*((j-i):ℝ)≤t-(renewalOnset w i+1):=by
  have h:=palmOnset_gap w.1 hij
  have hN:(1:ℝ)≤(j:ℝ)-(i:ℝ):=by exact_mod_cast (show (1:ℤ) ≤ j-i by omega)
  change renewalOnset w j<t∧t<renewalOnset w j+1 at ht
  unfold renewalOnset at ht⊢
  linarith

/-- Conditional source placement integrated by the true full
Brownian closure frame, with exact Gaussian absolute displacement
mean and the actual late static law. -/
theorem actual_late_release_test {C:Set (Spatial 1)}(hC:IsCompact C)
    {x:Spatial 1}(hx:x∈C){h R:ℝ≥0}(hh:0<h)(hR:0<R)
    {g:ℝ→ℝ≥0∞}(hg:Measurable g)(hSupp:∀t,t<(R:ℝ)→g t=0):
    (∫⁻p,staticLateContactTest C (physicalPos x h p) g (spatialPathShift h p)∂wienerMeasure 1)
      ≤ENNReal.ofReal (32*√(h:ℝ)/(√π*(R:ℝ)^(3/2:ℝ)))*(∫⁻t,g t):=by
  let P:=wienerMeasure 1
  let U:SpatialPath 1→StopFrame 1:=fun p=>actualFrame x p h
  let V:SpatialPath 1→StopState 1:=fun p=>actualState x p h
  let G(v:Spatial 1×SpatialPath 1):=staticGroupTest C C v.1 g v.2
  let H(w:StopFrame 1):Spatial 1×SpatialPath 1:=(w.1.2,w.2)
  let J:=G∘H
  have hG:Measurable G:=staticGroupTest_joint_measurable hC.isClosed hC.isClosed.measurableSet hg
  have hH:Measurable H:=measurable_fst.snd.prodMk measurable_snd
  have hJ:Measurable J:=hG.comp hH
  have hU:Measurable U:=(actualFrame_joint_continuous x).measurable.comp (measurable_id.prodMk measurable_const)
  have hV:Measurable V:=(actualState_joint_continuous x).measurable.comp (measurable_id.prodMk measurable_const)
  have hLaw:Measure.map U P=(Measure.map V P).prod P:=by
    have H:=deterministic_full_frame_law (wienerLaw_actual 1) x h (A:=univ) MeasurableSet.univ
    simpa only [preimage_univ,Measure.restrict_univ] using H
  simp_rw [staticLateContactTest_eq_group hC.isClosed]
  change (∫⁻p,J (U p)∂P)≤_
  let F(y:Spatial 1):=∫⁻p,G (y,p)∂P
  have hF:Measurable F:=hG.lintegral_prod_right'
  rw [←lintegral_map hJ hU,hLaw,lintegral_prod _ hJ.aemeasurable]
  change (∫⁻v,(F∘Prod.snd) v∂Measure.map V P)≤_
  rw [lintegral_map (hF.comp measurable_snd) hV]
  calc
    _≤∫⁻p,ENNReal.ofReal (16*|(renewalReleasePole x h p).1 0-x 0| / ((R:ℝ)^(3/2:ℝ)))*(∫⁻t,g t)∂P:=
      lintegral_mono (fun p=>by
        change (∫⁻q,staticGroupTest C C (physicalPos x h p) g q∂P)≤
          ENNReal.ofReal (16*|(physicalPos x h p) 0-x 0|/((R:ℝ)^(3/2:ℝ)))*(∫⁻t,g t)
        simp_rw [←staticLateContactTest_eq_group hC.isClosed]
        exact actual_static_late_test_bound hC hx (physicalPos x h p) hR hg hSupp)
    _=_:=by
      have hI:Integrable (fun p:SpatialPath 1=>16*|(renewalReleasePole x h p).1 0-x 0| / ((R:ℝ)^(3/2:ℝ))) P:=
        ((renewalReleasePlacement_abs_integrable x h).const_mul _).div_const _
      have hMeas:Measurable (fun p:SpatialPath 1=>ENNReal.ofReal (16*|(renewalReleasePole x h p).1 0-x 0| / ((R:ℝ)^(3/2:ℝ)))):=
        ENNReal.measurable_ofReal.comp (by
          change Measurable (fun p:SpatialPath 1=>16*|(physicalPos x h p) 0-x 0| / ((R:ℝ)^(3/2:ℝ)))
          exact ((continuous_abs.measurable.comp ((physical_coordinate_measurable x h).sub_const _)).const_mul _).div_const _)
      rw [lintegral_mul_const _ hMeas,←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _=>by positivity),
        MeasureTheory.integral_div,MeasureTheory.integral_const_mul]
      change ENNReal.ofReal ((16*(∫p:SpatialPath 1,|(physicalPos x h p) 0-x 0|∂P))/((R:ℝ)^(3/2:ℝ)))*(∫⁻t,g t)=_
      rw [actual_gaussian_release_mean hh x]
      congr 2;ring

/-- The original actual continuation is restricted to the open
receiving windows. For an arbitrary nonnegative test supported
in one later window, its time marginal is bounded as an ENTIRE
measure: this avoids pointwise density versions varying with source. -/
theorem actual_renewal_window_transition_test {C:Set (Spatial 1)}(hC:IsCompact C)
    (w:RenewalPhase)(s:RenewalReleaseState)(hx:s.2∈C){i j:ℤ}(hi:s.1∈actualRenewalWindow w i)(hij:i<j)
    {g:ℝ→ℝ≥0∞}(hg:Measurable g)(hSupp:∀t,t∉actualRenewalWindow w j→g t=0):
    (∫⁻q,g q.1∂renewalCompactReleaseKernel C hC.isClosed w s)≤
      ENNReal.ofReal (32*√((renewalStateResidual w s):ℝ)/(√π*(25*((j-i):ℝ))^(3/2:ℝ)))*(∫⁻t,g t):=by
  let h:=renewalStateResidual w s
  let R:ℝ≥0:=Real.toNNReal (25*((j-i):ℝ))
  have hRreal:0<25*((j-i):ℝ):=by
    have H:0<(j:ℝ)-(i:ℝ):=sub_pos.mpr (by exact_mod_cast hij)
    exact mul_pos (by norm_num) H
  have hR:0<R:=Real.toNNReal_pos.2 hRreal
  have hRc:(R:ℝ)=25*((j-i):ℝ):=Real.coe_toNNReal _ hRreal.le
  have hLive:s∈renewalReleaseLive C w:=⟨hx,by change s.1∈clockOpenWindows 1 (renewalOnset w);exact mem_iUnion.mpr ⟨i,hi⟩⟩
  have hh:0<h:=(renewalStateResidual_pos_le_one hLive).1
  let g' (r:ℝ):=g (s.1+(h:ℝ)+r)
  have hg':Measurable g':=hg.comp (measurable_const.add measurable_id)
  have hSupp':∀r,r<(R:ℝ)→g' r=0:=by
    intro r hr
    apply hSupp
    intro hIn
    have hAge:=actual_older_window_age w hij hIn
    rw [hRc] at hr
    have he:((h:ℝ≥0):ℝ)=renewalOnset w i+1-s.1:=actual_window_residual w i s hx hi
    linarith [he]
  have hInt:(∫⁻r,g' r)=∫⁻t,g t:=by
    let H:=measurePreserving_add_left (volume:Measure ℝ) (s.1+(h:ℝ))
    calc
      _=∫⁻t,g t∂Measure.map (fun r:ℝ=>s.1+(h:ℝ)+r) volume:=(lintegral_map hg H.measurable).symm
      _=_:=by rw [H.map_eq]
  have hK:=renewalCompactReleaseKernel_as_map hC.isClosed w s
  let Q(p:SpatialPath 1):RenewalReleaseState:=renewalStateNext C w (s,p)
  let A:Set (SpatialPath 1):=Prod.mk s ⁻¹'renewalStateContinue C w
  have hQ:Measurable Q:=(renewalStateNext_measurable hC.isClosed w).comp (measurable_const.prodMk measurable_id)
  have hA:MeasurableSet A:=(measurable_const.prodMk measurable_id) (renewalStateContinue_measurable hC.isClosed w)
  rw [hK]
  change (∫⁻q,(g∘Prod.fst) q∂Measure.map Q ((wienerMeasure 1).restrict A))≤_
  rw [lintegral_map (hg.comp measurable_fst) hQ,←lintegral_indicator hA]
  calc
    _≤∫⁻p,staticLateContactTest C (physicalPos s.2 h p) g' (spatialPathShift h p)∂wienerMeasure 1:=by
      apply lintegral_mono;intro p
      by_cases hp:(s,p)∈renewalStateContinue C w
      · have hpA:p∈A:=hp
        rw [indicator_of_mem hpA]
        change g (Q p).1≤staticLateContactTest C (physicalPos s.2 h p) g' (spatialPathShift h p)
        unfold staticLateContactTest
        have hT:renewalCompactReturnTime C (physicalPos s.2 h p,timeMake 0) (spatialPathShift h p)≠⊤:=hp.2.1
        rw [if_pos hT];rfl
      · have hpA:p∉A:=hp
        rw [indicator_of_notMem hpA];exact zero_le
    _≤_:=by
      simpa only [hRc,hInt] using actual_late_release_test hC hx hh hR hg' hSupp'

end Caloric.Actual
