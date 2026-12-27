import Caloric.ActualDeterministicHitContinuation
import Caloric.ActualAllPoleBackwardBlock
import Caloric.ActualRegularExitConcentration
import Caloric.ActualFreeHeatContinuous
import Caloric.ActualAdjointEssentialLimit
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Continuity of the literal first-exit law from interior poles
of bounded-time open domains. The aligned fixed absolute clock gives
a common true Borel future test, and actual deterministic Markov
compares the free continuation to original exit up to early-exit mass.
This gives weak continuity without assuming stochastic PDE regularity.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1600000

theorem actualPhysicalHitKernel_event_le_one {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (z:SpaceTime n){B:Set (SpaceTime n)}(hB:MeasurableSet B):
    actualPhysicalHitKernel hΩ z B≤1:=by
  rw [actualPhysicalHitKernel_apply hΩ z hB]
  exact (measure_mono (subset_univ _)).trans_eq measure_univ

def actualFreeContinuationEvent {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (z:SpaceTime n)(u:ℝ≥0)(B:Set (SpaceTime n)):ℝ≥0∞:=
  ∫⁻y,actualPhysicalHitKernel hΩ (actualAdvanceTime z u y) B*actualHeatDensity z.1 y u∂volume

theorem actualFreeContinuation_compare {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty)(z:SpaceTime n){u:ℝ≥0}(hu:0<u){B:Set (SpaceTime n)}(hB:MeasurableSet B):
    let q:=wienerMeasure n {p|exitTime .forward Ω z p≤(u:ℝ≥0∞)}
    actualPhysicalHitKernel hΩ z B≤actualFreeContinuationEvent hΩ z u B+q∧
      actualFreeContinuationEvent hΩ z u B≤actualPhysicalHitKernel hΩ z B+q:=by
  intro q
  let P:=wienerMeasure n
  let S:Set (SpatialPath n):={p|(u:ℝ≥0∞)<exitTime .forward Ω z p}
  let g:Spatial n→ℝ≥0∞:=fun y=>actualPhysicalHitKernel hΩ (actualAdvanceTime z u y) B
  have hg:Measurable g:=(Kernel.measurable_coe _ hB).comp (actualAdvanceTime_measurable z u)
  have hG(y:Spatial n):g y≤1:=actualPhysicalHitKernel_event_le_one hΩ _ hB
  let F:Measure (Spatial n):=volume.withDensity (fun y=>actualHeatDensity z.1 y u)
  let K:=killedPositionLaw .forward Ω (z,u)
  let R:Measure (Spatial n):=Measure.map (physicalPos z.1 u) (P.restrict Sᶜ)
  have hMe:MeasurableSet S:=measurableSet_lt measurable_const (exitTime_measurable hΩ z)
  have hPos:=physicalPos_variable_measurable (n:=n) z.1
    (show Measurable (fun _:SpatialPath n=>u) from measurable_const)
  have hSplit:F=K+R:=by
    unfold F actualHeatDensity
    rw [←freePosition_heatLaw (wienerLaw_actual n) z.1 hu]
    change Measure.map (physicalPos z.1 u) P=Measure.map (physicalPos z.1 u) (P.restrict S)+R
    rw [←Measure.map_add _ _ hPos,Measure.restrict_add_restrict_compl hMe]
  have hR:R univ=q:=by
    unfold R
    rw [Measure.map_apply hPos MeasurableSet.univ,preimage_univ,Measure.restrict_apply_univ]
    congr 1
    ext p
    simp [S,not_lt]
  have hL:actualDelayedHitLaw Ω z u B=∫⁻y,g y∂K:=
    actualDelayedHit_eval hΩ hC z u hB
  have hF:actualFreeContinuationEvent hΩ z u B=∫⁻y,g y∂F:=by
    unfold F actualFreeContinuationEvent
    rw [lintegral_withDensity_eq_lintegral_mul _ (actualHeatDensity_measurable z.1 u) hg]
    apply lintegral_congr
    intro y
    exact mul_comm _ _
  have hFR:actualFreeContinuationEvent hΩ z u B=
      actualDelayedHitLaw Ω z u B+∫⁻y,g y∂R:=by
    rw [hF,hSplit,lintegral_add_measure,hL]
  have hPay:actualPhysicalHitKernel hΩ z B≤actualDelayedHitLaw Ω z u B+q:=by
    rw [actualPhysicalHitKernel_apply hΩ z hB,actualDelayedHit_apply hΩ z u hB]
    let A:Set (SpatialPath n):={p|(u:ℝ≥0∞)<exitTime .forward Ω z p∧
      exitTime .forward Ω z p≠⊤∧actualPhysicalExitRecord Ω (z,p)∈B}
    let D:Set (SpatialPath n):={p|exitTime .forward Ω z p≤(u:ℝ≥0∞)}
    refine (measure_mono (t:=A∪D) ?_).trans (measure_union_le A D)
    rintro p ⟨hFin,hIn⟩
    by_cases h:(u:ℝ≥0∞)<exitTime .forward Ω z p
    · exact Or.inl ⟨h,hFin,hIn⟩
    · exact Or.inr (le_of_not_gt h)
  have hRem:(∫⁻y,g y∂R)≤q:=by
    calc
      _≤∫⁻y:Spatial n,1∂R:=lintegral_mono hG
      _=_:=by rw [lintegral_const,one_mul,hR]
  constructor
  · refine hPay.trans ?_
    rw [hFR]
    exact add_le_add (le_self_add) le_rfl
  · rw [hFR]
    exact add_le_add (actualDelayedHitLaw_le hΩ z u B) hRem

/-- One uniform genuine past event controls early exits from all
nearby poles with sufficiently short elapsed time. -/
theorem actualInterior_early_uniform {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (z:SpaceTime n)(hz:z∈Ω){ε:ℝ≥0∞}(hε:0<ε)(hε1:ε<1):
    ∃(R:ℝ)(δ:ℝ≥0),0<R∧0<δ∧
      ∀w:SpaceTime n,dist w z<R→∀s≤δ,
        wienerMeasure n {p|exitTime .forward Ω w p≤(s:ℝ≥0∞)}≤ε:=by
  obtain ⟨r,hr,hBall⟩:=Metric.isOpen_iff.mp hΩ z hz
  have hSmall:1-ε<1:=by
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hε.ne'
  obtain ⟨δ,hδ,hStay⟩:=actual_ball_no_exit_high .forward z (half_pos hr) hSmall
  let A:Set (SpatialPath n):={p|(δ:ℝ≥0∞)<exitTime .forward (ball z (r/2)) z p}
  have hA:MeasurableSet A:=measurableSet_lt measurable_const (exitTime_measurable isOpen_ball z)
  have hComp:wienerMeasure n Aᶜ≤ε:=by
    rw [measure_compl hA (measure_ne_top _ _),measure_univ]
    exact (tsub_le_iff_right.mpr (by
      have hh:1≤wienerMeasure n A+ε:=(tsub_le_iff_right.mp hStay.le)
      simpa [add_comm] using hh))
  refine ⟨r/2,δ,half_pos hr,hδ,?_⟩
  intro w hw s hs
  apply (measure_mono (t:=Aᶜ) ?_).trans hComp
  intro p hp hA'
  obtain ⟨u,hu,hHit⟩:=(exitTime_le_iff_hit hΩ w p s).1 hp
  have hU:(u:ℝ≥0∞)<exitTime .forward (ball z (r/2)) z p:=
    (ENNReal.coe_le_coe.mpr (hu.trans hs)).trans_lt hA'
  have hInside:trajectory .forward z p u∈ball z (r/2):=
    trajectory_before_exit_mem isOpen_ball hU
  have hTri:=dist_triangle (trajectory .forward w p u) (trajectory .forward z p u) z
  rw [trajectory_start_dist] at hTri
  exact hHit (hBall (hTri.trans_lt (by
    change dist (trajectory .forward z p u) z<r/2 at hInside
    linarith)))

theorem actual_forward_interior_event_liminf {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty)(z:SpaceTime n)(hz:z∈Ω)(zj:ℕ→SpaceTime n)(hConv:Tendsto zj atTop (𝓝 z))
    {B:Set (SpaceTime n)}(hB:MeasurableSet B):
    actualPhysicalHitKernel hΩ z B≤liminf (fun j=>actualPhysicalHitKernel hΩ (zj j) B) atTop:=by
  let μ(w:SpaceTime n):ℝ≥0∞:=actualPhysicalHitKernel hΩ w B
  have hμ(w:SpaceTime n):μ w≤1:=actualPhysicalHitKernel_event_le_one hΩ w hB
  change μ z≤liminf (fun j=>μ (zj j)) atTop
  apply le_of_forall_lt
  intro a0 ha0
  obtain ⟨a,haA,ha⟩:=exists_between ha0
  have haT:a≠⊤:=ne_top_of_lt (ha.trans_le (hμ z))
  have hμT:μ z≠⊤:=ne_top_of_le_ne_top ENNReal.one_ne_top (hμ z)
  have hgap:a.toReal<(μ z).toReal:=ENNReal.toReal_strict_mono hμT ha
  let e:ℝ:=( (μ z).toReal-a.toReal)/4
  have he:0<e:=by unfold e;linarith
  have hμR:(μ z).toReal≤1:=by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hμ z)
  have he1:e<1:=by unfold e;linarith [ENNReal.toReal_nonneg (a:=a)]
  let ε:=ENNReal.ofReal e
  have hε:0<ε:=ENNReal.ofReal_pos.mpr he
  have hε1:ε<1:=by rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.2 he1
  obtain ⟨R,δ,hR,hδ,hUniform⟩:=actualInterior_early_uniform hΩ z hz hε hε1
  let u₀:=δ/2
  have hu₀:0<u₀:=half_pos hδ
  let S:=clockTime .forward (timeValue z.2) u₀
  let u(j:ℕ):ℝ≥0:=alignedLag .forward S (timeValue (zj j).2)
  have hu:Tendsto u atTop (𝓝 u₀):=by
    have h:=(alignedLag_continuous .forward S).continuousAt.tendsto.comp
      (continuous_timeValue.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hConv))
    rwa [show alignedLag .forward S (timeValue z.2)=u₀ from alignedLag_at_start _ _ _] at h
  have hx:Tendsto (fun j=>(zj j).1) atTop (𝓝 z.1):=continuous_fst.continuousAt.tendsto.comp hConv
  have hUp:∀ᶠj in atTop,0<u j∧u j≤δ∧dist (zj j) z<R:=by
    filter_upwards [hu.eventually (lt_mem_nhds hu₀),hu.eventually (gt_mem_nhds (half_lt_self hδ)),
      hConv.eventually (ball_mem_nhds z hR)] with j hj hj' hj''
    exact ⟨hj,hj'.le,hj''⟩
  let g(y:Spatial n):ℝ≥0∞:=μ (y,timeMake S)
  have hg:Measurable g:=(Kernel.measurable_coe _ hB).comp (measurable_id.prodMk measurable_const)
  have hG(y:Spatial n):g y≤1:=hμ _
  let A:=∫⁻y,g y*actualHeatDensity z.1 y u₀∂volume
  let A_j(j:ℕ):ℝ≥0∞:=∫⁻y,g y*actualHeatDensity (zj j).1 y (u j)∂volume
  have hFat:A≤liminf A_j atTop:=actualFreeHeat_fatou _ u hx hu hu₀ g hg hG
  have hA:μ z≤A+ε:=by
    have h:=actualFreeContinuation_compare hΩ hC z hu₀ hB
    exact h.1.trans (add_le_add le_rfl (hUniform _ (by simpa using hR) _ ((half_lt_self hδ).le)))
  have hAj:∀ᶠj in atTop,A_j j≤μ (zj j)+ε:=by
    filter_upwards [hUp] with j hj
    have h:=actualFreeContinuation_compare hΩ hC (zj j) hj.1 hB
    have hEq:A_j j=actualFreeContinuationEvent hΩ (zj j) (u j) B:=by
      have hS:=alignedLag_clock .forward S (timeValue (zj j).2) hj.1
      unfold A_j g μ actualFreeContinuationEvent actualAdvanceTime
      rw [hS]
    rw [hEq]
    exact h.2.trans (add_le_add le_rfl (hUniform _ hj.2.2 _ hj.2.1))
  have hMargin:a+ε+ε<μ z:=by
    rw [←ENNReal.ofReal_toReal haT,←ENNReal.ofReal_toReal hμT]
    unfold ε
    rw [←ENNReal.ofReal_add (by positivity) he.le,←ENNReal.ofReal_add (by positivity) he.le]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [ENNReal.toReal_nonneg (a:=a)])).2
      (by unfold e;linarith)
  have hStrong:a+ε<A:=by
    by_contra! h
    exact not_lt_of_ge (hA.trans (add_le_add h le_rfl)) hMargin
  have hL:(a+ε)<liminf A_j atTop:=hStrong.trans_le hFat
  have hEv:∀ᶠj in atTop,a+ε<A_j j:=eventually_lt_of_lt_liminf hL isBounded_ge_of_bot
  have hLow:∀ᶠj in atTop,a≤μ (zj j):=by
    filter_upwards [hEv,hAj] with j hj hj'
    by_contra! h
    exact not_lt_of_ge (hj'.trans (add_le_add h.le le_rfl)) hj
  exact haA.trans_le (le_liminf_of_le isCobounded_ge_of_top hLow)

theorem actual_forward_interior_exit_test {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty){a b:ℝ}(hab:a<b)(hTime:∀w∈Ω,timeValue w.2∈Ioo a b)
    (z:SpaceTime n)(hz:z∈Ω)(zj:ℕ→SpaceTime n)(hInside:∀j,zj j∈Ω)
    (hConv:Tendsto zj atTop (𝓝 z))(φ:SpaceTime n→ᵇℝ):
    Tendsto (fun j=>∫w,φ w∂caloricMeasure (wienerMeasure n) .forward Ω (zj j)) atTop
      (𝓝 (∫w,φ w∂caloricMeasure (wienerMeasure n) .forward Ω z)):=by
  let μ(j:ℕ):ProbabilityMeasure (SpaceTime n):=
    ⟨caloricMeasure (wienerMeasure n) .forward Ω (zj j),
      caloricMeasure_probability_of_time_width (wienerLaw_actual n) hΩ hab hTime .forward (hInside j)⟩
  let ν:ProbabilityMeasure (SpaceTime n):=
    ⟨caloricMeasure (wienerMeasure n) .forward Ω z,
      caloricMeasure_probability_of_time_width (wienerLaw_actual n) hΩ hab hTime .forward hz⟩
  have h:Tendsto μ atTop (𝓝 ν):=by
    apply tendsto_of_forall_isOpen_le_liminf_nat'
    intro G hG
    change caloricMeasure (wienerMeasure n) .forward Ω z G≤
      liminf (fun j=>caloricMeasure (wienerMeasure n) .forward Ω (zj j) G) atTop
    simp_rw [←actualPhysicalHitKernel_caloric hΩ]
    exact actual_forward_interior_event_liminf hΩ hC z hz zj hConv hG.measurableSet
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h φ

theorem actual_backward_interior_event_liminf {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty)(z:SpaceTime n)(hz:z∈Ω)(zj:ℕ→SpaceTime n)(hConv:Tendsto zj atTop (𝓝 z))
    {B:Set (SpaceTime n)}(hB:MeasurableSet B):
    caloricMeasure (wienerMeasure n) .backward Ω z B≤
      liminf (fun j=>caloricMeasure (wienerMeasure n) .backward Ω (zj j) B) atTop:=by
  let V:=timeReflect '' Ω
  let D:=timeReflect '' B
  have hV:IsOpen V:=by
    unfold V
    rw [actual_timeReflect_image_eq_preimage]
    exact hΩ.preimage timeReflect_isometry.continuous
  have hVC:Vᶜ.Nonempty:=by
    obtain ⟨v,hv⟩:=hC
    refine ⟨timeReflect v,?_⟩
    unfold V
    rw [actual_timeReflect_image_eq_preimage]
    change timeReflect (timeReflect v)∉Ω
    rwa [timeReflect_involutive]
  have hD:MeasurableSet D:=by
    unfold D
    rw [actual_timeReflect_image_eq_preimage]
    exact timeReflect_isometry.continuous.measurable hB
  have hEq(w:SpaceTime n):actualPhysicalHitKernel hV (timeReflect w) D=
      caloricMeasure (wienerMeasure n) .backward Ω w B:=by
    rw [actualPhysicalHitKernel_caloric,show V=timeReflect '' Ω from rfl]
    have h:=reflection_caloricMeasure (wienerMeasure n) .backward hΩ w
    change caloricMeasure (wienerMeasure n) .forward (timeReflect '' Ω) (timeReflect w)=_ at h
    rw [h,Measure.map_apply timeReflect_isometry.continuous.measurable hD]
    change caloricMeasure (wienerMeasure n) .backward Ω w
      (timeReflect ⁻¹' (timeReflect '' B))=_
    rw [timeReflect_involutive.injective.preimage_image]
  simp_rw [←hEq]
  exact actual_forward_interior_event_liminf hV hVC (timeReflect z) (mem_image_of_mem _ hz)
    (fun j=>timeReflect (zj j)) (timeReflect_isometry.continuous.continuousAt.tendsto.comp hConv) hD

theorem actual_backward_interior_exit_test {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty){a b:ℝ}(hab:a<b)(hTime:∀w∈Ω,timeValue w.2∈Ioo a b)
    (z:SpaceTime n)(hz:z∈Ω)(zj:ℕ→SpaceTime n)(hInside:∀j,zj j∈Ω)
    (hConv:Tendsto zj atTop (𝓝 z))(φ:SpaceTime n→ᵇℝ):
    Tendsto (fun j=>∫w,φ w∂caloricMeasure (wienerMeasure n) .backward Ω (zj j)) atTop
      (𝓝 (∫w,φ w∂caloricMeasure (wienerMeasure n) .backward Ω z)):=by
  let μ(j:ℕ):ProbabilityMeasure (SpaceTime n):=
    ⟨caloricMeasure (wienerMeasure n) .backward Ω (zj j),
      caloricMeasure_probability_of_time_width (wienerLaw_actual n) hΩ hab hTime .backward (hInside j)⟩
  let ν:ProbabilityMeasure (SpaceTime n):=
    ⟨caloricMeasure (wienerMeasure n) .backward Ω z,
      caloricMeasure_probability_of_time_width (wienerLaw_actual n) hΩ hab hTime .backward hz⟩
  have h:Tendsto μ atTop (𝓝 ν):=by
    apply tendsto_of_forall_isOpen_le_liminf_nat'
    intro G hG
    exact actual_backward_interior_event_liminf hΩ hC z hz zj hConv hG.measurableSet
  exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h φ


end Caloric.Actual
