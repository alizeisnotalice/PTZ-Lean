import Caloric.ActualPairMidpoint

/-! Whole accepted-output same-side dominance in the time variable.
The actual stopped frame at midpoint/target supplies independent
Wiener continuation. At midpoint reflection gives equality; at the
closed starting-side endpoint the first hit is immediate. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory

lemma pairSideExpect_closed_right {a:ℝ} (ha:0<a) (w:RenewalPhase)
    (s:RenewalReleaseState) (hs:s.2 0=a) (hClosed:¬renewalActualOpenAt s.1 w)
    {f:ℝ→ℝ≥0∞} (hf:Measurable f) :
    pairSideExpect a w false f s=f s.1 ∧ pairSideExpect a w true f s=0 := by
  let C:=symmetricPair a
  have hC:=symmetricPair_closed a
  have h0 : s.2∈C := Or.inl hs
  have he (p:SpatialPath 1) (hp:p 0=0) :
      renewalAcceptedRunTime C w (s,p)=0 ∧ renewalAcceptedRecord C w (s,p)=s := by
    have ht:=renewalAcceptedRun_zero_if_closed hC (v:=(s,p)) h0 hClosed hp
    have hR:=renewalAcceptedRecord_at_closed hC (z:=(s,p)) h0 hClosed hp
    exact ⟨ht,hR.2⟩
  have hRight : (fun p:SpatialPath 1=>pairSideTest a w false f (s,p))=ᵐ[wienerMeasure 1]fun _=>f s.1 := by
    filter_upwards [wiener_zero_ae (wienerLaw_actual 1)] with p hp
    obtain ⟨ht,hr⟩:=he p hp
    unfold pairSideTest
    rw [ht,hr]
    simp [hs]
  have hLeft : (fun p:SpatialPath 1=>pairSideTest a w true f (s,p))=ᵐ[wienerMeasure 1]fun _=>0 := by
    filter_upwards [wiener_zero_ae (wienerLaw_actual 1)] with p hp
    obtain ⟨ht,hr⟩:=he p hp
    unfold pairSideTest
    rw [ht,hr]
    have hn : s.2 0≠ -a := by rw [hs];linarith
    simp [hn]
  constructor
  · unfold pairSideExpect
    rw [lintegral_congr_ae hRight,lintegral_const,measure_univ,mul_one]
  · unfold pairSideExpect
    rw [lintegral_congr_ae hLeft,lintegral_zero]

def pairCutStateLaw (a:ℝ) (w:RenewalPhase) (s:RenewalReleaseState) : Measure (StopState 1) :=
  Measure.map (fun p=>(pairCutFrame a w s p).1)
    ((wienerMeasure 1).restrict {p:SpatialPath 1|pairCutTime a w s p≠⊤})

def pairCutAbsoluteState (s:ℝ) (q:StopState 1) : RenewalReleaseState := (s+(q.1:ℝ),q.2)

lemma pairCutAbsoluteState_measurable (s:ℝ) : Measurable (pairCutAbsoluteState s) :=
  (measurable_const.add (measurable_coe_nnreal_real.comp measurable_fst)).prodMk measurable_snd

theorem pairCut_expect_split {a:ℝ} (w:RenewalPhase) (s:RenewalReleaseState)
    (hs:renewalStateST s∈pairRightCut a w)
    (side:Bool) {f:ℝ→ℝ≥0∞} (hf:Measurable f) :
    pairSideExpect a w side f s=
      ∫⁻ q,pairSideExpect a w side f (pairCutAbsoluteState s.1 q) ∂pairCutStateLaw a w s := by
  let P:=wienerMeasure 1
  let S: Set (SpatialPath 1):={p|pairCutTime a w s p≠⊤}
  let R:=P.restrict S
  let F:=pairSideTest a w side f∘pairCutFutureState s.1
  let G:=pairCutFrame a w s
  have hS : MeasurableSet S := finiteExitSet_measurable (pairRightCut_open a w) _
  have hF : Measurable F := (pairSideTest_measurable a w side hf).comp (pairCutFutureState_measurable _)
  have hG := pairCutFrame_measurable a w s
  have hLaw : Measure.map G R=(pairCutStateLaw a w s).prod P := by
    exact actual_stopped_full_frame_finite_law (wienerLaw_actual 1) (pairRightCut_open a w)
      (pairRightCut_compl_nonempty a w) hs s.2
  unfold pairSideExpect
  simp_rw [pairCut_test_restart a w s _ side f]
  rw [lintegral_indicator hS]
  change (∫⁻ p,F (G p) ∂R)=_
  rw [←lintegral_map hF hG,hLaw,lintegral_prod _ hF.aemeasurable]
  rfl

theorem pairCut_state_type_ae {a:ℝ} (ha:0<a) (w:RenewalPhase)
    (s:RenewalReleaseState) (hs:renewalStateST s∈pairRightCut a w) :
    ∀ᵐ q ∂pairCutStateLaw a w s,
      q.2=0 ∨ q.2 0=a ∧ ¬renewalActualOpenAt (pairCutAbsoluteState s.1 q).1 w := by
  let F:SpatialPath 1→StopState 1:=fun p=>(pairCutFrame a w s p).1
  have hF : Measurable F := (pairCutFrame_measurable a w s).fst
  have hOpen : MeasurableSet {q:StopState 1|renewalActualOpenAt (pairCutAbsoluteState s.1 q).1 w} := by
    exact (((pairCutAbsoluteState_measurable s.1).fst).prodMk measurable_const)
      renewalActualOpenAt_joint_measurable
  have hS : MeasurableSet {q:StopState 1|q.2=0∨q.2 0=a∧
      ¬renewalActualOpenAt (pairCutAbsoluteState s.1 q).1 w} := by
    exact (measurableSet_eq_fun measurable_snd measurable_const).union
      ((measurableSet_eq_fun ((PiLp.continuous_apply 2 _ 0).measurable.comp measurable_snd)
        measurable_const).inter hOpen.compl)
  unfold pairCutStateLaw
  rw [ae_map_iff hF.aemeasurable hS]
  filter_upwards [ae_restrict_mem (finiteExitSet_measurable (pairRightCut_open a w) (renewalStateST s)),
    ae_mono Measure.restrict_le_self (wiener_zero_ae (wienerLaw_actual 1))] with p hp hz
  exact pairCut_exit_type ha w s hs p hz hp

/-- Exact inequality of the original time marginals: for arbitrary
Borel nonnegative f and a state at the right point, the accepted
same-side output dominates the opposite-side output. -/
theorem actual_pair_same_side_dominates {a:ℝ} (ha:0<a) (w:RenewalPhase)
    (s:RenewalReleaseState) (hs:s.2 0=a) {f:ℝ→ℝ≥0∞} (hf:Measurable f) :
    pairSideExpect a w true f s≤pairSideExpect a w false f s := by
  by_cases hOpen:renewalActualOpenAt s.1 w
  · have hCut : renewalStateST s∈pairRightCut a w := ⟨Or.inr hOpen,by change 0<s.2 0; rw [hs]; exact ha⟩
    rw [pairCut_expect_split w s hCut true hf,pairCut_expect_split w s hCut false hf]
    apply lintegral_mono_ae
    filter_upwards [pairCut_state_type_ae ha w s hCut] with q hq
    rcases hq with hq|⟨hq,hClosed⟩
    · have h:=actual_pair_midpoint_equal a w hf (pairCutAbsoluteState s.1 q).1
      have he : pairCutAbsoluteState s.1 q=((pairCutAbsoluteState s.1 q).1,0) := Prod.ext rfl hq
      rw [he]
      exact h.symm.le
    · obtain ⟨hR,hL⟩:=pairSideExpect_closed_right ha w (pairCutAbsoluteState s.1 q) hq hClosed hf
      rw [hR,hL]
      exact zero_le
  · obtain ⟨hR,hL⟩:=pairSideExpect_closed_right ha w s hs hOpen hf
    rw [hR,hL]
    exact zero_le

end Caloric.Actual
