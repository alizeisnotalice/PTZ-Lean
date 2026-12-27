import Caloric.ActualRegularExitTime
import Caloric.ActualPositivePastHit

/-! Genuine deterministic-time conditional failure budget on the
actual Brownian past, used for complete inward-facing time strips.
Unlike a first exit from the domain, this test can start at an
already exterior boundary point. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1500000

theorem actual_delayed_failure_past_budget {n:ℕ}{c:Clock}{D:Set (SpaceTime n)}
    (hD:IsClosed D)(z:SpaceTime n)(s v:ℝ≥0)
    {A:Set (CoordinatePast n s)}(hA:MeasurableSet A){q:ℝ≥0∞}
    (hQ:∀y:Spatial n,q≤wienerMeasure n
      {p|exitTime c Dᶜ (y,timeMake (clockTime c (timeValue z.2) s)) p≤(v:ℝ≥0∞)}):
    wienerMeasure n ((coordPast s ⁻¹' A)∩(actualCompactLagHit c Dᶜ z s (s+v))ᶜ)≤
      (1-q)*wienerMeasure n (coordPast s ⁻¹' A):=by
  let P:=wienerMeasure n
  let H:=coordPast s ⁻¹' A
  let R:=P.restrict H
  let F(p:SpatialPath n):=actualFrame z.1 p s
  let V(p:SpatialPath n):=actualState z.1 p s
  let E:Set (StopFrame n):={w|exitTime c Dᶜ (w.1.2,timeMake (clockTime c (timeValue z.2) s)) w.2≤(v:ℝ≥0∞)}
  let G(w:StopFrame n):SpaceTime n×SpatialPath n:=((w.1.2,timeMake (clockTime c (timeValue z.2) s)),w.2)
  have hG:Measurable G:=(measurable_fst.snd.prodMk measurable_const).prodMk measurable_snd
  have hT:Measurable (fun w=>exitTime c Dᶜ (G w).1 (G w).2):=
    (actual_exitTime_joint_measurable (c:=c) hD.isOpen_compl).comp hG
  have hE:MeasurableSet E:=measurableSet_le hT measurable_const
  have hF:Measurable F:=(actualFrame_joint_continuous z.1).measurable.comp (measurable_id.prodMk measurable_const)
  have hV:Measurable V:=(actualState_joint_continuous z.1).measurable.comp (measurable_id.prodMk measurable_const)
  have hLaw:Measure.map F R=(Measure.map V R).prod P:=by
    simpa [F,V,R,H,P] using deterministic_full_frame_law (wienerLaw_actual n) z.1 s hA
  have hEq:actualCompactLagHit c Dᶜ z s (s+v)=F⁻¹'E:=by
    rw [actualCompactLagHit_delayed_eq hD.isOpen_compl z (le_add_of_nonneg_right zero_le),
      add_tsub_cancel_left]
    rfl
  have hHE:MeasurableSet H:=(coordPast_measurable s) hA
  have hM:MeasurableSet (F⁻¹'Eᶜ):=hF hE.compl
  rw [hEq,←preimage_compl,inter_comm H]
  change P (F⁻¹'Eᶜ∩H)≤_
  rw [←Measure.restrict_apply hM,←Measure.map_apply hF hE.compl]
  change Measure.map F R Eᶜ≤_
  rw [hLaw,Measure.prod_apply hE.compl]
  have hBound(w:StopState n):P (Prod.mk w ⁻¹'Eᶜ)≤1-q:=by
    have hMeas:MeasurableSet (Prod.mk w ⁻¹'E):=(measurable_const.prodMk measurable_id) hE
    rw [preimage_compl,measure_compl hMeas (measure_ne_top _ _),measure_univ]
    exact tsub_le_tsub_left (hQ w.2) _
  calc
    _≤∫⁻w:StopState n,1-q∂Measure.map V R:=lintegral_mono hBound
    _=_:=by rw [lintegral_const,Measure.map_apply hV MeasurableSet.univ,preimage_univ,
      show R=P.restrict H from rfl,Measure.restrict_apply MeasurableSet.univ,univ_inter]

def actualWindowFailureBefore {n:ℕ}(c:Clock)(D:ℕ→Set (SpaceTime n))(z:SpaceTime n)
    (u v:ℕ→ℝ≥0)(j:ℕ):Set (SpatialPath n):=
  ⋂m:ℕ, if m<j then (actualCompactLagHit c (D m)ᶜ z (u m) (u m+v m))ᶜ else univ

theorem actualWindowFailureBefore_zero {n:ℕ}(c:Clock)(D:ℕ→Set (SpaceTime n))(z:SpaceTime n)
    (u v:ℕ→ℝ≥0):actualWindowFailureBefore c D z u v 0=univ:=by simp [actualWindowFailureBefore]

theorem actualWindowFailureBefore_succ {n:ℕ}(c:Clock)(D:ℕ→Set (SpaceTime n))(z:SpaceTime n)
    (u v:ℕ→ℝ≥0)(j:ℕ):
    actualWindowFailureBefore c D z u v (j+1)=
      actualWindowFailureBefore c D z u v j∩(actualCompactLagHit c (D j)ᶜ z (u j) (u j+v j))ᶜ:=by
  ext p
  constructor
  · intro hp
    refine ⟨mem_iInter.2 (fun m=>?_ ),?_⟩
    · by_cases hm:m<j
      · simpa [hm,(hm.trans (Nat.lt_succ_self j))] using mem_iInter.mp hp m
      · simp [hm]
    · simpa using mem_iInter.mp hp j
  · rintro ⟨hp,hj⟩
    apply mem_iInter.2
    intro m
    by_cases hm:m<j+1
    · rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm) with he|hlt
      · subst m;simpa using hj
      · simpa [hm,hlt] using mem_iInter.mp hp m
    · simp [hm]

theorem actualWindowFailureBefore_past {n:ℕ}(c:Clock)(D:ℕ→Set (SpaceTime n))
    (hD:∀m,IsClosed (D m))(hDn:∀m,(D m).Nonempty)(z:SpaceTime n)
    (u v:ℕ→ℝ≥0)(j:ℕ)(hOrdered:∀m<j,u m+v m≤u j):
    ∃ A:Set (CoordinatePast n (u j)),MeasurableSet A∧
      actualWindowFailureBefore c D z u v j=coordPast (u j) ⁻¹' A:=by
  let A(m:ℕ):Set (CoordinatePast n (u j)):=if hm:m<j then
    (pastIntervalHitEvent c (D m)ᶜ z (u j) (u m) (u m+v m)
      (le_add_of_nonneg_right zero_le) (hOrdered m hm))ᶜ else univ
  have hA(m:ℕ):MeasurableSet (A m):=by
    by_cases hm:m<j
    · unfold A
      rw [dif_pos hm]
      exact (pastIntervalHitEvent_measurable c (D m)ᶜ z (u j) (u m) (u m+v m) _ _).compl
    · simp [A,hm]
  refine ⟨⋂m:ℕ,A m,MeasurableSet.iInter hA,?_⟩
  ext p
  simp only [actualWindowFailureBefore,mem_iInter,mem_preimage]
  apply forall_congr'
  intro m
  by_cases hm:m<j
  · simp only [if_pos hm,A,dif_pos hm,mem_compl_iff]
    exact not_congr (pastIntervalHitEvent_iff_hit (hD m).isOpen_compl
      (by simpa using hDn m) z (u j) (u m) (u m+v m) _ _ p).symm
  · simp [hm,A]

theorem actual_window_failures_geometric {n:ℕ}(c:Clock)(D:ℕ→Set (SpaceTime n))
    (hD:∀m,IsClosed (D m))(hDn:∀m,(D m).Nonempty)(z:SpaceTime n)
    (u v:ℕ→ℝ≥0)(N:ℕ)(hOrdered:∀m j,m<j→j<N→u m+v m≤u j)
    {q:ℝ≥0∞}
    (hQ:∀m<N,∀y:Spatial n,q≤wienerMeasure n
      {p|exitTime c (D m)ᶜ (y,timeMake (clockTime c (timeValue z.2) (u m))) p≤(v m:ℝ≥0∞)}):
    ∀j≤N,wienerMeasure n (actualWindowFailureBefore c D z u v j)≤(1-q)^j:=by
  intro j
  induction j with
  | zero=>intro _;rw [actualWindowFailureBefore_zero,pow_zero,measure_univ]
  | succ j ih=>
    intro hj
    have hjN:j<N:=by omega
    obtain ⟨A,hA,hEq⟩:=actualWindowFailureBefore_past c D hD hDn z u v j
      (fun m hm=>hOrdered m j hm hjN)
    have h:=actual_delayed_failure_past_budget (hD j) z (u j) (v j) hA (hQ j hjN)
    rw [←hEq] at h
    rw [actualWindowFailureBefore_succ,pow_succ,mul_comm]
    exact h.trans (mul_le_mul_right (ih (by omega)) _)

end Caloric.Actual
