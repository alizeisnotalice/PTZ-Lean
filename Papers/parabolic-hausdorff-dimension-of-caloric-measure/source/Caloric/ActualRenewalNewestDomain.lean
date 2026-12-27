import Caloric.ActualRenewalFirstRunScale
import Caloric.ActualRenewalIncomingSample
import Caloric.ActualRenewalTailFinite

/-! Bridge from the original experiment newest-level tail to the
exact physically scaled genuine accepted single-clock run. This
is necessary for the manuscript's smaller first-edge coefficient:
the newest clock is independent of all incoming older data, and
normalization is by its true physical window length. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 700000

theorem renewalTailNewestDomain_eq {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (w:RenewalFamily (n+1))(C:Set (Spatial 1)):
    renewalTailDomain B a w C n=
      renewalPhysicalAcceptedDomain (renewalTailA B a n) C (w (Fin.last n)):=by
  classical
  ext z
  have hr:(renewalTailA B a n:ℝ)=renewalListScale B a n:=
    Real.coe_toNNReal _ (renewalListScale_pos hB ha n).le
  have he:z∉renewalTailDomain B a w C n↔
      z∉renewalPhysicalAcceptedDomain (renewalTailA B a n) C (w (Fin.last n)):=by
    rw [renewalTailDomain_notMem_iff hB ha w C n z]
    change (z.1∈C∧∀i:Fin (n+1),n ≤ i.val → 
      ¬renewalActualOpenAt (timeValue z.2/renewalListScale B a i.val) (w i))↔
      ¬(z.1∉C∨renewalActualOpenAt (timeValue z.2/(renewalTailA B a n:ℝ)) (w (Fin.last n)))
    rw [hr,not_or,not_not]
    constructor
    · rintro ⟨hx,h⟩
      exact ⟨hx,h (Fin.last n) le_rfl⟩
    · rintro ⟨hx,h⟩
      refine ⟨hx,?_⟩
      intro i hi
      have he:i=Fin.last n:=Fin.ext (by change i.val=n;have :=i.isLt;omega)
      subst i
      exact h
  simpa only [not_not] using not_congr he

theorem renewalTailNewestTime_eq {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (w:RenewalFamily (n+1))(C:Set (Spatial 1))(s:RenewalReleaseState)(p:SpatialPath 1):
    renewalTailRunTime B a C n (w,renewalStateST s,p)=
      renewalPhysicalAcceptedTime (renewalTailA B a n) C (w (Fin.last n)) (s,p):=by
  unfold renewalTailRunTime renewalPhysicalAcceptedTime
  rw [renewalTailNewestDomain_eq hB ha w C]

/-- Every fixed actual input position and time in C obeys the
specific newest averaged 3 ratio /27. Other phases are irrelevant
to this literal first run; they remain fixed external data. -/
theorem renewalNewest_fixed_input_discount {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    {C:Set (Spatial 1)}(hC:IsClosed C)(s:RenewalReleaseState)(hs:s.2∈C)
    (g:RenewalFamily n){H:ℝ}(hH:0<H)(hRatio:√(renewalListScale B a n)/H≤1):
    (∫⁻w,∫⁻p,ENNReal.ofReal (laplaceDefect H
      (renewalTailRunTime B a C n (renewalInsertClock (Fin.last n) g w,renewalStateST s,p)))
      ∂wienerMeasure 1∂renewalClockMeasure)≤
        ENNReal.ofReal (3*√(renewalListScale B a n)/H)/27:=by
  have he:(renewalTailA B a n:ℝ)=renewalListScale B a n:=
    Real.coe_toNNReal _ (renewalListScale_pos hB ha n).le
  have hRatio':√(renewalTailA B a n:ℝ)/H≤1:=by rwa [he]
  have h:=renewalPhysicalFirstRun_fixed_state (renewalTailA_pos hB ha n) hC s hs hH hRatio'
  rw [he] at h
  have hEq:∀w p,renewalTailRunTime B a C n
      (renewalInsertClock (Fin.last n) g w,renewalStateST s,p)=
      renewalPhysicalAcceptedTime (renewalTailA B a n) C w (s,p):=by
    intro w p
    rw [renewalTailNewestTime_eq hB ha,renewalInsertClock_same]
  simp_rw [hEq]
  exact h

end Caloric.Actual
