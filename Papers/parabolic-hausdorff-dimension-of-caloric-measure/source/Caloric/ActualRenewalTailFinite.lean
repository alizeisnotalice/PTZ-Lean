import Caloric.ActualRenewalTailContact
import Caloric.ActualRenewalSelectedDelay

/-! Actual finite tail hitting and its selected real-delay estimate,
with no extra assumption of nonempty target or return for the
given clock configuration. Directly invokes the independently
verified manuscript Lemma5 for the relabeled exact physical list.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 700000

theorem renewalTail_finite {n K:ℕ}(hK:16≤K){a:ℝ≥0}(ha:0<a)
    (w:RenewalFamily (n+1)){C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)
    (m:ℕ)(z:SpaceTime 1):
    ∀ᵐp∂wienerMeasure 1,renewalTailRunTime (2*K) a C m (w,z,p)≠⊤:=by
  have hB:0<2*K:=by omega
  exact renewalList_actual_finite hK (renewalTailA_pos hB ha m) (renewalTailFamily m w) hC hCn z

/-- A nonempty actual common closed absorbing target follows from
the genuine finite Wiener exit law, including atypical phases. -/
theorem renewalTail_complement_nonempty {n K:ℕ}(hK:16≤K){a:ℝ≥0}(ha:0<a)
    (w:RenewalFamily (n+1)){C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)
    (m:ℕ)(z:SpaceTime 1):
    (renewalTailDomain (2*K) a w C m)ᶜ.Nonempty:=by
  obtain ⟨p,hp⟩:=(renewalTail_finite hK ha w hC hCn m z).exists
  let Ω:=renewalTailDomain (2*K) a w C m
  let T:=exitTime .forward Ω z p
  have hT:T≠⊤:=hp
  exact ⟨trajectory .forward z p T.toNNReal,
    (exitTime_isLeast (renewalTailDomain_open (2*K) a w hC.isClosed m) hT).1⟩

/-- Original physical newest open start lies in every actual
tail-list continuation domain with index at most n. -/
theorem renewalTailDomain_initial_open {n B:ℕ}(hB:0<B){a:ℝ≥0}(ha:0<a)
    (w:RenewalFamily (n+1))(C:Set (Spatial 1)){m:ℕ}(hm:m≤n)(z:SpaceTime 1)
    (ho:renewalActualOpenAt (timeValue z.2/renewalListScale B a n) (w (Fin.last n))):
    z∈renewalTailDomain B a w C m:=by
  by_contra h
  have hc:=(renewalTailDomain_notMem_iff hB ha w C m z).mp h
  exact hc.2 (Fin.last n) hm ho

/-- Actual subsequent-edge delay for contiguous original tails,
after any true selected finite prefix event. Its coefficient is
65536*sqrt(physical oldest tested duration)/H. -/
theorem renewal_selected_tail_real_hazard {n K:ℕ}(hK:16≤K){a:ℝ≥0}(ha:0<a)
    (w:RenewalFamily (n+1)){C:Set (Spatial 1)}(hC:IsCompact C)(hCn:C.Nonempty)
    {l m:ℕ}(hlm:l≤m)(hm:m≤n)
    (z:SpaceTime 1)(ho:renewalActualOpenAt (timeValue z.2/renewalListScale (2*K) a n) (w (Fin.last n)))
    {A:Set (SpatialPath 1)}(hA:MeasurableSet A)
    (hPast:∀s:ℝ≥0,∃ E:Set (CoordinatePast 1 s),MeasurableSet E∧
      A∩{p|renewalTailRunTime (2*K) a C m (w,z,p)≤(s:ℝ≥0∞)}=coordPast s ⁻¹' E)
    {H:ℝ}(hH:0<H):
    let P:=wienerMeasure 1
    let R:=P.restrict (A∩{p|renewalTailRunTime (2*K) a C m (w,z,p)≠⊤})
    (∫⁻p,renewalHazardWeight
      (((renewalTailRunTime (2*K) a C l (w,z,p)).toReal-
        (renewalTailRunTime (2*K) a C m (w,z,p)).toReal)/H^2)∂R)≤
      ENNReal.ofReal (65536*√(renewalListScale (2*K) a l)/H)*R univ:=by
  have hB:0<2*K:=by omega
  have hPos:=renewalTailA_pos hB ha l
  let D:=renewalTailDomain (2*K) a w C m
  let a':=renewalTailA (2*K) a l
  let w':=renewalTailFamily l w
  let N:=n+1-l
  have hSub:D⊆renewalListDomain (2*K) a' w' C N:=renewalTailDomain_nested hB ha w C hlm
  have hIn:∀y∉D,y.1∈C:=renewalTailDomain_outside_C hB ha w C m
  have hz:z∈D:=renewalTailDomain_initial_open hB ha w C hm z ho
  have h:=renewal_selected_list_real_hazard hK (N:=N) (a:=a') hPos w' hC hCn
    (renewalTailDomain_open (2*K) a w hC.isClosed m)
    (renewalTail_complement_nonempty hK ha w hC hCn m z)
    hSub hIn hz hA hPast hH
  have he:(a':ℝ)=renewalListScale (2*K) a l:=
    Real.coe_toNNReal _ (renewalListScale_pos hB ha l).le
  rw [he] at h
  exact h

end Caloric.Actual
