import Caloric.ActualListJointTransport

/-! The Borel joint age expression equals the exact physical
fixed-environment capped age weight on all times. In an actual
interior closed phase there can be no start or end switch. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory Real Function

variable {N:ℕ} {W:Type*}[MeasurableSpace W]

lemma actual_closed_strip_nonswitch (len:Fin N→ℝ)(u:Fin N→ℤ→ℝ)
    (hLen:∀k,1≤len k)(hGap:∀k i j,i<j→ ((j-i:ℤ):ℝ)≤u k j-u k i)
    (hFuture:∀a:ℝ,∃b∈listWindowStarts u,a≤b)
    (a:MergedEnd len u){t:ℝ}(ht:t∈actualClosedStrip len u a):
    t∉listWindowOpen len u∪listWindowStarts u∪listWindowEnds len u := by
  have hb:=nextWindowStart_isLeast u hGap hFuture a.val
  have hc:=actual_closed_phase_strip len u a.property hb
  have htI:t∈Icc a.val (nextWindowStart u a.val):=⟨ht.1.le,ht.2.le⟩
  rintro (h|he)
  · rcases h with ho|hs
    · exact Set.disjoint_left.mp hc htI ho
    · exact (not_lt_of_ge (hb.2 ⟨hs,ht.1.le⟩)) ht.2
  · obtain ⟨k,i,hi⟩:=mem_iUnion.mp he
    let z:ℝ:=(max a.val (u k i)+t)/2
    have hm:max a.val (u k i)<t:=max_lt ht.1 (by linarith [hLen k])
    have hz:a.val<z∧u k i<z∧z<t:=by
      unfold z
      refine ⟨by linarith [le_max_left a.val (u k i)],by linarith [le_max_right a.val (u k i)],by linarith⟩
    have ho:z∈listWindowOpen len u:=mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨i,⟨hz.2.1,by linarith [hz.2.2]⟩⟩⟩
    exact Set.disjoint_left.mp hc ⟨hz.1.le,(hz.2.2.trans ht.2).le⟩ ho

theorem jointActualAgeWeight_eq_physical (len:Fin N→ℝ)(u:W→ Fin N→ℤ→ℝ)(z:W×ℝ)
    (hLen:∀k,1≤len k)
    (hGap:∀k i j,i<j→ ((j-i:ℤ):ℝ)≤u z.1 k j-u z.1 k i)
    (hPast:∀t:ℝ,∃a∈listWindowEnds len (u z.1),a<t)
    (hFuture:∀a:ℝ,∃b∈listWindowStarts (u z.1),a≤b)
    (γ:ℝ):
    jointActualAgeWeight len u γ z=actualClosedAgeWeight len (u z.1) γ z.2 := by
  classical
  by_cases h:z.2∈listWindowOpen len (u z.1)∪listWindowStarts (u z.1)∪listWindowEnds len (u z.1)
  · have hGate:jointListOpen len u z∨jointListSwitch len u z:=by
      change z.2∈listWindowOpen len (u z.1)∨z.2∈listWindowStarts (u z.1)∪listWindowEnds len (u z.1)
      simpa only [Set.mem_union,or_assoc] using h
    unfold jointActualAgeWeight actualClosedAgeWeight
    rw [if_pos hGate]
    have he:(fun a:MergedEnd len (u z.1)=>(actualClosedStrip len (u z.1) a).indicator
      (fun t=>ENNReal.ofReal ((min 1 (t-a.val))^(-γ))) z.2)=0:=by
      funext a
      exact indicator_of_notMem (fun hz=>actual_closed_strip_nonswitch len (u z.1) hLen hGap hFuture a hz h) _
    rw [he]
    change 0=(∑'_a:MergedEnd len (u z.1),(0:ℝ≥0∞))
    rw [tsum_zero]
  · obtain ⟨a,ha,hat,hClosed,hLast⟩:=actual_last_merged_closure len (u z.1) hLen hGap hPast h
    obtain ⟨b,hb,hbt,hbnext⟩:=actual_closed_phase_interior len (u z.1) hLen hGap hPast hFuture h
    have hba:b≤a:=hLast _ hb hbt.le
    have hab:a≤b:=by
      by_contra! hlt
      have hStrip:=actual_closed_phase_strip len (u z.1) hb (nextWindowStart_isLeast (u z.1) hGap hFuture b)
      obtain ⟨k,i,hi⟩:=mem_iUnion.mp ha.1
      let q:ℝ:=(max b (u z.1 k i)+a)/2
      have hM:max b (u z.1 k i)<a:=max_lt hlt (by linarith [hLen k])
      have hQ:b<q∧u z.1 k i<q∧q<a:=by
        unfold q
        exact ⟨by linarith [le_max_left b (u z.1 k i)],by linarith [le_max_right b (u z.1 k i)],by linarith⟩
      have ho:q∈listWindowOpen len (u z.1):=mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨i,⟨hQ.2.1,by linarith [hQ.2.2]⟩⟩⟩
      exact Set.disjoint_left.mp hStrip ⟨hQ.1.le,(hQ.2.2.trans (hat.trans hbnext)).le⟩ ho
    have he:a=b:=le_antisymm hab hba
    subst b
    have ht:z.2∈actualClosedStrip len (u z.1) ⟨a,ha⟩:=⟨hat,hbnext⟩
    have hGate:¬(jointListOpen len u z∨jointListSwitch len u z):=by
      intro hh;apply h;simpa only [jointListOpen,jointListSwitch,Set.mem_union,or_assoc] using hh
    rw [jointActualAgeWeight,if_neg hGate,jointCappedAge_eq_last len u z ha hat.le hLast,
      ENNReal.toReal_ofReal (le_min (by norm_num) (sub_nonneg.2 hat.le)),
      actualClosedAgeWeight_on_strip len (u z.1) hLen hGap hFuture γ ⟨a,ha⟩ ht]

theorem normalized_joint_age_eq_fixed {n:ℕ}(B:ℕ)(hB:1≤B)(w:ClockEnvironment n)(t γ:ℝ):
    jointActualAgeWeight (normalizedListLength B (n+1))
      (fun w:ClockEnvironment n=>normalizedListOnset B (n+1) (listPhaseAssembly w)) γ (w,t)=
      actualClosedAgeWeight (normalizedListLength B (n+1))
        (normalizedListOnset B (n+1) (listPhaseAssembly w)) γ t :=
  by
    let len:=normalizedListLength B (n+1)
    let u(w:ClockEnvironment n):Fin (n+1)→ℤ→ℝ:=normalizedListOnset B (n+1) (listPhaseAssembly w)
    let z:ClockEnvironment n×ℝ:=(w,t)
    have hLen:∀k,1≤len k:=normalizedListLength_ge_one hB
    have hGap:∀k i j,i<j→((j-i:ℤ):ℝ)≤u z.1 k j-u z.1 k i:=
      fun k i j hij=>normalizedListOnset_integer_gap hB (listPhaseAssembly w) k hij
    have hPast:∀s:ℝ,∃a∈listWindowEnds len (u z.1),a<s:=
      normalizedList_past_ends hB (by omega) (listPhaseAssembly w)
    have hFuture:∀s:ℝ,∃a∈listWindowStarts (u z.1),s≤a:=
      normalizedList_future_starts hB (by omega) (listPhaseAssembly w)
    change jointActualAgeWeight len u γ z=actualClosedAgeWeight len (u z.1) γ z.2
    exact jointActualAgeWeight_eq_physical len u z hLen hGap hPast hFuture γ

end Caloric.Actual
