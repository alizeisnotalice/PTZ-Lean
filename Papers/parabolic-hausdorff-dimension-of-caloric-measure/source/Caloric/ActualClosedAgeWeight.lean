import Caloric.ActualStaticPhaseCells
import Caloric.ActualContactNoAtoms

/-! Actual countable chronological phase cells and true capped age.
The age is min(1,t-a) in the unique genuine closed phase. Its measurable
power weight is defined by a countable sum over the true merged ends;
there is no artificial time lattice of windows. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory Real Function Finset

variable {N:ℕ}

abbrev MergedEnd (len:Fin N→ℝ)(u:Fin N→ℤ→ℝ):=mergedClosureTimes len u

def actualClosedStrip (len:Fin N→ℝ)(u:Fin N→ℤ→ℝ)(a:MergedEnd len u):Set ℝ :=
  Ioo a.val (nextWindowStart u a.val)

def actualClosedCell (len:Fin N→ℝ)(u:Fin N→ℤ→ℝ)(i:MergedEnd len u×ℕ):Set ℝ :=
  phaseCell i.1.val (nextWindowStart u i.1.val) i.2

lemma actualClosedCell_measurable (len:Fin N→ℝ)(u:Fin N→ℤ→ℝ)(i:MergedEnd len u×ℕ):
    MeasurableSet (actualClosedCell len u i):=phaseCell_measurable _ _ _

theorem actual_closed_strip_disjoint (len:Fin N→ℝ)(u:Fin N→ℤ→ℝ)
    (hLen:∀k,1≤len k)
    (hGap:∀k i j,i<j→ ((j-i:ℤ):ℝ)≤u k j-u k i)
    (hFuture:∀a:ℝ,∃b∈listWindowStarts u,a≤b):
    Pairwise (fun i j=>Disjoint (actualClosedStrip len u i) (actualClosedStrip len u j)) := by
  intro a b hab
  change Disjoint (actualClosedStrip len u a) (actualClosedStrip len u b)
  rw [Set.disjoint_left]
  rintro t ha hb
  have hneq:a.val≠b.val:=fun h=>hab (Subtype.ext h)
  have hContra {a b:MergedEnd len u}(hlt:a.val<b.val)
      (ha:t∈actualClosedStrip len u a)(hb:t∈actualClosedStrip len u b):False := by
    have hc:=actual_closed_phase_strip len u a.property (nextWindowStart_isLeast u hGap hFuture a.val)
    obtain ⟨k,i,hi⟩:=mem_iUnion.mp b.property.1
    change u k i+len k=b.val at hi
    let y:ℝ:=(max a.val (u k i)+b.val)/2
    have hM:max a.val (u k i)<b.val:=max_lt hlt (by linarith [hLen k])
    have hy:a.val<y∧u k i<y∧y<b.val:=by
      unfold y
      constructor
      · linarith [le_max_left a.val (u k i)]
      constructor
      · linarith [le_max_right a.val (u k i)]
      · linarith
    have hOpen:y∈listWindowOpen len u:=mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨i,⟨hy.2.1,by linarith [hy.2.2]⟩⟩⟩
    exact Set.disjoint_left.mp hc ⟨hy.1.le,(hy.2.2.trans (hb.1.trans ha.2)).le⟩ hOpen
  rcases lt_or_gt_of_ne hneq with h|h
  · exact hContra h ha hb
  · exact hContra h hb ha

theorem actual_closed_cell_disjoint (len:Fin N→ℝ)(u:Fin N→ℤ→ℝ)
    (hLen:∀k,1≤len k)
    (hGap:∀k i j,i<j→ ((j-i:ℤ):ℝ)≤u k j-u k i)
    (hFuture:∀a:ℝ,∃b∈listWindowStarts u,a≤b):
    Pairwise (fun i j=>Disjoint (actualClosedCell len u i) (actualClosedCell len u j)) := by
  intro i j hij
  change Disjoint (actualClosedCell len u i) (actualClosedCell len u j)
  rw [Set.disjoint_left]
  rintro t hi hj
  by_cases h:i.1=j.1
  · have hJ:i.2≠j.2:=fun h2=>hij (Prod.ext h h2)
    exact Set.disjoint_left.mp (phaseCell_pairwise_disjoint i.1.val (nextWindowStart u i.1.val) hJ) hi (by simpa [actualClosedCell,←h] using hj)
  · exact Set.disjoint_left.mp (actual_closed_strip_disjoint len u hLen hGap hFuture h) hi.1 hj.1

theorem actual_closed_cell_cover (len:Fin N→ℝ)(u:Fin N→ℤ→ℝ)
    (hLen:∀k,1≤len k)
    (hGap:∀k i j,i<j→ ((j-i:ℤ):ℝ)≤u k j-u k i)
    (hPast:∀t:ℝ,∃a∈listWindowEnds len u,a<t)
    (hFuture:∀a:ℝ,∃b∈listWindowStarts u,a≤b):
    (listWindowOpen len u∪listWindowStarts u∪listWindowEnds len u)ᶜ⊆
       ⋃i:MergedEnd len u×ℕ,actualClosedCell len u i := by
  intro t ht
  obtain ⟨a,ha,hat,htb⟩:=actual_closed_phase_interior len u hLen hGap hPast hFuture ht
  have hm:t∈Ioo a (nextWindowStart u a):=⟨hat,htb⟩
  rw [←phaseCell_cover] at hm
  obtain ⟨j,hj⟩:=mem_iUnion.mp hm
  exact mem_iUnion.mpr ⟨(⟨a,ha⟩,j),hj⟩

/-- Countable genuine age power. Its value is zero away from true
open-interior closed strips and each positive physical output will
be shown to lie in such a unique strip. -/
def actualClosedAgeWeight (len:Fin N→ℝ)(u:Fin N→ℤ→ℝ)(γ t:ℝ):ℝ≥0∞ :=
  ∑'a:MergedEnd len u,(actualClosedStrip len u a).indicator
    (fun z=>ENNReal.ofReal ((min 1 (z-a.val))^(-γ))) t

lemma actualClosedAgeWeight_measurable (len:Fin N→ℝ)(u:Fin N→ℤ→ℝ)(γ:ℝ):
    Measurable (actualClosedAgeWeight len u γ) := by
  letI:Countable (MergedEnd len u):=(mergedClosureTimes_countable len u).to_subtype
  unfold actualClosedAgeWeight
  apply Measurable.tsum
  intro a
  exact (ENNReal.measurable_ofReal.comp (by fun_prop)).indicator measurableSet_Ioo

theorem actualClosedAgeWeight_on_strip (len:Fin N→ℝ)(u:Fin N→ℤ→ℝ)
    (hLen:∀k,1≤len k)
    (hGap:∀k i j,i<j→ ((j-i:ℤ):ℝ)≤u k j-u k i)
    (hFuture:∀a:ℝ,∃b∈listWindowStarts u,a≤b)
    (γ:ℝ)(a:MergedEnd len u){t:ℝ}(ht:t∈actualClosedStrip len u a):
    actualClosedAgeWeight len u γ t=ENNReal.ofReal ((min 1 (t-a.val))^(-γ)) := by
  classical
  unfold actualClosedAgeWeight
  rw [tsum_eq_single a]
  · exact indicator_of_mem ht _
  · intro b hb
    have hOut:t∉actualClosedStrip len u b:=fun hh=>
      Set.disjoint_left.mp (actual_closed_strip_disjoint len u hLen hGap hFuture hb.symm) ht hh
    exact indicator_of_notMem hOut _

end Caloric.Actual
