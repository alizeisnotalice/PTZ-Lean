import Caloric.ActualMergedWindows

/-! Countable closed-phase partition with fixed restart times. Early
ages restart at the actual merged closure; late ages restart at a
fixed half-integer translate of that closure. This exact exhaustion
avoids evaluating an arbitrary RN version at a moving restart. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Real

variable {N:ℕ}

lemma listWindowStarts_locallyFinite (u:Fin N→ℤ→ℝ)
    (hGap:∀k i j,i<j→ ((j-i:ℤ):ℝ)≤u k j-u k i)(A B:ℝ):
    (listWindowStarts u∩Icc A B).Finite := by
  have he:listWindowStarts u=listWindowEnds (fun _=>0) u:=by
    unfold listWindowStarts listWindowEnds;simp
  rw [he]
  exact listWindowEnds_locallyFinite _ u hGap A B

theorem actual_next_window_start (u:Fin N→ℤ→ℝ)
    (hGap:∀k i j,i<j→ ((j-i:ℤ):ℝ)≤u k j-u k i)
    (hFuture:∀a:ℝ,∃b∈listWindowStarts u,a≤b)(a:ℝ):
    ∃b,IsLeast (listWindowStarts u∩Ici a) b := by
  obtain ⟨d,hd,had⟩:=hFuture a
  let E:=listWindowStarts u∩Icc a d
  have hE:E.Finite:=listWindowStarts_locallyFinite u hGap a d
  have hEn:E.Nonempty:=⟨d,hd,had,le_rfl⟩
  obtain ⟨b,hb⟩:=hE.isCompact.exists_isLeast hEn
  refine ⟨b,⟨⟨hb.1.1,hb.1.2.1⟩,?_⟩⟩
  intro z hz
  rcases le_or_gt z d with h|h
  · exact hb.2 ⟨hz.1,hz.2,h⟩
  · exact hb.1.2.2.trans h.le

def nextWindowStart (u:Fin N→ℤ→ℝ)(a:ℝ):ℝ:=sInf (listWindowStarts u∩Ici a)

theorem nextWindowStart_isLeast (u:Fin N→ℤ→ℝ)
    (hGap:∀k i j,i<j→ ((j-i:ℤ):ℝ)≤u k j-u k i)
    (hFuture:∀a:ℝ,∃b∈listWindowStarts u,a≤b)(a:ℝ):
    IsLeast (listWindowStarts u∩Ici a) (nextWindowStart u a) := by
  obtain ⟨b,hb⟩:=actual_next_window_start u hGap hFuture a
  unfold nextWindowStart
  rw [hb.csInf_eq]
  exact hb

/-- Actual closed strip between a merged endpoint and the next
genuine start. Simultaneous endpoints have zero-length strips and
are automatically excluded from all cells. -/
theorem actual_closed_phase_strip (len:Fin N→ℝ)(u:Fin N→ℤ→ℝ)
    {a b:ℝ}(ha:a∈mergedClosureTimes len u)
    (hb:IsLeast (listWindowStarts u∩Ici a) b):
    Disjoint (Icc a b) (listWindowOpen len u) := by
  rw [Set.disjoint_left]
  intro t ht hOpen
  obtain ⟨k,hk⟩:=mem_iUnion.mp hOpen
  obtain ⟨i,hi⟩:=mem_iUnion.mp hk
  by_cases h:a≤u k i
  · have hStart:u k i∈listWindowStarts u:=mem_iUnion.mpr ⟨k,⟨i,rfl⟩⟩
    linarith [hb.2 ⟨hStart,h⟩,hi.1,ht.2]
  · apply ha.2
    exact mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨i,⟨lt_of_not_ge h,ht.1.trans_lt hi.2⟩⟩⟩

/-- Every true closed non-switch time is strictly interior to its
actual most recent phase. -/
theorem actual_closed_phase_interior (len:Fin N→ℝ)(u:Fin N→ℤ→ℝ)
    (hLen:∀k,1≤len k)
    (hGap:∀k i j,i<j→ ((j-i:ℤ):ℝ)≤u k j-u k i)
    (hPast:∀t:ℝ,∃a∈listWindowEnds len u,a<t)
    (hFuture:∀a:ℝ,∃b∈listWindowStarts u,a≤b)
    {t:ℝ}(ht:t∉listWindowOpen len u∪listWindowStarts u∪listWindowEnds len u):
    ∃a∈mergedClosureTimes len u,a<t∧t<nextWindowStart u a := by
  obtain ⟨a,ha,hat,hClosed,hLast⟩:=actual_last_merged_closure len u hLen hGap hPast ht
  let b:=nextWindowStart u a
  have hb:IsLeast (listWindowStarts u∩Ici a) b:=nextWindowStart_isLeast u hGap hFuture a
  refine ⟨a,ha,hat,?_⟩
  by_contra! hbt
  obtain ⟨k,i,hi⟩:=mem_iUnion.mp hb.1.1
  let d:=u k i+len k
  have hd:d∈listWindowEnds len u:=mem_iUnion.mpr ⟨k,i,rfl⟩
  have hbd:b<d:=by unfold d;linarith [hLen k]
  have hneq:b≠t:=by intro he;apply ht;exact Or.inl (Or.inr (he ▸ hb.1.1))
  have hbt':b<t:=lt_of_le_of_ne hbt hneq
  have hdt:d≤t:=by
    by_contra! h
    apply ht
    refine Or.inl (Or.inl (mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨i,?_⟩⟩))
    exact ⟨by linarith,h⟩
  have hex:b<(b+d)/2∧(b+d)/2<d:=by constructor <;> linarith
  have hOpen:(b+d)/2∈listWindowOpen len u:=mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨i,⟨by linarith [hex.1],hex.2⟩⟩⟩
  have hbA:a≤b:=hb.1.2
  have hMid:(b+d)/2∈Icc a t := ⟨hbA.trans hex.1.le,hex.2.le.trans hdt⟩
  exact Set.disjoint_left.mp hClosed hMid hOpen

def phaseRestart (a:ℝ)(j:ℕ):ℝ:=a+(j:ℝ)/2
def phaseCell (a b:ℝ)(j:ℕ):Set ℝ:=
  Ioo a b∩Ioc (if j=0 then a else phaseRestart a j+1/2) (phaseRestart a j+1)

lemma phaseCell_measurable (a b:ℝ)(j:ℕ):MeasurableSet (phaseCell a b j):=
  measurableSet_Ioo.inter measurableSet_Ioc

lemma phaseCell_cover (a b:ℝ): (⋃j:ℕ,phaseCell a b j)=Ioo a b := by
  ext t
  constructor
  · intro ht;obtain ⟨j,hj⟩:=mem_iUnion.mp ht;exact hj.1
  · intro ht
    by_cases h:t≤a+1
    · apply mem_iUnion.mpr;refine ⟨0,ht,?_⟩
      unfold phaseRestart
      simpa using (show a<t∧t≤a+1 from ⟨ht.1,h⟩)
    · let j:ℕ:=⌈2*(t-a-1)⌉₊
      have hj:0<j:=by
        have hceil:=Nat.le_ceil (2*(t-a-1))
        by_contra! h0
        have hj0:j=0:=by omega
        change 2*(t-a-1)≤(j:ℝ) at hceil
        rw [hj0] at hceil
        push_cast at hceil
        linarith
      have hJ:2*(t-a-1)≤(j:ℝ):=Nat.le_ceil _
      have hJ':(j:ℝ)<2*(t-a-1)+1:=Nat.ceil_lt_add_one (by linarith)
      apply mem_iUnion.mpr
      refine ⟨j,ht,?_⟩
      unfold phaseRestart;rw [if_neg hj.ne']
      exact ⟨by linarith,by linarith⟩

lemma phaseCell_pairwise_disjoint (a b:ℝ):Pairwise (fun i j=>Disjoint (phaseCell a b i) (phaseCell a b j)) := by
  intro i j hij
  change Disjoint (phaseCell a b i) (phaseCell a b j)
  rw [Set.disjoint_left]
  rintro t hi hj
  rcases lt_or_gt_of_ne hij with h|h
  · have hJ:0<j:=by omega
    have hNat:(i:ℝ)+1≤j:=by exact_mod_cast (Nat.succ_le_of_lt h)
    unfold phaseCell phaseRestart at hi hj
    rw [if_neg hJ.ne'] at hj
    linarith [hi.2.2,hj.2.1]
  · have hI:0< i:=by omega
    have hNat:(j:ℝ)+1≤ i:=by exact_mod_cast (Nat.succ_le_of_lt h)
    unfold phaseCell phaseRestart at hi hj
    rw [if_neg hI.ne'] at hi
    linarith [hi.2.1,hj.2.2]

/-- For nonempty late cells the actual restart is at least half a
unit before the test but at most one; for the early cell it is the
literal last closure. -/
lemma phaseCell_elapsed_bounds {a b t:ℝ}{j:ℕ}(ht:t∈phaseCell a b j):
    0<t-phaseRestart a j ∧ t-phaseRestart a j≤1 ∧
    (j=0→ t-phaseRestart a j=t-a∧t-a≤1) ∧
    (j≠0→1/2<t-phaseRestart a j ∧ 1<t-a) := by
  unfold phaseCell at ht
  unfold phaseRestart at ht ⊢
  by_cases h:j=0
  · subst j
    simp only [if_pos rfl,Nat.cast_zero,zero_div,add_zero] at ht ⊢
    have h0 : a<t := ht.1.1
    have h1 : t≤a+1 := ht.2.2
    exact ⟨by linarith,by linarith,fun _=>⟨True.intro,by linarith⟩,fun h=>False.elim (h rfl)⟩
  · rw [if_neg h] at ht
    have hj:(1:ℝ)≤j:=by exact_mod_cast (show 1≤j by omega)
    refine ⟨by linarith [ht.2.1],by linarith [ht.2.2],fun he=>False.elim (h he),?_⟩
    exact fun _=>⟨by linarith [ht.2.1],by linarith [ht.2.1]⟩

end Caloric.Actual
