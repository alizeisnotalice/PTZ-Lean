import Caloric.ActualAbsorbingCantor
import Mathlib.Topology.Order.Compact
import Mathlib.Data.Set.Finite.Basic

/-! Exact geometry of the finite list of actual open clock intervals.
Merged closure times are a subset of actual right endpoints, hence
countable, and successive merged closures are ≥1 apart when every
window length is at least one. No discretization of time windows. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Real MeasureTheory Function

variable {N:ℕ}

def listWindowOpen (len:Fin N→ℝ) (u:Fin N→ℤ→ℝ): Set ℝ :=
  ⋃k:Fin N,clockOpenWindows (len k) (u k)

def listWindowStarts (u:Fin N→ℤ→ℝ):Set ℝ := ⋃k:Fin N,Set.range (u k)

def listWindowEnds (len:Fin N→ℝ) (u:Fin N→ℤ→ℝ):Set ℝ :=
  ⋃k:Fin N,Set.range (fun i:ℤ=>u k i+len k)

def mergedClosureTimes (len:Fin N→ℝ) (u:Fin N→ℤ→ℝ):Set ℝ :=
  listWindowEnds len u \ listWindowOpen len u

lemma listWindowOpen_isOpen (len:Fin N→ℝ) (u:Fin N→ℤ→ℝ) : IsOpen (listWindowOpen len u) :=
  isOpen_iUnion fun k=>clockOpenWindows_open _ _

lemma listWindowStarts_countable (u:Fin N→ℤ→ℝ) : (listWindowStarts u).Countable :=
  countable_iUnion fun _=>countable_range _

lemma listWindowEnds_countable (len:Fin N→ℝ) (u:Fin N→ℤ→ℝ) : (listWindowEnds len u).Countable :=
  countable_iUnion fun _=>countable_range _

lemma listWindowSwitches_null (len:Fin N→ℝ) (u:Fin N→ℤ→ℝ) :
    (volume:Measure ℝ) (listWindowStarts u∪listWindowEnds len u)=0 :=
  ((listWindowStarts_countable u).union (listWindowEnds_countable len u)).measure_zero volume

lemma mergedClosureTimes_countable (len:Fin N→ℝ) (u:Fin N→ℤ→ℝ) :
    (mergedClosureTimes len u).Countable := (listWindowEnds_countable len u).mono diff_subset

/-- Two different actual merged right endpoints are separated by at
least the shortest actual window length. -/
theorem mergedClosureTimes_separated (len:Fin N→ℝ) (u:Fin N→ℤ→ℝ)
    (hLen:∀k,1≤len k) {a b:ℝ} (ha:a∈mergedClosureTimes len u)
    (hb:b∈mergedClosureTimes len u)(hab:a<b) : 1≤b-a := by
  obtain ⟨k,i,hi⟩:=mem_iUnion.mp hb.1
  have hs:a≤u k i := by
    by_contra! h
    apply ha.2
    refine mem_iUnion.mpr ⟨k,?_⟩
    unfold clockOpenWindows
    change u k i+len k=b at hi
    exact mem_iUnion.mpr ⟨i,⟨h,by rw [hi];exact hab⟩⟩
  linarith [hLen k]

lemma separated_integer_window_indices_finite (f:ℤ→ℝ) (hSep:∀i j,i<j→1≤f j-f i)
    (hGap:∀i j,i<j→ ((j-i:ℤ):ℝ)≤f j-f i) (A B:ℝ):
    {i:ℤ|f i∈Icc A B}.Finite := by
  let M:ℤ:=⌈max |B-f 0| |A-f 0|⌉+1
  have hM:0≤M:=by unfold M;have h:=Int.le_ceil (max |B-f 0| |A-f 0|);exact_mod_cast (show (0:ℝ)≤(M:ℝ) from by positivity)
  have hSub:{i:ℤ|f i∈Icc A B}⊆Icc (-M) M := by
    intro i hi
    have hBound : max |B-f 0| |A-f 0|≤(M:ℝ) := by unfold M;push_cast;linarith [Int.le_ceil (max |B-f 0| |A-f 0|)]
    have hInt : (-(M:ℝ))≤(i:ℝ)∧(i:ℝ)≤(M:ℝ) := by
      rcases lt_trichotomy i 0 with h|h|h
      · have hh:=hGap i 0 h
        push_cast at hh
        constructor
        · linarith [hi.1,le_abs_self (A-f 0),neg_abs_le (A-f 0),le_max_right |B-f 0| |A-f 0|]
        · exact (Int.cast_nonpos.mpr h.le).trans (by exact_mod_cast hM)
      · rw [h];push_cast;constructor <;> linarith [abs_nonneg (A-f 0),le_max_right |B-f 0| |A-f 0|]
      · have hh:=hGap 0 i h
        push_cast at hh
        constructor
        · have h0:(0:ℝ)≤ i:=by exact_mod_cast h.le
          linarith [abs_nonneg (B-f 0),le_max_left |B-f 0| |A-f 0|]
        · linarith [hi.2,le_abs_self (B-f 0),le_max_left |B-f 0| |A-f 0|]
    exact ⟨by exact_mod_cast hInt.1,by exact_mod_cast hInt.2⟩
  exact (Set.finite_Icc _ _).subset hSub

lemma listWindowEnds_locallyFinite (len:Fin N→ℝ)(u:Fin N→ℤ→ℝ)
    (hGap:∀k i j,i<j→ ((j-i:ℤ):ℝ)≤u k j-u k i) (A B:ℝ):
    (listWindowEnds len u∩Icc A B).Finite := by
  have he:listWindowEnds len u∩Icc A B=
      ⋃k:Fin N,(fun i:ℤ=>u k i+len k) '' {i:ℤ|u k i+len k∈Icc A B} := by
    ext r
    simp only [listWindowEnds,mem_inter_iff,mem_iUnion,mem_range]
    constructor
    · rintro ⟨⟨k,i,rfl⟩,hi⟩;exact ⟨k,i,hi,rfl⟩
    · rintro ⟨k,i,hi,rfl⟩;exact ⟨⟨k,i,rfl⟩,hi⟩
  rw [he]
  apply Set.finite_iUnion
  intro k
  apply Set.Finite.image
  exact separated_integer_window_indices_finite _
    (fun i j hij=>by linarith [hGap k i j hij,show (1:ℝ)≤((j-i:ℤ):ℝ) from by exact_mod_cast (show (1:ℤ)≤j-i by omega)])
    (fun i j hij=>by linarith [hGap k i j hij]) A B

/-- At every genuine closed, non-switch time t there is a most
recent merged endpoint a<t and the entire last interval is closed.
This produces the source age v(t)=min(1,t−a). -/
theorem actual_last_merged_closure (len:Fin N→ℝ)(u:Fin N→ℤ→ℝ)
    (hLen:∀k,1≤len k)(hGap:∀k i j,i<j→ ((j-i:ℤ):ℝ)≤u k j-u k i)
    (hPast:∀t:ℝ,∃a∈listWindowEnds len u,a<t) {t:ℝ}
    (ht:t∉listWindowOpen len u∪listWindowStarts u∪listWindowEnds len u):
    ∃a∈mergedClosureTimes len u,a<t∧Disjoint (Icc a t) (listWindowOpen len u)∧
      ∀b∈mergedClosureTimes len u,b≤t→ b≤a := by
  obtain ⟨d,hd,hdt⟩:=hPast t
  let E:=listWindowEnds len u∩Icc d t
  have hE:E.Finite := listWindowEnds_locallyFinite len u hGap d t
  have hEn:E.Nonempty:=⟨d,⟨hd,le_rfl,hdt.le⟩⟩
  obtain ⟨a,ha⟩:=hE.isCompact.exists_isGreatest hEn
  have hat:a<t:=lt_of_le_of_ne ha.1.2.2 (fun h=>ht (Or.inr (h ▸ ha.1.1)))
  have hMax:∀b∈listWindowEnds len u,b≤t→ b≤a:=by
    intro b hb hbt
    by_cases hbd:b≤d
    · exact hbd.trans ha.1.2.1
    · exact ha.2 ⟨hb,le_of_not_ge hbd,hbt⟩
  have hClosed : Disjoint (Icc a t) (listWindowOpen len u) := by
    rw [Set.disjoint_left]
    intro x hx hOpen
    obtain ⟨k,hk⟩:=mem_iUnion.mp hOpen
    obtain ⟨i,hi⟩:=mem_iUnion.mp hk
    have bEnd:u k i+len k∈listWindowEnds len u:=mem_iUnion.mpr ⟨k,⟨i,rfl⟩⟩
    have hbt:u k i+len k≤t:=by
      by_contra! h
      have hOpenT:t∈listWindowOpen len u:=mem_iUnion.mpr ⟨k,mem_iUnion.mpr ⟨i,⟨hi.1.trans_le hx.2,h⟩⟩⟩
      exact ht (Or.inl (Or.inl hOpenT))
    linarith [hMax _ bEnd hbt,hx.1,hi.2]
  have haM:a∈mergedClosureTimes len u:=⟨ha.1.1,fun h=>Set.disjoint_left.mp hClosed ⟨le_rfl,hat.le⟩ h⟩
  exact ⟨a,haM,hat,hClosed,fun b hb hbt=>hMax b hb.1 hbt⟩

end Caloric.Actual
