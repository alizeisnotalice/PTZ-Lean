import Caloric.ActualRenewalClock
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Tactic

/-! Draft actual two-sided renewal sequence with minimum gap
26 and its exact index cocycle, needed by the suspension proof. -/
noncomputable section
open scoped ENNReal Topology BigOperators
namespace Caloric.Actual
open Set Real Filter MeasureTheory Finset

def palmOnset (ω : RenewalSample) : ℤ→ℝ
  | .ofNat n=>∑ k∈range n,renewalGap ω (k:ℤ)
  | .negSucc n=>-(∑ k∈range (n+1),renewalGap ω (-(k:ℤ)-1))

theorem palmOnset_zero (ω : RenewalSample) : palmOnset ω 0=0 := by simp [palmOnset]

theorem palmOnset_succ (ω : RenewalSample) (j : ℤ) :
    palmOnset ω (j+1)=palmOnset ω j+renewalGap ω j := by
  cases j with
  | ofNat n =>
    change palmOnset ω ((n:ℤ)+1)=palmOnset ω (n:ℤ)+renewalGap ω (n:ℤ)
    rw [show ((n:ℤ)+1)=((n+1:ℕ):ℤ) by norm_cast]
    simp only [palmOnset,Finset.sum_range_succ]
  | negSucc n =>
    cases n with
    | zero =>
      change palmOnset ω (.ofNat 0)=palmOnset ω (.negSucc 0)+renewalGap ω (.negSucc 0)
      simp [palmOnset]
    | succ n =>
      rw [show Int.negSucc (n+1)+1=Int.negSucc n by omega]
      simp only [palmOnset,Finset.sum_range_succ]
      have h : Int.negSucc (n+1)=-(↑(n+1):ℤ)-1 := by omega
      rw [h]
      ring

theorem palmOnset_measurable (j : ℤ) : Measurable (fun ω=>palmOnset ω j) := by
  cases j with
  | ofNat n =>
    change Measurable (fun ω=>∑ k∈range n,renewalGap ω (k:ℤ))
    exact Finset.measurable_sum _ (fun k _=>renewalGap_measurable _)
  | negSucc n =>
    change Measurable (fun ω=>-(∑ k∈range (n+1),renewalGap ω (-(k:ℤ)-1)))
    exact (Finset.measurable_sum _ (fun k _=>renewalGap_measurable _)).neg

theorem palmOnset_add_nat_lower (ω : RenewalSample) (j : ℤ) (k : ℕ) :
    palmOnset ω j+26*(k:ℝ)≤palmOnset ω (j+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ,Int.natCast_succ,←add_assoc,palmOnset_succ]
    linarith [renewalGap_ge ω (j+k)]

theorem palmOnset_gap (ω : RenewalSample) {i j : ℤ} (hij:i<j) :
    26*((j-i):ℝ)≤palmOnset ω j-palmOnset ω i := by
  let k := (j-i).toNat
  have hk : (k:ℤ)=j-i := Int.toNat_of_nonneg (sub_nonneg.mpr hij.le)
  have h := palmOnset_add_nat_lower ω i k
  rw [hk,show i+(j-i)=j by ring] at h
  have hkR : (k:ℝ)=((j-i):ℝ) := by exact_mod_cast hk
  rw [hkR] at h
  linarith

theorem palmOnset_strictMono (ω : RenewalSample) : StrictMono (palmOnset ω) := by
  intro i j hij
  have h := palmOnset_gap ω hij
  have hR : 0<((j-i):ℝ) := by exact_mod_cast sub_pos.mpr hij
  linarith

def palmShift (j : ℤ) (ω : RenewalSample) : RenewalSample := fun k=>ω (k+j)

theorem palmShift_measurable (j : ℤ) : Measurable (palmShift j) :=
  measurable_pi_iff.mpr (fun k=>measurable_pi_apply (k+j))

theorem palmShift_shift (i j : ℤ) (ω : RenewalSample) :
    palmShift i (palmShift j ω)=palmShift (i+j) ω := by
  funext k
  unfold palmShift
  rw [add_assoc]

theorem palmShift_zero (ω : RenewalSample) : palmShift 0 ω=ω := by
  funext k;simp [palmShift]

def palmShiftEquiv (j : ℤ) : ℤ≃ℤ where
  toFun k:=k+j
  invFun k:=k-j
  left_inv k:=by ring
  right_inv k:=by ring

theorem palmShift_map (j : ℤ) : Measure.map (palmShift j) renewalPalm=renewalPalm := by
  let e := (palmShiftEquiv j).symm
  have h := Measure.infinitePi_map_piCongrLeft (fun _ : ℤ=>unitExponential) e
  have hE:(⇑(MeasurableEquiv.piCongrLeft (fun _ : ℤ=>ℝ) e):RenewalSample→RenewalSample)=palmShift j:=by
    funext ω k
    have H:=MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _:ℤ=>ℝ) e ω (e.symm k)
    rw [e.apply_symm_apply] at H
    exact H
  rw [hE] at h
  exact h

theorem renewalGap_shift (i j : ℤ) (ω : RenewalSample) :
    renewalGap (palmShift j ω) i=renewalGap ω (i+j) := rfl

/-- Exact integer-index cocycle for physical two-sided onsets. -/
theorem palmOnset_cocycle (ω : RenewalSample) (i k : ℤ) :
    palmOnset ω (i+k)=palmOnset ω i+palmOnset (palmShift i ω) k := by
  let h (k : ℤ) := palmOnset ω (i+k)-palmOnset (palmShift i ω) k
  have hstep (j : ℤ) : h (j+1)=h j := by
    unfold h
    rw [←add_assoc,palmOnset_succ,palmOnset_succ,renewalGap_shift]
    rw [add_comm i j]
    ring
  have h0 : h 0=palmOnset ω i := by simp [h,palmOnset_zero]
  have hall (j : ℤ) : h j=h 0 := by
    induction j using Int.induction_on with
    | zero => rfl
    | succ i hi => rw [hstep,hi]
    | pred i hi =>
      have hh := hstep (-(i:ℤ)-1)
      rw [sub_add_cancel] at hh
      simpa [Int.natCast_succ,neg_add] using hh.symm.trans hi
  have hh := hall k
  rw [h0] at hh
  unfold h at hh
  linarith

/-- Every physical time lies in exactly one half-open renewal cycle,
because the genuine onsets are strictly increasing and diverge in
both directions by their deterministic minimum gaps. -/
theorem palmCycle_exists_unique (ω : RenewalSample) (u : ℝ) :
    ∃! j : ℤ,palmOnset ω j≤u ∧ u<palmOnset ω (j+1) := by
  have hex : ∃ j : ℤ,palmOnset ω j≤u := by
    obtain ⟨j,hj⟩ := exists_int_lt (u/26)
    by_cases hj0:j<0
    · refine ⟨j,?_⟩
      have hh := palmOnset_gap ω hj0
      rw [palmOnset_zero] at hh
      push_cast at hh
      linarith
    · have hu : 0<u := by
        have h := (Int.cast_nonneg (le_of_not_gt hj0) : 0≤(j:ℝ))
        linarith
      exact ⟨0,by simpa [palmOnset_zero] using hu.le⟩
  have hbdd : BddAbove {j : ℤ | palmOnset ω j≤u} := by
    obtain ⟨j,hj⟩ := exists_int_gt (max 0 (u/26))
    refine ⟨j,?_⟩
    intro k hk
    by_contra! h
    have hj0 : 0<j := by exact_mod_cast ((le_max_left _ _).trans_lt hj)
    have hG := palmOnset_gap ω hj0
    rw [palmOnset_zero] at hG
    have hK := (palmOnset_strictMono ω h).trans_le hk
    have h' := (le_max_right 0 (u/26)).trans_lt hj
    push_cast at hG
    linarith
  let j := sSup {j : ℤ | palmOnset ω j≤u}
  have hj : palmOnset ω j≤u := Int.csSup_mem (by simpa [Set.Nonempty] using hex) hbdd
  have hj' : u<palmOnset ω (j+1) := by
    by_contra! h
    have hle := le_csSup hbdd (show (j+1)∈{j : ℤ | palmOnset ω j≤u} from h)
    omega
  refine ⟨j,⟨hj,hj'⟩,?_⟩
  intro k hk
  rcases lt_trichotomy k j with h|h|h
  · have hh := (palmOnset_strictMono ω).monotone (Int.add_one_le_iff.mpr h)
    linarith [hk.2,hj]
  · exact h
  · have hh := (palmOnset_strictMono ω).monotone (Int.add_one_le_iff.mpr h)
    linarith [hk.1,hj']

def palmCycle (ω : RenewalSample) (u : ℝ) : ℤ :=
  Classical.choose (palmCycle_exists_unique ω u)

theorem palmCycle_spec (ω : RenewalSample) (u : ℝ) :
    palmOnset ω (palmCycle ω u)≤u ∧ u<palmOnset ω (palmCycle ω u+1) :=
  (Classical.choose_spec (palmCycle_exists_unique ω u)).1

theorem palmCycle_eq_iff (ω : RenewalSample) (u : ℝ) (j : ℤ) :
    palmCycle ω u=j ↔ palmOnset ω j≤u ∧ u<palmOnset ω (j+1) := by
  constructor
  · rintro rfl;exact palmCycle_spec _ _
  · intro h
    exact ((Classical.choose_spec (palmCycle_exists_unique ω u)).2 j h).symm

theorem palmCycle_measurable :
    Measurable (fun w : RenewalSample×ℝ=>palmCycle w.1 w.2) := by
  apply measurable_to_countable'
  intro j
  have h : (fun w : RenewalSample×ℝ=>palmCycle w.1 w.2) ⁻¹' ({j}:Set ℤ)=
      {w | palmOnset w.1 j≤w.2 ∧ w.2<palmOnset w.1 (j+1)} := by
    ext w;simp [palmCycle_eq_iff]
  rw [h]
  exact (measurableSet_le ((palmOnset_measurable j).comp measurable_fst) measurable_snd).inter
    (measurableSet_lt measurable_snd ((palmOnset_measurable (j+1)).comp measurable_fst))

end Caloric.Actual
