import GridSqrt.FiniteMoments
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.Option

/-! Rotation-invariant finite auxiliary arrivals and strict prefix
receiver. This is the quantitative finite part of Lemma 3.2.
Draft; compiler verification pending. -/
noncomputable section
open scoped Classical
namespace GridSqrt
open Finset
open scoped BigOperators

def auxArrival (H : ℕ) (r : ℝ) (hr : 0≤r) (hHr : (H:ℝ)*r≤1) :
    FinLaw (Option (Fin H)) where
  mass w := match w with
    | none => 1-(H:ℝ)*r
    | some _ => r
  nonneg w := by cases w <;> simp [hr,sub_nonneg.mpr hHr]
  total := by
    rw [Fintype.sum_option]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring

def rankOf {H : ℕ} (w : Option (Fin H)) : ℕ :=
  match w with | none=>H | some k=>k.val

def arrivalPrefix {N H : ℕ} (w : Fin N→Option (Fin H)) (h : ℕ) : ℤ :=
  ∑ i, if rankOf (w i)<h then (1:ℤ) else 0

def optionBallot {N H : ℕ} (w : Fin N→Option (Fin H)) : Prop :=
  ∀ h : ℕ, 1≤h → h≤H → arrivalPrefix w h<(h:ℤ)

def arrivalHeight {N H : ℕ} (w : Fin N→Option (Fin H)) (t : ℕ) : ℤ :=
  (t:ℤ)-arrivalPrefix w t

theorem arrivalPrefix_mono {N H : ℕ} (w : Fin N→Option (Fin H))
    {s t : ℕ} (hst : s≤t) : arrivalPrefix w s≤arrivalPrefix w t := by
  unfold arrivalPrefix
  apply Finset.sum_le_sum
  intro i _
  by_cases hs : rankOf (w i)<s
  · rw [if_pos hs,if_pos (hs.trans_le hst)]
  · rw [if_neg hs]
    split <;> norm_num

theorem arrivalHeight_step {N H : ℕ} (w : Fin N→Option (Fin H)) (s : ℕ) :
    arrivalHeight w (s+1)≤arrivalHeight w s+1 := by
  unfold arrivalHeight
  push_cast
  linarith [arrivalPrefix_mono w (show s≤s+1 by omega)]

theorem arrivalHeight_zero {N H : ℕ} (w : Fin N→Option (Fin H)) :
    arrivalHeight w 0=0 := by simp [arrivalHeight,arrivalPrefix]

/-- Shift finite ranks down by s, fixing infinity. -/
def rankRotate {H : ℕ} (s : Fin H) : Equiv.Perm (Option (Fin H)) :=
  Equiv.optionCongr (finCycle s).symm

def rotated {N H : ℕ} (s : Fin H) (w : Fin N→Option (Fin H)) :
    Fin N→Option (Fin H) := fun i=>rankRotate s (w i)

theorem rankRotate_none {H : ℕ} (s : Fin H) :
    rankRotate s none=none := rfl
theorem rankRotate_some {H : ℕ} (s a : Fin H) :
    rankRotate s (some a)=some (a-s) := rfl

/-- Termwise wrap arithmetic for a cyclic prefix. -/
theorem rankRotate_indicator_nonwrap {H : ℕ} (s : Fin H) (a : Option (Fin H))
    {h : ℕ} (hh : h≤H) (hs : s.val+h≤H) :
    (if rankOf (rankRotate s a)<h then (1:ℤ) else 0)=
    (if rankOf a<s.val+h then 1 else 0)-
    (if rankOf a<s.val then 1 else 0) := by
  cases a with
  | none =>
    simp [rankRotate_none,rankOf,not_lt.mpr hh,not_lt.mpr hs,
      not_lt.mpr s.isLt.le]
  | some a =>
    simp only [rankRotate_some,rankOf]
    have he := Fin.intCast_val_sub_eq_sub_add_ite a s
    by_cases hsa : s≤a
    · rw [if_pos hsa] at he
      split_ifs <;> omega
    · rw [if_neg hsa] at he
      split_ifs <;> omega

theorem rankRotate_indicator_wrap {H : ℕ} (s : Fin H) (a : Option (Fin H))
    {h : ℕ} (hh : h≤H) (hs : H<s.val+h) :
    (if rankOf (rankRotate s a)<h then (1:ℤ) else 0)=
    (if rankOf a<H then 1 else 0)-
    (if rankOf a<s.val then 1 else 0)+
    (if rankOf a<s.val+h-H then 1 else 0) := by
  cases a with
  | none =>
    have h0 : ¬rankOf (rankRotate s none)<h := by simpa [rankRotate_none,rankOf] using not_lt.mpr hh
    have h1 : ¬rankOf (none : Option (Fin H))<H := by simp [rankOf]
    have h2 : ¬rankOf (none : Option (Fin H))<s.val := by simpa [rankOf] using not_lt.mpr s.isLt.le
    have h3 : ¬rankOf (none : Option (Fin H))<s.val+h-H := by
      change ¬H<s.val+h-H
      omega
    rw [if_neg h0,if_neg h1,if_neg h2,if_neg h3]
    norm_num
  | some a =>
    simp only [rankRotate_some,rankOf]
    have he := Fin.intCast_val_sub_eq_sub_add_ite a s
    by_cases hsa : s≤a
    · rw [if_pos hsa] at he
      split_ifs <;> omega
    · rw [if_neg hsa] at he
      split_ifs <;> omega

theorem rotated_prefix_nonwrap {N H : ℕ} (s : Fin H) (w : Fin N→Option (Fin H))
    {h : ℕ} (hh : h≤H) (hs : s.val+h≤H) :
    arrivalPrefix (rotated s w) h=arrivalPrefix w (s.val+h)-arrivalPrefix w s.val := by
  unfold arrivalPrefix rotated
  rw [←Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _=>rankRotate_indicator_nonwrap s (w i) hh hs)

theorem rotated_prefix_wrap {N H : ℕ} (s : Fin H) (w : Fin N→Option (Fin H))
    {h : ℕ} (hh : h≤H) (hs : H<s.val+h) :
    arrivalPrefix (rotated s w) h=
      arrivalPrefix w H-arrivalPrefix w s.val+arrivalPrefix w (s.val+h-H) := by
  unfold arrivalPrefix rotated
  rw [←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _=>rankRotate_indicator_wrap s (w i) hh hs)

theorem heightGood_optionBallot {N H : ℕ} (s : Fin H) (w : Fin N→Option (Fin H))
    (hg : heightGood (arrivalHeight w) H s.val) :
    optionBallot (rotated s w) := by
  intro h hh hH
  by_cases hs : s.val+h≤H
  · rw [rotated_prefix_nonwrap s w hH hs]
    have h0 := hg.1 (s.val+h) (by omega) hs
    unfold arrivalHeight at h0
    push_cast at h0
    omega
  · have hs' : H<s.val+h := by omega
    rw [rotated_prefix_wrap s w hH hs']
    have h0 := hg.2 (s.val+h-H) (by omega)
    rw [arrivalHeight_zero] at h0
    unfold arrivalHeight at h0
    have hc : ((s.val+h-H:ℕ):ℤ)=(s.val:ℤ)+h-H := by omega
    rw [hc] at h0
    omega

/-- Pointwise finite-cycle lower bound; no assumption of exchangeability
needed at this deterministic stage. -/
theorem count_good_rotations {N H : ℕ} (w : Fin N→Option (Fin H)) :
    (H:ℤ)-arrivalPrefix w H ≤
      ∑ s : Fin H, if optionBallot (rotated s w) then (1:ℤ) else 0 := by
  let A := arrivalHeight w
  by_cases hg : 0<A H-A 0
  · have hH : 0<H := by
      by_contra! h
      have hz : H=0 := by omega
      subst H
      simp [A,arrivalHeight,arrivalPrefix] at hg
    have hcount := heightGood_count hH (fun t _=>arrivalHeight_step w t) hg
    let F := Finset.univ.filter (fun s : Fin H => optionBallot (rotated s w))
    let f (s : ℕ) : Fin H := if hs : s<H then ⟨s,hs⟩ else ⟨0,hH⟩
    have hf : Set.MapsTo f (goodStarts A H) F := by
      intro s hs
      have hh : s∈(Finset.range H).filter (heightGood A H) := by simpa [goodStarts] using hs
      have hs' := Finset.mem_range.mp (Finset.mem_filter.mp hh).1
      simp only [F,Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and,
        f,dif_pos hs']
      exact heightGood_optionBallot ⟨s,hs'⟩ w (Finset.mem_filter.mp hh).2
    have hi : Set.InjOn f (goodStarts A H) := by
      intro s hs t ht he
      have hs' : s<H := Finset.mem_range.mp (Finset.mem_filter.mp (by simpa [goodStarts] using hs)).1
      have ht' : t<H := Finset.mem_range.mp (Finset.mem_filter.mp (by simpa [goodStarts] using ht)).1
      have hh := congrArg Fin.val he
      simpa [f,hs',ht'] using hh
    have hc := hcount.trans (Finset.card_le_card_of_injOn f hf hi)
    have hcast : ((A H-A 0).toNat:ℤ)≤(F.card:ℤ) := by exact_mod_cast hc
    rw [Int.toNat_of_nonneg hg.le] at hcast
    rw [show A H-A 0=(H:ℤ)-arrivalPrefix w H by unfold A;rw [arrivalHeight_zero];simp [arrivalHeight]]
      at hcast
    rw [←Finset.sum_filter,Finset.sum_const]
    simpa [F] using hcast
  · have he : A H-A 0=(H:ℤ)-arrivalPrefix w H := by
      unfold A
      rw [arrivalHeight_zero]
      simp [arrivalHeight]
    have hn : (H:ℤ)-arrivalPrefix w H≤0 := by rw [←he]; exact le_of_not_gt hg
    exact hn.trans (Finset.sum_nonneg fun s _=>by split <;> norm_num)

/-- Rotation preserves equal finite-arrival weight exactly. -/
theorem auxArrival_rotation_mass {H : ℕ} {r : ℝ} (hr : 0≤r)
    (hHr : (H:ℝ)*r≤1) (s : Fin H) (a : Option (Fin H)) :
    (auxArrival H r hr hHr).mass (rankRotate s a)=
      (auxArrival H r hr hHr).mass a := by
  cases a <;> rfl

theorem auxArrival_avg_rotated {N H : ℕ} {r : ℝ} (hr : 0≤r)
    (hHr : (H:ℝ)*r≤1) (s : Fin H) (X : (Fin N→Option (Fin H))→ℝ) :
    ((auxArrival H r hr hHr).tensor N).avg (fun w=>X (rotated s w))=
      ((auxArrival H r hr hHr).tensor N).avg X := by
  let e : (Fin N→Option (Fin H))≃(Fin N→Option (Fin H)) :=
    {toFun:=rotated s
     invFun:=fun w i=>(rankRotate s).symm (w i)
     left_inv:=by intro w;funext i;exact (rankRotate s).symm_apply_apply _
     right_inv:=by intro w;funext i;exact (rankRotate s).apply_symm_apply _}
  unfold FinLaw.avg
  apply Fintype.sum_equiv e
  intro w
  change ((auxArrival H r hr hHr).tensor N).mass w*X (rotated s w)=
    ((auxArrival H r hr hHr).tensor N).mass (rotated s w)*X (rotated s w)
  congr 1
  unfold FinLaw.tensor rotated
  simp_rw [auxArrival_rotation_mass hr hHr s]

theorem auxArrival_finite_mass {H : ℕ} {r : ℝ} (hr : 0≤r)
    (hHr : (H:ℝ)*r≤1) :
    (auxArrival H r hr hHr).prob (fun a=>rankOf a<H)=(H:ℝ)*r := by
  unfold FinLaw.prob FinLaw.avg
  rw [Fintype.sum_option]
  dsimp only
  have h0 : ¬rankOf (none : Option (Fin H))<H := by simp [rankOf]
  have hs (i : Fin H) : rankOf (some i)<H := i.isLt
  rw [if_neg h0,mul_zero,zero_add]
  calc
    _ = ∑ i : Fin H,r := by
      apply Finset.sum_congr rfl
      intro i _
      rw [if_pos (hs i),mul_one]
      rfl
    _ = _ := by simp [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem auxArrival_expectation {N H : ℕ} {r : ℝ} (hr : 0≤r)
    (hHr : (H:ℝ)*r≤1) :
    ((auxArrival H r hr hHr).tensor N).avg
      (fun w=>(arrivalPrefix w H:ℝ))=(N:ℝ)*(H:ℝ)*r := by
  let P := auxArrival H r hr hHr
  have he (w : Fin N→Option (Fin H)) :
      (arrivalPrefix w H:ℝ)=∑ i,if rankOf (w i)<H then (1:ℝ) else 0 := by
    unfold arrivalPrefix
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    split <;> norm_num
  simp_rw [he,FinLaw.avg_sum]
  change (∑ i : Fin N,(P.tensor N).avg (fun w=>if rankOf (w i)<H then (1:ℝ) else 0))=_
  have hi (i : Fin N) : (P.tensor N).avg
      (fun w=>if rankOf (w i)<H then (1:ℝ) else 0)=P.prob (fun a=>rankOf a<H) := by
    calc
      _ = P.avg (fun a=>if rankOf a<H then (1:ℝ) else 0) :=
        P.avg_single_coord _ i
      _ = _ := by
        unfold FinLaw.prob
        congr 1
        funext a
        by_cases ha : rankOf a<H <;> simp [ha]
  simp_rw [hi]
  have hP : P.prob (fun a=>rankOf a<H)=(H:ℝ)*r := auxArrival_finite_mass hr hHr
  rw [hP,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

/-- The exact finite auxiliary ballot lower probability, with equal mass
r at every finite step and N independent coordinates. -/
theorem auxiliary_ballot_lower {N H : ℕ} {r : ℝ} (hH : 0<H)
    (hr : 0≤r) (hHr : (H:ℝ)*r≤1) :
    1-(N:ℝ)*r≤((auxArrival H r hr hHr).tensor N).prob optionBallot := by
  let P := (auxArrival H r hr hHr).tensor N
  have hpoint (w : Fin N→Option (Fin H)) : (H:ℝ)-(arrivalPrefix w H:ℝ) ≤
      ∑ s : Fin H,if optionBallot (rotated s w) then (1:ℝ) else 0 := by
    have h := count_good_rotations w
    exact_mod_cast h
  have hh := P.avg_mono hpoint
  rw [FinLaw.avg_sub,FinLaw.avg_const,FinLaw.avg_sum] at hh
  have he : P.avg (fun w=>(arrivalPrefix w H:ℝ))=(N:ℝ)*(H:ℝ)*r :=
    auxArrival_expectation hr hHr
  rw [he] at hh
  have hrot (s : Fin H) : P.avg (fun w=>if optionBallot (rotated s w) then (1:ℝ) else 0)=
      P.prob optionBallot := by
    exact auxArrival_avg_rotated (N:=N) hr hHr s (fun w=>if optionBallot w then (1:ℝ) else 0)
  simp_rw [hrot,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  change 1-(N:ℝ)*r≤P.prob optionBallot
  apply (le_of_mul_le_mul_left _ (show (0:ℝ)<H by exact_mod_cast hH))
  linarith [show (H:ℝ)*(1-(N:ℝ)*r)=H-(N:ℝ)*H*r by ring]

end GridSqrt
