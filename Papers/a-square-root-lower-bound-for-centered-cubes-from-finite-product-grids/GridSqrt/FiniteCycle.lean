import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! Finite Raney lower-count lemma by last visits on a single finite walk.
This avoids a two-sided infinite walk and modular hitting times.
Draft source; independent compiler verification pending. -/
noncomputable section
namespace GridSqrt
open Finset
open scoped BigOperators

/-- Every path with integer increments at most one crosses every
intermediate integer level during an upward passage. -/
theorem upward_hits {A : ℕ→ℤ} {H : ℕ}
    (hstep : ∀ t<H, A (t+1) ≤ A t+1) {l r : ℕ} {v : ℤ}
    (hlr : l≤r) (hrH : r≤H) (hl : A l≤v) (hr : v≤A r) :
    ∃ t, l≤t ∧ t≤r ∧ A t=v := by
  induction r with
  | zero =>
    have h : l=0 := by omega
    subst l
    exact ⟨0,le_rfl,le_rfl,le_antisymm hl hr⟩
  | succ r ih =>
    by_cases he : l=r+1
    · subst l
      exact ⟨r+1,le_rfl,le_rfl,le_antisymm hl hr⟩
    · have hlr' : l≤r := by omega
      by_cases hv : v≤A r
      · obtain ⟨t,hlt,htr,he⟩ := ih hlr' (by omega) hv
        exact ⟨t,hlt,by omega,he⟩
      · have ht := hstep r (by omega)
        refine ⟨r+1,hlr,le_rfl,?_⟩
        omega

/-- A start stays strictly above its initial level over the remaining
suffix of the period and then the translated prefix.
The actual cyclic increments formulation is equivalent by telescoping. -/
def heightGood (A : ℕ→ℤ) (H s : ℕ) : Prop :=
  (∀ t, s<t → t≤H → A s<A t) ∧
  (∀ t, t≤s → A s<A H-A 0+A t)

def goodStarts (A : ℕ→ℤ) (H : ℕ) : Finset ℕ := by
  classical
  exact (range H).filter (heightGood A H)

theorem heightGood_count {A : ℕ→ℤ} {H : ℕ}
    (hH : 0<H) (hstep : ∀ t<H, A (t+1)≤A t+1)
    (hg : 0 < A H-A 0) :
    (A H-A 0).toNat ≤ (goodStarts A H).card := by
  classical
  let g := A H-A 0
  let S := (range H).image A
  have hS : S.Nonempty := ⟨A 0,mem_image.mpr ⟨0,mem_range.mpr hH,rfl⟩⟩
  let M := S.min' hS
  have hmin : ∀ t<H, M≤A t := by
    intro t ht
    exact S.min'_le _ (mem_image.mpr ⟨t,mem_range.mpr ht,rfl⟩)
  have hM0 : M≤A 0 := hmin 0 hH
  obtain ⟨s₀,hs₀,hMs₀⟩ := mem_image.mp (S.min'_mem hS)
  have hs₀' : s₀<H := mem_range.mp hs₀
  have hgNat : (g.toNat:ℤ)=g := Int.toNat_of_nonneg hg.le
  let level : Fin g.toNat → ℤ := fun k => M+(k.val:ℤ)
  have hLevel (k : Fin g.toNat) : M≤level k ∧ level k<M+g := by
    unfold level
    have hk : (k.val:ℤ)<(g.toNat:ℤ) := by exact_mod_cast k.isLt
    rw [hgNat] at hk
    exact ⟨by omega,by omega⟩
  let Lset (k : Fin g.toNat) := (range H).filter (fun s => A s=level k)
  have hL (k : Fin g.toNat) : (Lset k).Nonempty := by
    obtain ⟨hl,hr⟩ := hLevel k
    have hend : level k < A H := by unfold g at hr; omega
    obtain ⟨t,ht₀,htH,ht⟩ :=
      upward_hits (r:=H) hstep hs₀'.le le_rfl (by rw [hMs₀];exact hl) hend.le
    have htH' : t<H := lt_of_le_of_ne htH (fun he=>hend.ne (by simpa [he] using ht.symm))
    exact ⟨t,mem_filter.mpr ⟨mem_range.mpr htH',ht⟩⟩
  let last (k : Fin g.toNat) : ℕ := (Lset k).max' (hL k)
  have hlast (k : Fin g.toNat) : last k<H ∧ A (last k)=level k := by
    have h := (Lset k).max'_mem (hL k)
    exact ⟨mem_range.mp (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  have hlastMax (k : Fin g.toNat) (t : ℕ) (htH : t<H) (ht : A t=level k) :
      t≤last k :=
    (Lset k).le_max' t (mem_filter.mpr ⟨mem_range.mpr htH,ht⟩)
  have hgood (k : Fin g.toNat) : heightGood A H (last k) := by
    obtain ⟨hl,hr⟩ := hLevel k
    obtain ⟨hsH,hs⟩ := hlast k
    have hend : level k < A H := by unfold g at hr; omega
    constructor
    · intro t hst htH
      rw [hs]
      by_contra! hat
      obtain ⟨v,hv₁,hv₂,hv₃⟩ := upward_hits (r:=H) hstep htH le_rfl hat hend.le
      have hvH : v<H := lt_of_le_of_ne hv₂ (fun he=>hend.ne (by simpa [he] using hv₃.symm))
      have hle := hlastMax k v hvH hv₃
      omega
    · intro t ht
      have htH : t<H := by omega
      have hh := hmin t htH
      rw [hs]
      unfold g at hr
      omega
  let Good : Finset ℕ := goodStarts A H
  let inject : Fin g.toNat → {s : ℕ // s∈Good} := fun k =>
    ⟨last k, by
      change last k ∈ goodStarts A H
      unfold goodStarts
      exact mem_filter.mpr ⟨mem_range.mpr (hlast k).1,hgood k⟩⟩
  have hinj : Function.Injective inject := by
    intro k k' h
    have he : last k=last k' := congrArg Subtype.val h
    have hlev : level k=level k' := by
      rw [←(hlast k).2,←(hlast k').2,he]
    apply Fin.ext
    unfold level at hlev
    omega
  have hcard := Fintype.card_le_of_injective inject hinj
  simpa [Good,g] using hcard

/-- Prefix height for the original integer increments 1-r_i. -/
def walkHeight (R : ℕ→ℕ) (t : ℕ) : ℤ :=
  (t:ℤ)-∑ i∈range t,(R i:ℤ)

theorem walkHeight_step (R : ℕ→ℕ) (t : ℕ) :
    walkHeight R (t+1) ≤ walkHeight R t+1 := by
  unfold walkHeight
  rw [sum_range_succ]
  push_cast
  have h : 0≤(R t:ℤ) := by positivity
  linarith

theorem walkHeight_zero (R : ℕ→ℕ) : walkHeight R 0=0 := by simp [walkHeight]

/-- Finite-cycle lower count used in the proof of Lemma 3.2.
This counts actual start indices of the original integer arrival vector. -/
theorem raney_height_count (R : ℕ→ℕ) {H : ℕ} (hH : 0<H) :
    H-(∑ i∈range H,R i) ≤
      (goodStarts (walkHeight R) H).card := by
  let Q := ∑ i∈range H,R i
  by_cases hq : Q<H
  · have he : walkHeight R H-walkHeight R 0=(H:ℤ)-(Q:ℤ) := by
      rw [walkHeight_zero, walkHeight,sub_zero]
      simp [Q]
    have hg : 0<walkHeight R H-walkHeight R 0 := by rw [he]; omega
    have h := heightGood_count hH (fun t _=>walkHeight_step R t) hg
    rw [he] at h
    change H-Q ≤ _
    omega
  · have he : H-(∑ i∈range H,R i)=0 := by change H-Q=0; omega
    rw [he]
    exact Nat.zero_le _

end GridSqrt
