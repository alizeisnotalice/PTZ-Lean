import Caloric.ActualJointListContact
import Caloric.ActualSurvivalListBound
import Caloric.ActualRenewalResidualAtTime

/-! The actual normalized chronological list. Its youngest length
is exactly one, older lengths are true geometric powers, and all
physical onsets come from the exact stationary renewal phase laws.
This matches the already established literal finite-list delay and
true survival density at scale a = B^(N-1). -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real

abbrev ClockListPhase (N:ℕ):=Fin N→ RenewalPhase

def normalizedListScale (B N:ℕ):ℝ≥0:=⟨(B:ℝ)^(N-1),by positivity⟩
def normalizedListLength (B N:ℕ)(k:Fin N):ℝ:=
  (normalizedListScale B N:ℝ)*anchorRad B k

def normalizedListOnset (B N:ℕ)(w:ClockListPhase N)(k:Fin N)(i:ℤ):ℝ:=
  normalizedListLength B N k*renewalOnset (w k) i

def normalizedListOnsetAll (B N:ℕ)(w:ClockListPhase N)(k:ℕ)(i:ℤ):ℝ:=
  if h:k<N then normalizedListOnset B N w ⟨k,h⟩ i else 0

lemma normalizedListScale_ge_one {B N:ℕ}(hB:1≤B):1≤normalizedListScale B N := by
  change (1:ℝ)≤(B:ℝ)^(N-1)
  exact one_le_pow₀ (by exact_mod_cast hB)

lemma normalizedListLength_power {B N:ℕ}(hB:0<B)(k:Fin N):
    normalizedListLength B N k=(B:ℝ)^((N-1)-(k:ℕ)) := by
  unfold normalizedListLength normalizedListScale anchorRad
  change (B:ℝ)^(N-1)*(B:ℝ)⁻¹^(k:ℕ)=(B:ℝ)^(N-1-(k:ℕ))
  have hK:(k:ℕ)≤N-1:=by omega
  rw [inv_pow,←pow_sub₀ (B:ℝ) (by exact_mod_cast hB.ne') hK]

lemma normalizedListLength_ge_one {B N:ℕ}(hB:1≤B)(k:Fin N):1≤normalizedListLength B N k := by
  rw [normalizedListLength_power (by omega :0<B)]
  exact one_le_pow₀ (by exact_mod_cast hB)

def listNewest {N:ℕ}(hN:0<N):Fin N:=⟨N-1,by omega⟩

lemma normalizedListLength_newest {B N:ℕ}(hB:0<B)(hN:0<N):
    normalizedListLength B N (listNewest hN)=1 := by
  rw [normalizedListLength_power hB]
  simp [listNewest]

lemma normalizedListOnset_continuous (B N:ℕ)(k:Fin N)(i:ℤ):
    Continuous (fun w:ClockListPhase N=>normalizedListOnset B N w k i) :=
  continuous_const.mul ((renewalOnset_continuous i).comp (continuous_apply k))

lemma normalizedListOnset_gap {B N:ℕ}(hB:1≤B)(w:ClockListPhase N)(k:Fin N)
    {i j:ℤ}(hij:i<j):
    26*normalizedListLength B N k*((j-i:ℤ):ℝ)≤normalizedListOnset B N w k j-normalizedListOnset B N w k i := by
  have hGap:=palmOnset_gap (w k).1 hij
  unfold normalizedListOnset renewalOnset
  have h:=mul_le_mul_of_nonneg_left hGap (show 0≤normalizedListLength B N k from zero_le_one.trans (normalizedListLength_ge_one hB k))
  push_cast at h ⊢
  convert h using 1 <;> ring

lemma normalizedListOnset_integer_gap {B N:ℕ}(hB:1≤B)(w:ClockListPhase N)(k:Fin N)
    {i j:ℤ}(hij:i<j):
    ((j-i:ℤ):ℝ)≤normalizedListOnset B N w k j-normalizedListOnset B N w k i := by
  have h:=normalizedListOnset_gap hB w k hij
  have hD:0≤((j-i:ℤ):ℝ):=by exact_mod_cast (sub_nonneg.2 hij.le)
  nlinarith [mul_nonneg (sub_nonneg.2 (normalizedListLength_ge_one hB k)) hD]

lemma normalizedListOnsetAll_source_gap {B N:ℕ}(hB:1≤B)(w:ClockListPhase N):
    ∀k<N,∀i j:ℤ,i<j→26*(normalizedListScale B N:ℝ)*anchorRad B k≤
      normalizedListOnsetAll B N w k j-normalizedListOnsetAll B N w k i := by
  intro k hk i j hij
  unfold normalizedListOnsetAll
  rw [dif_pos hk,dif_pos hk]
  have h:=normalizedListOnset_gap hB w ⟨k,hk⟩ hij
  have hD:(1:ℝ)≤((j-i:ℤ):ℝ):=by exact_mod_cast (show (1:ℤ)≤j-i by omega)
  have hP:0≤normalizedListLength B N ⟨k,hk⟩:=zero_le_one.trans (normalizedListLength_ge_one hB _)
  unfold normalizedListLength at h hP
  nlinarith [mul_nonneg hP (sub_nonneg.2 hD)]

theorem normalizedListDomain_eq_source {C:Set (Spatial 1)}(B N:ℕ)(w:ClockListPhase N):
    actualListDomain C (normalizedListLength B N) (normalizedListOnset B N) w=
      (compactAbsorbingTarget C B (normalizedListScale B N:ℝ) (normalizedListOnsetAll B N w) (some N))ᶜ := by
  ext z
  unfold actualListDomain compactAbsorbingTarget
  change (z.1∉C∨timeValue z.2∈listWindowOpen (normalizedListLength B N) (normalizedListOnset B N w))↔
    ¬(z.1∈C∧∀k:ℕ,k<N→ timeValue z.2∉clockOpenWindows ((normalizedListScale B N:ℝ)*anchorRad B k) (normalizedListOnsetAll B N w k))
  push_neg
  constructor
  · rintro (h|h) hc
    · exact (h hc).elim
    · obtain ⟨k,hk⟩:=mem_iUnion.mp h
      refine ⟨k,k.isLt,?_⟩
      have he:normalizedListOnsetAll B N w k=normalizedListOnset B N w k:=by
        funext i;unfold normalizedListOnsetAll;rw [dif_pos k.isLt]
      rwa [he]
  · intro h
    by_cases hc:z.1∈C
    · obtain ⟨k,hk,h⟩:=h hc
      right
      refine mem_iUnion.mpr ⟨⟨k,hk⟩,?_⟩
      have he:normalizedListOnsetAll B N w k=normalizedListOnset B N w ⟨k,hk⟩:=by
        funext i;unfold normalizedListOnsetAll;rw [dif_pos hk]
      rwa [←he]
    · exact Or.inl hc

lemma normalizedList_future_starts {B N:ℕ}(hB:1≤B)(hN:0<N)(w:ClockListPhase N):
    ∀t:ℝ,∃a∈listWindowStarts (normalizedListOnset B N w),t≤a := by
  intro t
  let k:Fin N:=⟨0,hN⟩
  let i:ℤ:=⌈|t-normalizedListOnset B N w k 0|⌉+1
  have hi:0< i:=by
    have hc:=Int.le_ceil |t-normalizedListOnset B N w k 0|
    have h:(0:ℝ)<(i:ℝ):=by
      unfold i
      push_cast
      linarith [hc,abs_nonneg (t-normalizedListOnset B N w k 0)]
    exact_mod_cast h
  have hGap:=normalizedListOnset_integer_gap hB w k hi
  have hI:(t-normalizedListOnset B N w k 0)≤(i:ℝ):=by
    unfold i;push_cast;linarith [le_abs_self (t-normalizedListOnset B N w k 0),Int.le_ceil |t-normalizedListOnset B N w k 0|]
  exact ⟨normalizedListOnset B N w k i,mem_iUnion.mpr ⟨k,i,rfl⟩,by push_cast at hGap;linarith⟩

lemma normalizedList_past_ends {B N:ℕ}(hB:1≤B)(hN:0<N)(w:ClockListPhase N):
    ∀t:ℝ,∃a∈listWindowEnds (normalizedListLength B N) (normalizedListOnset B N w),a<t := by
  intro t
  let k:Fin N:=⟨0,hN⟩
  let i:ℤ:=-(⌈|normalizedListOnset B N w k 0+normalizedListLength B N k-t|⌉+1)
  have hi:i<0:=by
    have h:0<(⌈|normalizedListOnset B N w k 0+normalizedListLength B N k-t|⌉+1:ℤ):=by
      exact_mod_cast (show (0:ℝ)<((⌈|normalizedListOnset B N w k 0+normalizedListLength B N k-t|⌉:ℤ):ℝ)+1 from by linarith [Int.le_ceil |normalizedListOnset B N w k 0+normalizedListLength B N k-t|,abs_nonneg (normalizedListOnset B N w k 0+normalizedListLength B N k-t)])
    unfold i;omega
  have hGap:=normalizedListOnset_integer_gap hB w k hi
  have hI:normalizedListOnset B N w k 0+normalizedListLength B N k-t< -(i:ℝ) := by
    unfold i;push_cast
    linarith [le_abs_self (normalizedListOnset B N w k 0+normalizedListLength B N k-t),
      Int.le_ceil |normalizedListOnset B N w k 0+normalizedListLength B N k-t|]
  exact ⟨normalizedListOnset B N w k i+normalizedListLength B N k,mem_iUnion.mpr ⟨k,i,rfl⟩,
    by push_cast at hGap;linarith⟩

lemma normalizedList_newest_open {B N:ℕ}(hB:0<B)(hN:0<N)(w:ClockListPhase N)(t:ℝ):
    t∈clockOpenWindows (normalizedListLength B N (listNewest hN)) (normalizedListOnset B N w (listNewest hN)) ↔
      renewalActualOpenAt t (w (listNewest hN)) := by
  rw [normalizedListLength_newest hB hN]
  unfold normalizedListOnset
  rw [normalizedListLength_newest hB hN]
  simp only [one_mul]
  rfl

end Caloric.Actual
