import Caloric.ActualRenewalHistory
import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Function.FactorsThrough

/-! Genuine chronology of the complete renewal past. Earlier history
is a measurable function of later history; no future gap is queried.
The resulting σ-algebras form an actual Mathlib filtration. -/
noncomputable section
open scoped ENNReal NNReal Topology
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function

theorem renewalPhaseShift_add (h s:ℝ)(w:RenewalPhase):
    renewalPhaseShift s (renewalPhaseShift h w)=renewalPhaseShift (h+s) w:=by
  let j:=palmCycle w.1 (w.2+h)
  let k:=palmCycle w.1 (w.2+(h+s))
  have hk:=palmCycle_spec w.1 (w.2+(h+s))
  change palmOnset w.1 k≤w.2+(h+s)∧w.2+(h+s)<palmOnset w.1 (k+1) at hk
  have h1:=palmOnset_cocycle w.1 j (k-j)
  have h2:=palmOnset_cocycle w.1 j (k-j+1)
  rw [show j+(k-j)=k by ring] at h1
  rw [show j+(k-j+1)=k+1 by ring] at h2
  have hSelect:palmCycle (palmShift j w.1) (w.2+h-palmOnset w.1 j+s)=k-j:=by
    apply (palmCycle_eq_iff _ _ _).mpr
    constructor <;> linarith [hk.1,hk.2]
  change renewalBranch (palmCycle (palmShift j w.1)
      (w.2+h-palmOnset w.1 j+s)) s (renewalBranch j h w)=renewalBranch k (h+s) w
  rw [hSelect]
  apply Prod.ext
  · change palmShift (k-j) (palmShift j w.1)=palmShift k w.1
    rw [palmShift_shift,sub_add_cancel]
  · change (w.2+h-palmOnset w.1 j)+s-palmOnset (palmShift j w.1) (k-j)=
      w.2+(h+s)-palmOnset w.1 k
    linarith

theorem palmOnset_past_eq {ω ν:RenewalSample}
    (h:∀k:ℤ,k<0→ω k=ν k){j:ℤ}(hj:j≤0):
    palmOnset ω j=palmOnset ν j:=by
  cases j with
  | ofNat k=>
    change (k:ℤ)≤0 at hj
    have h0:k=0:=by omega
    subst k
    exact (palmOnset_zero ω).trans (palmOnset_zero ν).symm
  | negSucc k=>
    change -(∑ i∈Finset.range (k+1),renewalGap ω (-(i:ℤ)-1))=
      -(∑ i∈Finset.range (k+1),renewalGap ν (-(i:ℤ)-1))
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl
    intro i hi
    unfold renewalGap
    rw [h (-(i:ℤ)-1) (by omega)]

theorem palmCycle_nonpositive {ω:RenewalSample}{u:ℝ}
    (hu:u<renewalGap ω 0):palmCycle ω u≤0:=by
  by_contra! h
  have hk:=palmCycle_spec ω u
  have H:= (palmOnset_strictMono ω).monotone (show (1:ℤ)≤palmCycle ω u from by omega)
  rw [show (1:ℤ)=0+1 by norm_num,palmOnset_succ,palmOnset_zero,zero_add] at H
  linarith [hk.1]

/-- Fill the invisible future with harmless deterministic values,
using a sufficiently long current gap so the reconstructed age is
inside its actual phase even for arbitrarily large age. -/
def renewalPastFill (v:RenewalPastView):RenewalPhase:=
  (fun k=>if hk:k<0 then v.1 ⟨k,hk⟩ else max 0 v.2+1,v.2)

theorem renewalPastFill_measurable:Measurable renewalPastFill:=by
  apply Measurable.prodMk
  · apply measurable_pi_iff.mpr
    intro k
    by_cases hk:k<0
    · simpa only [renewalPastFill,dif_pos hk,Function.comp_def] using
        (measurable_pi_apply (⟨k,hk⟩:RenewalPastIndex)).comp measurable_fst
    · simpa only [renewalPastFill,dif_neg hk] using (measurable_const.max measurable_snd).add_const 1
  · exact measurable_snd

theorem renewalPastFill_shares_past (w:RenewalPhase):
    ∀k:ℤ,k<0→(renewalPastFill (renewalPastView w)).1 k=w.1 k:=by
  intro k hk
  simp only [renewalPastFill,dif_pos hk,renewalPastView,renewalPast]

theorem renewalPastFill_phase {v:RenewalPastView}(hv:0≤v.2):
    renewalPastFill v∈renewalPhaseDomain:=by
  change 0≤v.2∧v.2<26+max 0 ((if hk:(0:ℤ)<0 then v.1 ⟨0,hk⟩ else max 0 v.2+1))
  rw [dif_neg (by norm_num:¬(0:ℤ)<0)]
  exact ⟨hv,by linarith [le_max_right (0:ℝ) v.2,le_max_right (0:ℝ) (max 0 v.2+1)]⟩

/-- For a normalized current phase, any earlier physical history is
computed only from the visible negative gaps and the current age. -/
theorem renewalPast_history_from_past (w:RenewalPhase)(hw:w∈renewalPhaseDomain)
    {s:ℝ}(hs:s≤0):
    renewalHistory s (renewalPastFill (renewalPastView w))=renewalHistory s w:=by
  let w' := renewalPastFill (renewalPastView w)
  have hSame:∀k:ℤ,k<0→w'.1 k=w.1 k:=renewalPastFill_shares_past w
  have hAge:w'.2=w.2:=rfl
  have hw':w'∈renewalPhaseDomain:=renewalPastFill_phase hw.1
  let k:=palmCycle w.1 (w.2+s)
  have hk:k≤0:=palmCycle_nonpositive (show w.2+s<renewalGap w.1 0 from by linarith [hw.2])
  have hLoc:=palmCycle_spec w.1 (w.2+s)
  have hLoc':palmCycle w'.1 (w'.2+s)=k:=by
    apply (palmCycle_eq_iff _ _ _).mpr
    have hOn:palmOnset w'.1 k=palmOnset w.1 k:=palmOnset_past_eq hSame hk
    rw [hAge,hOn]
    refine ⟨hLoc.1,?_⟩
    by_cases hk0:k=0
    · rw [hk0,show (0:ℤ)+1=1 by norm_num,show (1:ℤ)=0+1 by norm_num,
        palmOnset_succ,palmOnset_zero,zero_add]
      exact (add_le_of_nonpos_right hs).trans_lt (by rw [←hAge];exact hw'.2)
    · have hk1:k+1≤0:=by omega
      rw [palmOnset_past_eq hSame hk1]
      exact hLoc.2
  change renewalPastView (renewalPhaseShift s w')=renewalPastView (renewalPhaseShift s w)
  unfold renewalPhaseShift
  rw [hLoc']
  change renewalPastView (renewalBranch k s w')=renewalPastView (renewalBranch k s w)
  apply Prod.ext
  · funext i
    change w'.1 ((i:ℤ)+k)=w.1 ((i:ℤ)+k)
    exact hSame _ (add_neg_of_neg_of_nonpos i.property hk)
  · change w'.2+s-palmOnset w'.1 k=w.2+s-palmOnset w.1 k
    rw [hAge,palmOnset_past_eq hSame hk]

/-- Literal chronological factorization for t≤h on every initial
sample; the phase flow always normalizes the current gap. -/
theorem renewalHistory_factor (t h:ℝ)(hth:t≤h)(w:RenewalPhase):
    renewalHistory t w=renewalHistory (t-h) (renewalPastFill (renewalHistory h w)):=by
  let w' := renewalPhaseShift h w
  have hw':w'∈renewalPhaseDomain:=renewalPhaseShift_phase h w
  have H:=renewalPast_history_from_past w' hw' (s:=t-h) (sub_nonpos.mpr hth)
  change renewalHistory (t-h) (renewalPastFill (renewalHistory h w))=
    renewalHistory (t-h) (renewalPhaseShift h w) at H
  rw [H]
  unfold renewalHistory
  rw [renewalPhaseShift_add,show h+(t-h)=t by ring]

/-- The actual accepted-renewal history filtration. Arbitrary
external variables can be adjoined independently without revealing
future coordinates of the older clock. -/
def renewalPastFiltration:Filtration ℝ (inferInstance:MeasurableSpace RenewalPhase) where
  seq t:=MeasurableSpace.comap (renewalHistory t) inferInstance
  mono' :=by
    intro t h hth
    apply MeasurableSpace.comap_le_comap_of_eq_comp
      (renewalHistory (t-h)∘renewalPastFill)
      ((renewalHistory_measurable (t-h)).comp renewalPastFill_measurable)
    funext w
    exact renewalHistory_factor t h hth w
  le' t:=(renewalHistory_measurable t).comap_le

end Caloric.Actual
