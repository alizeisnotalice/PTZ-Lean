import Directional.AnnularCombine
namespace Directional
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000
namespace Example

def GlobalLeaf:= Σ n:{n:ℕ//2 ≤ n},word n.val
def timeOf (i:GlobalLeaf):ℝ:=t i.2
def heightOf (i:GlobalLeaf):ℝ:=z i.2
def numberOf (i:GlobalLeaf):ℕ:=leafNumber i.2

lemma numberOf_injective:Function.Injective numberOf:=by
  rintro ⟨⟨n,hn⟩,s⟩ ⟨⟨m,hm⟩,w⟩ he
  have he0:leafNumber s=leafNumber w:=he
  have hnm:=leafNumber_same_block hn hm s w he0
  subst m
  change leafNumber s=leafNumber w at he0
  have hidx:(wordCode n s).val=(wordCode n w).val:=by
    simp only [leafNumber] at he0
    omega
  have hsw:s=w:=(wordCode n).injective (Fin.ext hidx)
  subst w
  rfl

lemma separated_of_number {I:Type*} (f:I→ℕ) (hf:Function.Injective f):
    separated (fun i=>q^(f i)):=by
  intro i j hij
  rcases lt_or_gt_of_ne (fun he=>hij (hf he)) with h|h
  · right
    have H:q^(f j) ≤ q^(f i+1):=pow_le_pow_of_le_one q_pos.le q_le_one (by omega)
    rw [pow_succ] at H
    calc
      1000000*q^(f j) ≤ 1000000*(q^(f i)*q):=mul_le_mul_of_nonneg_left H (by norm_num)
      _=q^(f i):=by norm_num [q];ring
  · left
    have H:q^(f i) ≤ q^(f j+1):=pow_le_pow_of_le_one q_pos.le q_le_one (by omega)
    rw [pow_succ] at H
    calc
      1000000*q^(f i) ≤ 1000000*(q^(f j)*q):=mul_le_mul_of_nonneg_left H (by norm_num)
      _=q^(f j):=by norm_num [q];ring
lemma timeOf_separated:separated timeOf:=separated_of_number numberOf numberOf_injective
lemma t_separated (n:ℕ):separated (fun s:word n=>t s):=by
  refine separated_of_number (fun s:word n=>leafNumber s) ?_
  intro s w h
  change leafNumber s=leafNumber w at h
  unfold leafNumber at h
  exact (wordCode n).injective (Fin.ext (by omega))

lemma q_scales_sep {j k:ℕ} (h:j < k):
    rho k ≤ rho j*q:=by
  unfold rho
  rw [←pow_succ]
  exact pow_le_pow_of_le_one q_pos.le q_le_one (by omega)

lemma sigma_scales_sep {j k:ℕ} (h:j < k):
    sigma k ≤ sigma j*q:=by
  unfold sigma
  rw [←pow_succ]
  exact pow_le_pow_of_le_one q_pos.le q_le_one (by omega)

lemma delta_antitone (n:ℕ):Antitone (delta n):=antitone_nat_of_succ_le
  (fun k=>(delta_succ_le n k).trans (by
    simpa using mul_le_mul_of_nonneg_left q2_lt_one.le (delta_pos n k).le))
lemma actual_delta_sep (n:ℕ):groupSeparated (delta n) (fun _=>tau n):=by
  intro j k hjk
  have h1:delta n k ≤ delta n (j+1):=delta_antitone n (by omega)
  have h2:delta n k/tau n ≤ delta n (j+1)/tau n:=div_le_div_of_nonneg_right h1 (tau_pos n).le
  have H:=h2.trans (delta_sep n j)
  refine H.trans_eq ?_
  norm_num [q];ring

lemma amplitude_antitone_shift:Antitone (fun j=>amplitude (j+2)):=antitone_nat_of_succ_le
  (fun j=>by
    rw [show j+1+2=j+2+1 by omega]
    exact (amplitude_step_le (by omega)).trans (by
      simpa using mul_le_mul_of_nonneg_left q2_lt_one.le (amplitude_pos _).le))

lemma actual_amplitude_sep:groupSeparated (fun j=>amplitude (j+2)) (fun j=>tau (j+2)):=by
  intro j k hjk
  have hk:k= k-1+1:=by omega
  have hj:j ≤ k-1:=by omega
  have ha:amplitude (k-1+2) ≤ amplitude (j+2):=amplitude_antitone_shift hj
  have H:amplitude (k+2)/tau (k+2)=q^2*amplitude (k-1+2):=by
    have he:k+2=k-1+2+1:=by omega
    rw [he,amplitude_sep (by omega)]
  rw [H]
  have hh:=mul_le_mul_of_nonneg_left ha (sq_nonneg q)
  refine hh.trans_eq ?_
  norm_num [q];ring

def exception (c d r:ℝ):Prop:=|c| *r/10< |d| ∧ |d|<10*|c| *r

lemma exceptional_unique {c d:ℝ} {r:ℕ→ℝ}
    (hr:∀ k,0<r k) (hsep:∀ j k,j < k → r k ≤ r j*q)
    {j k:ℕ} (hj:exception c d (r j)) (hk:exception c d (r k)):
    j=k:=by
  by_contra! hne
  have hc:0 < |c|:=by
    by_contra! H
    have he:|c|=0:=le_antisymm H (abs_nonneg _)
    have hh:=hj.2
    rw [he,mul_zero,zero_mul] at hh
    exact (not_lt_of_ge (abs_nonneg _)) hh
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · have H:=mul_le_mul_of_nonneg_left (hsep j k hlt) hc.le
    have H':|c| *r k ≤ q*(|c| *r j):=by nlinarith
    have hh:=mul_pos hc (hr j)
    unfold exception at hj hk
    norm_num [q] at H'
    linarith [hj.1,hk.2]
  · have H:=mul_le_mul_of_nonneg_left (hsep k j hgt) hc.le
    have H':|c| *r j ≤ q*(|c| *r k):=by nlinarith
    have hh:=mul_pos hc (hr k)
    unfold exception at hj hk
    norm_num [q] at H'
    linarith [hk.1,hj.2]

lemma ordinary_difference {c d r:ℝ} (hr:0<r) (h:¬exception c d r):
    (9/10)*max (|c| *r) |d| ≤ |c*r-d| ∧ |c*r-d| ≤ (11/10)*max (|c| *r) |d|:=by
  have H1:=abs_sub_abs_le_abs_sub (c*r) d
  have H2:=abs_sub_abs_le_abs_sub d (c*r)
  have H3:=abs_sub (c*r) d
  rw [abs_mul,abs_of_pos hr] at H1 H2 H3
  rw [abs_sub_comm] at H2
  unfold exception at h
  push_neg at h
  by_cases hcd:|d| ≤ |c| *r
  · rw [max_eq_left hcd]
    have hd:|d| ≤ |c| *r/10:=by
      by_contra! HD
      have hh:=h HD
      have hp:0 ≤ |c| *r:=mul_nonneg (abs_nonneg _) hr.le
      linarith
    constructor <;> linarith
  · have hcd':|c| *r ≤ |d|:=le_of_lt (lt_of_not_ge hcd)
    rw [max_eq_right hcd']
    have hd:10*(|c| *r) ≤ |d|:=by
      by_contra! HD
      have hp:0 ≤ |c| *r:=mul_nonneg (abs_nonneg _) hr.le
      have Hlt:|c| *r/10 < |d|:=by linarith
      exact (not_le_of_gt HD) (by linarith [h Hlt])
    constructor <;> linarith

def detW {n:ℕ} (a:word n) (k:ℕ) (A B c d:ℝ):ℝ:=
  c*(B+prefixD a k)-d*(A+prefixC a k)

lemma detW_update {n:ℕ} (a:word n) {k:ℕ} (hk:k<n) (A B c d:ℝ):
    detW (Function.update a ⟨k,hk⟩ true) (k+1) A B c d-
    detW (Function.update a ⟨k,hk⟩ false) (k+1) A B c d=
    delta n k*(c*rho k-d):=by
  have hpre (b:Bool) : PrefixEq a (Function.update a ⟨k,hk⟩ b) k:=by
    intro j hj
    rw [Function.update_of_ne (by intro H;have he:=congrArg Fin.val H;change j.val=k at he;omega)]
  have hC (b:Bool):prefixC (Function.update a ⟨k,hk⟩ b) (k+1)=prefixC a k+bitValue b*delta n k:=by
    unfold prefixC
    rw [Finset.sum_range_succ]
    have H:∑ j∈Finset.range k,digit (Function.update a ⟨k,hk⟩ b) j*delta n j=
      ∑ j∈Finset.range k,digit a j*delta n j:=by
      apply Finset.sum_congr rfl
      intro j hj
      rw [digit_eq_of_prefix (hpre b) (Finset.mem_range.mp hj)]
    rw [H,show digit (Function.update a ⟨k,hk⟩ b) k=bitValue b by simp [digit,hk,Function.update_self]]
    ring
  have hD (b:Bool):prefixD (Function.update a ⟨k,hk⟩ b) (k+1)=prefixD a k+bitValue b*delta n k*rho k:=by
    unfold prefixD
    rw [Finset.sum_range_succ]
    have H:∑ j∈Finset.range k,digit (Function.update a ⟨k,hk⟩ b) j*delta n j*rho j=
      ∑ j∈Finset.range k,digit a j*delta n j*rho j:=by
      apply Finset.sum_congr rfl
      intro j hj
      rw [digit_eq_of_prefix (hpre b) (Finset.mem_range.mp hj)]
    rw [H,show digit (Function.update a ⟨k,hk⟩ b) k=bitValue b by simp [digit,hk,Function.update_self]]
    ring
  unfold detW
  rw [hC true,hC false,hD true,hD false]
  simp [bitValue]
  ring

theorem good_child {n:ℕ} (a:word n) {k:ℕ} (hk:k<n) (A B c d:ℝ)
    (hOrd:¬exception c d (rho k)):
    ∃ b:Bool,(2/5)*delta n k*max (|c| *rho k) |d| ≤ 
      |detW (Function.update a ⟨k,hk⟩ b) (k+1) A B c d|:=by
  by_contra! H
  have hh:=detW_update a hk A B c d
  have HD:|delta n k*(c*rho k-d)| ≤ 
    |detW (Function.update a ⟨k,hk⟩ true) (k+1) A B c d|+
    |detW (Function.update a ⟨k,hk⟩ false) (k+1) A B c d|:=by
    rw [←hh];exact abs_sub _ _
  rw [abs_mul,abs_of_pos (delta_pos _ _)] at HD
  have HO:=mul_le_mul_of_nonneg_left (ordinary_difference (rho_pos k) hOrd).1 (delta_pos n k).le
  have H1:=H true
  have H0:=H false
  have hmax:0 ≤ delta n k*max (|c| *rho k) |d|:=
    mul_nonneg (delta_pos _ _).le ((abs_nonneg _).trans (le_max_right _ _))
  nlinarith

end Example
end
end Directional
