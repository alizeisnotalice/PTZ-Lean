import Directional.ExamplePaths
namespace Directional
open Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000
namespace Example

lemma prefix_residual {n:ℕ} {a s:word n} {k:ℕ} (hk:k ≤ n) (h:PrefixEq a s k):
    z s-prefixC a k-prefixD a k*t s=tail s k (n-k):=by
  have H:=prefix_decompose h
  have ht:tail s 0 n=tail s 0 k+tail s k (n-k):=by
    calc
      _=tail s 0 (k+(n-k)):=by congr 1;omega
      _=_:=tail_split s _ _
  unfold z
  rw [ht]
  linarith

lemma digit_ne_abs_difference {n:ℕ} {s a:word n} {k:ℕ} (hk:k<n)
    (h:s ⟨k,hk⟩≠a ⟨k,hk⟩):|digit s k-digit a k|=1:=by
  unfold digit
  rw [dif_pos hk,dif_pos hk]
  cases hs:s ⟨k,hk⟩ <;> cases ha:a ⟨k,hk⟩ <;> simp_all [bitValue]

lemma digit_abs_difference_le {n:ℕ} (s a:word n) (k:ℕ):|digit s k-digit a k| ≤ 1:=
  abs_le.mpr ⟨by linarith [digit_nonneg s k,digit_le_one a k],
    by linarith [digit_le_one s k,digit_nonneg a k]⟩

def diffTerm {n:ℕ} (a s:word n) (k:ℕ):ℝ:=
  (digit s k-digit a k)*delta n k*(1+rho k*t s)

lemma diffTerm_abs_bound {n:ℕ} (a s:word n) (k:ℕ):|diffTerm a s k| ≤ 2*delta n k:=by
  unfold diffTerm
  have hst:0 ≤ 1+rho k*t s:=add_nonneg zero_le_one (mul_nonneg (rho_pos _).le (t_pos _).le)
  have hst1:1+rho k*t s ≤ 2:=by linarith [mul_le_one₀ (rho_le_one k) (t_pos s).le (t_le_one s)]
  rw [abs_mul,abs_mul,abs_of_pos (delta_pos _ _),abs_of_nonneg hst]
  calc
    _ ≤ 1*delta n k*2:=mul_le_mul (mul_le_mul_of_nonneg_right (digit_abs_difference_le s a k) (delta_pos _ _).le)
      hst1 hst (mul_nonneg zero_le_one (delta_pos _ _).le)
    _=_:=by ring

lemma diff_sum_bound {n:ℕ} (a s:word n) (k m:ℕ):
    |∑ j∈Finset.range m,diffTerm a s (k+j)| ≤ 3*delta n k:=by
  have hsum:(∑ j∈Finset.range m,(q^2)^j) ≤ 3/2:=by
    have hG:(∑ j∈Finset.range m,(q^2)^j)*(1-q^2)=1-(q^2)^m:=geom_sum_mul_neg (q^2) m
    have hp:0 ≤ (q^2)^m:=by positivity
    have H:(∑ j∈Finset.range m,(q^2)^j)*(1-q^2) ≤ 1:=by rw [hG];linarith
    have hq:(1:ℝ)/(1-q^2) ≤ 3/2:=by norm_num [q]
    exact ((le_div_iff₀ (sub_pos.mpr q2_lt_one)).mpr H).trans hq
  calc
    _ ≤ ∑ j∈Finset.range m,|diffTerm a s (k+j)|:=Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j∈Finset.range m, 2*delta n k*(q^2)^j:=Finset.sum_le_sum (fun j _=>
      (diffTerm_abs_bound a s (k+j)).trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (delta_iter_bound n k j) (by norm_num)))
    _=2*delta n k*(∑ j∈Finset.range m,(q^2)^j):=by rw [Finset.mul_sum]
    _ ≤ 2*delta n k*(3/2):=mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num) (delta_pos _ _).le)
    _=_:=by ring

lemma diff_residual_formula {n:ℕ} {a s:word n} {k:ℕ} (hk:k<n) (hp:PrefixEq a s k):
    z s-prefixC a n-prefixD a n*t s=
      diffTerm a s k+∑ j∈Finset.range (n-k-1),diffTerm a s (k+1+j):=by
  have H:prefixC a n+prefixD a n*t s=
      amplitude n*(1+sigma n*t s)+∑ j∈Finset.range n,digit a j*delta n j*(1+rho j*t s):=by
    unfold prefixC prefixD
    rw [add_mul,Finset.sum_mul]
    have H':(∑ j∈Finset.range n,digit a j*delta n j) +
        ∑ j∈Finset.range n,digit a j*delta n j*rho j*t s=
      ∑ j∈Finset.range n,digit a j*delta n j*(1+rho j*t s):=by
      rw [←Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    linarith
  have Hd:tail s 0 n-(∑ j∈Finset.range n,digit a j*delta n j*(1+rho j*t s))=
      ∑ j∈Finset.range n,diffTerm a s j:=by
    unfold tail
    simp only [Nat.zero_add]
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    unfold diffTerm term
    ring
  have Hz:z s-prefixC a n-prefixD a n*t s=∑ j∈Finset.range n,diffTerm a s j:=by unfold z;linarith
  have Hsplit: (∑ j∈Finset.range n,diffTerm a s j)=
      (∑ j∈Finset.range k,diffTerm a s j)+∑ j∈Finset.range (n-k),diffTerm a s (k+j):=by
    have he:k+(n-k)=n:=by omega
    rw [←Finset.sum_range_add,he]
  have Hzero: (∑ j∈Finset.range k,diffTerm a s j)=0:=by
    apply Finset.sum_eq_zero
    intro j hj
    unfold diffTerm
    rw [digit_eq_of_prefix hp (Finset.mem_range.mp hj),sub_self,zero_mul,zero_mul]
  rw [Hz,Hsplit,Hzero,zero_add,show n-k=1+(n-k-1) by omega,Finset.sum_range_add]
  simp [Nat.add_assoc]

/-- First differing digit evaluated at the actual other leaf's t,
with the exact single geometric tail (not a doubled tail estimate). -/
theorem first_difference_scale {n:ℕ} {a s:word n} {k:ℕ} (hk:k<n)
    (hp:PrefixEq a s k) (hne:s ⟨k,hk⟩≠a ⟨k,hk⟩):
    delta n k/2 ≤ |z s-prefixC a n-prefixD a n*t s| ∧
    |z s-prefixC a n-prefixD a n*t s| ≤ 2*delta n k:=by
  rw [diff_residual_formula hk hp]
  let E:=∑ j∈Finset.range (n-k-1),diffTerm a s (k+1+j)
  have hE:|E| ≤ 3*delta n (k+1):=diff_sum_bound a s (k+1) (n-k-1)
  have hE':|E| ≤ 3*(delta n k*q^2):=
    hE.trans (mul_le_mul_of_nonneg_left (delta_succ_le n k) (by norm_num))
  have hmain:|diffTerm a s k|=delta n k*(1+rho k*t s):=by
    unfold diffTerm
    rw [abs_mul,abs_mul,digit_ne_abs_difference hk hne,one_mul,
      abs_of_pos (delta_pos _ _),abs_of_nonneg (add_nonneg zero_le_one (mul_nonneg (rho_pos _).le (t_pos _).le))]
  have hh:rho k*t s ≤ q:=by
    have h1:rho k*t s ≤ rho k*1:=mul_le_mul_of_nonneg_left (t_le_one s) (rho_pos k).le
    simpa using h1.trans (by simpa using rho_le_q k)
  have h0:0 ≤ rho k*t s:=mul_nonneg (rho_pos _).le (t_pos _).le
  have hmain0:delta n k ≤ |diffTerm a s k|:=by rw [hmain];nlinarith [delta_pos n k]
  have hmain1:|diffTerm a s k| ≤ delta n k*(1+q):=by
    rw [hmain];exact mul_le_mul_of_nonneg_left (by linarith) (delta_pos _ _).le
  have H1:=abs_add (diffTerm a s k) E
  have H2:=abs_sub_abs_le_abs_sub (diffTerm a s k) (-E)
  rw [abs_neg,sub_neg_eq_add] at H2
  change delta n k/2 ≤ |diffTerm a s k+E| ∧ |diffTerm a s k+E| ≤ 2*delta n k
  have hconst:3*q^2 ≤ 1/2:=by norm_num [q]
  have hconst2:1+q+3*q^2 ≤ 2:=by norm_num [q]
  have Hp:=mul_le_mul_of_nonneg_left hconst (delta_pos n k).le
  have Hp2:=mul_le_mul_of_nonneg_left hconst2 (delta_pos n k).le
  constructor <;> nlinarith

lemma tail_after_good_bound {n:ℕ} (hn:2 ≤ n) {a s:word n} {k:ℕ} (hk:k<n)
    (hp:PrefixEq a s (k+1)) (A B c d:ℝ) (hcd:c≠0∨d≠0)
    (hGood:(2/5)*delta n k*max (|c| *rho k) |d| ≤ |detW a (k+1) A B c d|):
    detW a (k+1) A B c d≠0 ∧
    |z s-prefixC a (k+1)-prefixD a (k+1)*t s| *max |c| (|d| *t s) ≤ 
      |detW a (k+1) A B c d| *t s/4:=by
  have hM:0 < max (|c| *rho k) |d|:=by
    rcases hcd with hc|hd
    · exact (mul_pos (abs_pos.mpr hc) (rho_pos _)).trans_le (le_max_left _ _)
    · exact (abs_pos.mpr hd).trans_le (le_max_right _ _)
  have hW:0 < |detW a (k+1) A B c d|:=
    (mul_pos (mul_pos (by norm_num) (delta_pos _ _)) hM).trans_le hGood
  refine ⟨abs_pos.mp hW,?_⟩
  rw [prefix_residual (by omega) hp,abs_of_nonneg (tail_nonneg _ _ _)]
  have htail:tail s (k+1) (n-(k+1)) ≤ 3*delta n k*rho k*tau n*q^2:=by
    have H:=tail_bound s (k+1) (n-(k+1))
    rw [delta_succ] at H
    linarith
  have hgate:rho k*tau n*max |c| (|d| *t s) ≤ t s*max (|c| *rho k) |d|:=by
    have hτ:tau n ≤ t s:=tau_le_t hn s
    rw [mul_max_of_nonneg _ _ (mul_nonneg (rho_pos _).le (tau_pos _).le),
      mul_max_of_nonneg _ _ (t_pos s).le]
    apply max_le
    · exact (show rho k*tau n*|c| ≤ t s*(|c| *rho k) by
        have H:=mul_le_mul_of_nonneg_right hτ (mul_nonneg (rho_pos k).le (abs_nonneg c))
        nlinarith).trans (le_max_left _ _)
    · exact (show rho k*tau n*(|d| *t s) ≤ t s*|d| by
        have H:=mul_le_one₀ (rho_le_one k) (tau_pos n).le (tau_le_one n)
        have HH:=mul_le_mul_of_nonneg_right H (mul_nonneg (abs_nonneg d) (t_pos s).le)
        nlinarith).trans (le_max_right _ _)
  have H1:=mul_le_mul_of_nonneg_right htail (le_trans (abs_nonneg c) (le_max_left |c| (|d| * t s)))
  have H2:=mul_le_mul_of_nonneg_left hgate (show 0 ≤ 3*delta n k*q^2 by exact mul_nonneg (mul_nonneg (by norm_num) (delta_pos _ _).le) (sq_nonneg _))
  have H3:=mul_le_mul_of_nonneg_right hGood (t_pos s).le
  have hq:3*q^2 ≤ (2/5)/4:=by norm_num [q]
  have H4:=mul_le_mul_of_nonneg_right hq (mul_nonneg (mul_nonneg (delta_pos n k).le (t_pos s).le) hM.le)
  nlinarith

end Example
end
end Directional
