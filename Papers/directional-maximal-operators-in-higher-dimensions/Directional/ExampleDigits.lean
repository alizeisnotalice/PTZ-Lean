import Directional.ExampleScales
namespace Directional
open Set Filter MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1700000
namespace Example

def prefixC {n:ℕ} (a:word n) (k:ℕ):ℝ:=
  amplitude n+∑ j∈Finset.range k,digit a j*delta n j
def prefixD {n:ℕ} (a:word n) (k:ℕ):ℝ:=
  amplitude n*sigma n+∑ j∈Finset.range k,digit a j*delta n j*rho j

def PrefixEq {n:ℕ} (a s:word n) (k:ℕ):Prop:=
  ∀ j:Fin n,j.val<k→a j=s j
lemma digit_eq_of_prefix {n:ℕ} {a s:word n} {k j:ℕ} (h:PrefixEq a s k) (hj:j<k):
    digit a j=digit s j:=by
  unfold digit
  split_ifs with hi
  · rw [h ⟨j,hi⟩ hj]
  · rfl

lemma tail_split {n:ℕ} (s:word n) (k m:ℕ):
    tail s 0 (k+m)=tail s 0 k+tail s k m:=by
  unfold tail
  rw [Finset.sum_range_add]
  simp [Nat.zero_add]
lemma tail_head {n:ℕ} (s:word n) (k m:ℕ):
    tail s k (m+1)=term s k+tail s (k+1) m:=by
  unfold tail
  rw [show m+1=1+m by omega,Finset.sum_range_add]
  simp [Nat.add_assoc]
lemma prefix_decompose {n:ℕ} {a s:word n} {k:ℕ} (hp:PrefixEq a s k):
    prefixC a k+prefixD a k*t s=
      amplitude n*(1+sigma n*t s)+tail s 0 k:=by
  unfold prefixC prefixD tail
  rw [add_mul,Finset.sum_mul]
  simp only [Nat.zero_add]
  have H: (∑ j∈Finset.range k,digit a j*delta n j) +
        ∑ j∈Finset.range k,digit a j*delta n j*rho j*t s=
      ∑ j∈Finset.range k,term s j:=by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [digit_eq_of_prefix hp (Finset.mem_range.mp hj)]
    unfold term
    ring
  linarith [H]
lemma z_digit_identity {n:ℕ} {a s:word n} {k:ℕ} (hk:k<n) (h:PrefixEq a s k):
    (z s-prefixC a k-prefixD a k*t s)/delta n k=
      digit s k*(1+rho k*t s)+tail s (k+1) (n-k-1)/delta n k:=by
  have H:=prefix_decompose h
  have ht:tail s 0 n=tail s 0 k+term s k+tail s (k+1) (n-k-1):=by
    calc
      _=tail s 0 (k+((n-k-1)+1)):=by congr 1;omega
      _=tail s 0 k+tail s k ((n-k-1)+1):=tail_split s _ _
      _=_:=by rw [tail_head];ring
  unfold z
  rw [ht]
  have hz:amplitude n*(1+sigma n*t s)+(tail s 0 k+term s k+tail s (k+1) (n-k-1))-
      prefixC a k-prefixD a k*t s=term s k+tail s (k+1) (n-k-1):=by linarith
  rw [hz,add_div,term]
  field_simp [(delta_pos n k).ne'] <;> ring

lemma n_q_decay (n:ℕ) (hn:2≤n):(n:ℝ)*q^n≤2*q^2:=by
  induction n with
  |zero=>omega
  |succ n ih=>
    by_cases h:2≤n
    · have H:=ih h
      have hnr:1≤(n:ℝ):=by exact_mod_cast (show 1≤n by omega)
      have Hq:((n:ℝ)+1)*q≤n:=by
        have hh:((n:ℝ)+1)*q≤((n:ℝ)+1)*(1/2):=
          mul_le_mul_of_nonneg_left (by norm_num [q]) (by linarith)
        linarith
      rw [Nat.cast_succ,pow_succ,show ((n:ℝ)+1)*(q^n*q)=(((n:ℝ)+1)*q)*q^n by ring]
      exact (mul_le_mul_of_nonneg_right Hq (pow_nonneg q_pos.le _)).trans H
    · have he:n=1:=by omega
      subst n
      norm_num
lemma precise_error {n:ℕ} (hn:2≤n):
    (1+3*q^2)*q^n≤1/(400*(n:ℝ)):=by
  have hnR:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  apply (le_div_iff₀ (by positivity:0<400*(n:ℝ))).mpr
  calc
    _=400*(1+3*q^2)*((n:ℝ)*q^n):=by ring
    _≤400*(1+3*q^2)*(2*q^2):=
      mul_le_mul_of_nonneg_left (n_q_decay n hn) (by nlinarith [sq_nonneg q])
    _≤1:=by norm_num [q]

lemma actual_digit_error {n:ℕ} (hn:2≤n) {a s:word n} {k:ℕ} (hk:k<n)
    (h:PrefixEq a s k):
    |(z s-prefixC a k-prefixD a k*t s)/delta n k-digit s k|≤1/(400*(n:ℝ)):=by
  rw [z_digit_identity hk h]
  have hrw:digit s k*(1+rho k*t s)+tail s (k+1) (n-k-1)/delta n k-digit s k=
    digit s k*rho k*t s+tail s (k+1) (n-k-1)/delta n k:=by ring
  rw [hrw,abs_of_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg (digit_nonneg _ _) (rho_pos _).le) (t_pos _).le)
    (div_nonneg (tail_nonneg _ _ _) (delta_pos _ _).le))]
  have hfirst:digit s k*rho k*t s≤q^n:=by
    calc
      _≤1*q*(q^(n-1)):=mul_le_mul (mul_le_mul (digit_le_one _ _) (rho_le_q _) (rho_pos _).le zero_le_one)
        (t_bound hn s) (t_pos s).le (mul_nonneg zero_le_one q_pos.le)
      _=q^n:=by rw [one_mul,mul_comm,←pow_succ];congr 1;omega
  have hsecond:tail s (k+1) (n-k-1)/delta n k≤3*q^2*q^n:=by
    have hratio:delta n (k+1)/delta n k≤rho k*tau n*q^2:=by
      rw [delta_succ];apply (div_le_iff₀ (delta_pos n k)).mpr;ring_nf;exact le_rfl
    calc
      _≤(3*delta n (k+1))/delta n k:=div_le_div_of_nonneg_right (tail_bound _ _ _) (delta_pos _ _).le
      _=3*(delta n (k+1)/delta n k):=by ring
      _≤3*(rho k*tau n*q^2):=mul_le_mul_of_nonneg_left hratio (by norm_num)
      _≤3*(q*q^(n-1)*q^2):=by
        gcongr <;> first | exact rho_le_q _ | exact tau_bound hn | exact (rho_pos _).le | exact (tau_pos _).le | exact q_pos.le
      _=3*q^2*q^n:=by rw [show q*q^(n-1)=q^n by rw [mul_comm,←pow_succ];congr 1;omega];ring
  exact (add_le_add hfirst hsecond).trans (by rw [show q^n+3*q^2*q^n=(1+3*q^2)*q^n by ring];exact precise_error hn)

end Example
end
end Directional
