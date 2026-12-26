import Directional.ActualAllDimObstruction
namespace Directional
open Set Filter MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 1800000
namespace Example

def q:ℝ:=1/1000000
lemma q_pos:0<q:=by norm_num [q]
lemma q_lt_one:q<1:=by norm_num [q]
lemma q_le_one:q ≤ 1:=q_lt_one.le
lemma q2_lt_one:q^2<1:=by norm_num [q]

def word (n:ℕ):Type:=Fin n→Bool
instance wordFintype (n:ℕ):Fintype (word n):=inferInstanceAs (Fintype (Fin n→Bool))
def wordCode (n:ℕ):word n≃Fin (2^n):=
  (Fintype.equivFin (word n)).trans (finCongr (by simp [word,Fintype.card_fun]))
def leafNumber {n:ℕ} (s:word n):ℕ := 2^n-3+(wordCode n s).val
def t {n:ℕ} (s:word n):ℝ:=q^(leafNumber s)
def tau (n:ℕ):ℝ:=q^(2^(n+1)-4)
def sigma (n:ℕ):ℝ:=q^n
def rho (k:ℕ):ℝ:=q^(k+1)

lemma pow2_ge_add_two (n:ℕ) (hn:2 ≤ n):2^n≥n+2:=by
  induction n with
  | zero=>omega
  | succ n ih=>
    rw [pow_succ]
    by_cases h:2 ≤ n
    · have H:=ih h
      omega
    · have h1:n=1:=by omega
      subst n
      norm_num
lemma leafNumber_bounds {n:ℕ} (hn:2 ≤ n) (s:word n):
    n-1 ≤ leafNumber s ∧ leafNumber s ≤ 2^(n+1)-4:=by
  have hp:=pow2_ge_add_two n hn
  have hs: (wordCode n s).val<2^n:=(wordCode n s).isLt
  unfold leafNumber
  rw [pow_succ]
  omega

lemma leafNumber_same_block {n m:ℕ} (hn:2 ≤ n) (hm:2 ≤ m)
    (s:word n) (w:word m) (he : leafNumber s = leafNumber w) : n=m := by
  by_contra! h
  rcases lt_or_gt_of_ne h with hlt|hgt
  · have hp:2^(n+1) ≤ 2^m:=Nat.pow_le_pow_right (by omega) (by omega)
    have hs:leafNumber s ≤ 2^(n+1)-4:=(leafNumber_bounds hn s).2
    have hw:2^m-3 ≤ leafNumber w:=by unfold leafNumber;omega
    have hbase:4 ≤ 2^(n+1):=Nat.pow_le_pow_right (n:=2) (i:=2) (j:=n+1) (by omega) (by omega)
    omega
  · have hp:2^(m+1) ≤ 2^n:=Nat.pow_le_pow_right (by omega) (by omega)
    have hw:leafNumber w ≤ 2^(m+1)-4:=(leafNumber_bounds hm w).2
    have hs:2^n-3 ≤ leafNumber s:=by unfold leafNumber;omega
    have hbase:4 ≤ 2^(m+1):=Nat.pow_le_pow_right (n:=2) (i:=2) (j:=m+1) (by omega) (by omega)
    omega

lemma t_pos {n:ℕ} (s:word n):0<t s:=pow_pos q_pos _
lemma t_le_one {n:ℕ} (s:word n):t s ≤ 1:=pow_le_one₀ q_pos.le q_le_one
lemma tau_pos (n:ℕ):0<tau n:=pow_pos q_pos _
lemma tau_le_one (n:ℕ):tau n ≤ 1:=pow_le_one₀ q_pos.le q_le_one
lemma tau_le_t {n:ℕ} (hn:2 ≤ n) (s:word n):tau n ≤ t s:=
  pow_le_pow_of_le_one q_pos.le q_le_one (leafNumber_bounds hn s).2
lemma t_bound {n:ℕ} (hn:2 ≤ n) (s:word n):t s ≤ q^(n-1):=
  pow_le_pow_of_le_one q_pos.le q_le_one (leafNumber_bounds hn s).1
lemma tau_bound {n:ℕ} (hn:2 ≤ n):tau n ≤ q^(n-1):=(tau_le_t hn (fun _=>false)).trans (t_bound hn _)
lemma rho_pos (k:ℕ):0<rho k:=pow_pos q_pos _
lemma rho_le_q (k:ℕ):rho k ≤ q:=by unfold rho;exact (pow_le_pow_of_le_one q_pos.le q_le_one (show 1 ≤ k+1 by omega)).trans_eq (pow_one _)
lemma rho_le_one (k:ℕ):rho k ≤ 1:=(rho_le_q k).trans q_le_one
lemma sigma_pos (n:ℕ):0<sigma n:=pow_pos q_pos _
lemma sigma_le_one (n:ℕ):sigma n ≤ 1:=pow_le_one₀ q_pos.le q_le_one

/-- Amplitudes exactly as the manuscript for n≥2. Initial dummy indices
0 and 1 are not used as leaves. -/
def amplitude :ℕ→ℝ
  | 0 =>q
  | n+1 =>if n+1 ≤ 2 then q else amplitude n*tau (n+1)*q^2

lemma amplitude_two:amplitude 2=q:=by norm_num [amplitude]
lemma amplitude_step {n:ℕ} (hn:2 ≤ n):
    amplitude (n+1)=amplitude n*tau (n+1)*q^2:=by
  rw [amplitude,if_neg (by omega)]
lemma amplitude_pos (n:ℕ):0<amplitude n:=by
  induction n with
  |zero=>exact q_pos
  |succ n ih=>
    rw [amplitude];split_ifs
    · exact q_pos
    · exact mul_pos (mul_pos ih (tau_pos _)) (pow_pos q_pos _)
lemma amplitude_step_le {n:ℕ} (hn:2 ≤ n):
    amplitude (n+1) ≤ amplitude n*q^2:=by
  rw [amplitude_step hn]
  exact mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left (tau_le_one (n+1)) (amplitude_pos n).le) (sq_nonneg _)
lemma amplitude_bound (n:ℕ):amplitude (n+2) ≤ q*(q^2)^n:=by
  induction n with
  |zero=>simp [amplitude_two]
  |succ n ih=>
    rw [show n+1+2=n+2+1 by omega,pow_succ,←mul_assoc]
    exact (amplitude_step_le (by omega)).trans (mul_le_mul_of_nonneg_right ih (sq_nonneg _))

/-- Zero-based digit, so delta n 0 is manuscript delta_1. -/
def delta (n:ℕ):ℕ→ℝ
  | 0 =>amplitude n*sigma n*tau n*q^2
  | k+1 =>delta n k*rho k*tau n*q^2

lemma delta_zero (n:ℕ):delta n 0=amplitude n*sigma n*tau n*q^2:=rfl
lemma delta_succ (n k:ℕ):delta n (k+1)=delta n k*rho k*tau n*q^2:=rfl
lemma delta_pos (n k:ℕ):0<delta n k:=by
  induction k with
  |zero=>unfold delta;exact mul_pos (mul_pos (mul_pos (amplitude_pos n) (sigma_pos n)) (tau_pos n)) (sq_pos_of_pos q_pos)
  |succ k ih=>rw [delta_succ];exact mul_pos (mul_pos (mul_pos ih (rho_pos k)) (tau_pos n)) (sq_pos_of_pos q_pos)
lemma delta_succ_le (n k:ℕ):delta n (k+1) ≤ delta n k*q^2:=by
  rw [delta_succ]
  have H:delta n k*rho k*tau n ≤ delta n k:=by
    calc
      _ ≤ delta n k*1*1:=mul_le_mul (mul_le_mul_of_nonneg_left (rho_le_one k) (delta_pos n k).le) (tau_le_one n) (tau_pos n).le (mul_nonneg (delta_pos n k).le zero_le_one)
      _=_:=by ring
  exact mul_le_mul_of_nonneg_right H (sq_nonneg _)
lemma delta_sep (n k:ℕ):delta n (k+1)/tau n ≤ q^2*delta n k:=by
  rw [delta_succ]
  have H:delta n k*rho k*tau n*q^2/tau n=delta n k*rho k*q^2:=by
    field_simp [(tau_pos n).ne'];ring
  rw [H,mul_comm (q^2) (delta n k)]
  exact mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left (rho_le_one k) (delta_pos n k).le) (sq_nonneg _)
lemma amplitude_sep {n:ℕ} (hn:2 ≤ n):amplitude (n+1)/tau (n+1)=q^2*amplitude n:=by
  rw [amplitude_step hn]
  field_simp [(tau_pos _).ne'] <;> ring
lemma delta_ratio_bound {n k:ℕ}:
    delta n (k+1)/delta n k ≤ q^2*tau n:=by
  rw [delta_succ]
  have e:delta n k*rho k*tau n*q^2/delta n k=rho k*tau n*q^2:=by field_simp [(delta_pos _ _).ne'];ring
  rw [e,show q^2*tau n=1*tau n*q^2 by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (rho_le_one k) (tau_pos n).le) (sq_nonneg _)
lemma delta_iter_bound (n k j:ℕ):delta n (k+j) ≤ delta n k*(q^2)^j:=by
  induction j with
  |zero=>simp
  |succ j ih=>
    rw [show k+(j+1)=k+j+1 by omega,pow_succ,←mul_assoc]
    exact (delta_succ_le n (k+j)).trans (mul_le_mul_of_nonneg_right ih (sq_nonneg _))

def digit {n:ℕ} (s:word n) (k:ℕ):ℝ := if h:k<n then bitValue (s ⟨k,h⟩) else 0
lemma digit_nonneg {n:ℕ} (s:word n) (k:ℕ):0 ≤ digit s k:=by
  unfold digit;split_ifs with h
  · unfold bitValue;split_ifs <;> norm_num
  · norm_num
lemma digit_le_one {n:ℕ} (s:word n) (k:ℕ):digit s k ≤ 1:=by
  unfold digit;split_ifs with h
  · unfold bitValue;split_ifs <;> norm_num
  · norm_num

def term {n:ℕ} (s:word n) (k:ℕ):ℝ:=digit s k*delta n k*(1+rho k*t s)
lemma term_nonneg {n:ℕ} (s:word n) (k:ℕ):0 ≤ term s k:=by
  unfold term; exact mul_nonneg (mul_nonneg (digit_nonneg _ _) (delta_pos _ _).le) (add_nonneg zero_le_one (mul_nonneg (rho_pos _).le (t_pos _).le))
lemma term_le {n:ℕ} (s:word n) (k:ℕ):term s k ≤ 2*delta n k:=by
  unfold term
  have ht:rho k*t s ≤ 1:=mul_le_one₀ (rho_le_one _) (t_pos s).le (t_le_one s)
  calc
    _ ≤ 1*delta n k*2:=mul_le_mul (mul_le_mul_of_nonneg_right (digit_le_one s k) (delta_pos n k).le) (by linarith) (add_nonneg zero_le_one (mul_nonneg (rho_pos k).le (t_pos s).le)) (mul_nonneg zero_le_one (delta_pos n k).le)
    _=_:=by ring

def tail {n:ℕ} (s:word n) (k m:ℕ):ℝ:=∑ j∈Finset.range m,term s (k+j)
lemma tail_nonneg {n:ℕ} (s:word n) (k m:ℕ):0 ≤ tail s k m:=
  Finset.sum_nonneg (fun _ _=>term_nonneg _ _)
lemma tail_bound {n:ℕ} (s:word n) (k m:ℕ):tail s k m ≤ 3*delta n k:=by
  have hsum:(∑ j∈Finset.range m,(q^2)^j) ≤ 3/2:=by
    have hG:(∑ j∈Finset.range m,(q^2)^j)*(1-q^2)=1-(q^2)^m:=geom_sum_mul_neg (q^2) m
    have hp:0 ≤ (q^2)^m:=by positivity
    have H:(∑ j∈Finset.range m,(q^2)^j)*(1-q^2) ≤ 1:=by rw [hG];linarith
    have hq:(1:ℝ)/(1-q^2) ≤ 3/2:=by norm_num [q]
    exact ((le_div_iff₀ (sub_pos.mpr q2_lt_one)).mpr H).trans hq
  unfold tail
  calc
    _ ≤ ∑ j∈Finset.range m, 2*delta n k*(q^2)^j:=
      Finset.sum_le_sum (fun j _=>(term_le s (k+j)).trans (by
        rw [mul_assoc];exact mul_le_mul_of_nonneg_left (delta_iter_bound n k j) (by norm_num)))
    _=2*delta n k*(∑ j∈Finset.range m,(q^2)^j):=by rw [Finset.mul_sum]
    _ ≤ 2*delta n k*(3/2):=mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num) (delta_pos _ _).le)
    _=_:=by ring

def z {n:ℕ} (s:word n):ℝ:=amplitude n*(1+sigma n*t s)+tail s 0 n
lemma z_lower {n:ℕ} (s:word n):amplitude n ≤ z s:=by
  unfold z
  have ht:0 ≤ sigma n*t s:=mul_nonneg (sigma_pos _).le (t_pos _).le
  have hx:=mul_le_mul_of_nonneg_left (show 1 ≤ 1+sigma n*t s by linarith) (amplitude_pos n).le
  linarith [tail_nonneg s 0 n]
lemma z_upper {n:ℕ} (hn:2 ≤ n) (s:word n):z s ≤ 2*amplitude n:=by
  unfold z
  have hs: sigma n ≤ q^2:=pow_le_pow_of_le_one q_pos.le q_le_one hn
  have hst:sigma n*t s ≤ q^2:=(mul_le_mul_of_nonneg_left (t_le_one s) (sigma_pos n).le).trans_eq (mul_one _) |>.trans hs
  have hd:delta n 0 ≤ amplitude n*q^2:=by
    rw [delta_zero]
    have H:amplitude n*sigma n*tau n ≤ amplitude n*1*1:=by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (sigma_le_one n) (amplitude_pos n).le) (tau_le_one n) (tau_pos n).le (mul_nonneg (amplitude_pos n).le zero_le_one)
    simp only [mul_one] at H
    exact mul_le_mul_of_nonneg_right H (sq_nonneg _)
  have hh:=mul_le_mul_of_nonneg_left (add_le_add_left hst 1) (amplitude_pos n).le
  have ht:tail s 0 n ≤ 3*(amplitude n*q^2):=(tail_bound s 0 n).trans (mul_le_mul_of_nonneg_left hd (by norm_num))
  have ha:amplitude n*(1+q^2)+3*(amplitude n*q^2) ≤ 2*amplitude n:=by
    calc
      _=amplitude n*(1+4*q^2):=by ring
      _ ≤ amplitude n*2:=mul_le_mul_of_nonneg_left (by norm_num [q]) (amplitude_pos n).le
      _=_:=by ring
  exact (add_le_add hh ht).trans ha
end Example
end
end Directional
