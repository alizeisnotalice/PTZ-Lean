import R248.ActualShellInput

namespace R248.Actual
open Real Finset Filter
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1300000

def shellCount (d:ℕ):ℕ:=⌊Real.log (d:ℝ)/(16*Real.log 8)⌋₊

theorem shellCount_log_lower {d:ℕ} (hd:2≤d)
    (hlog:32*Real.log 8≤Real.log (d:ℝ)):
    Real.log ((d:ℝ)+2)/(64*Real.log 8)≤(shellCount d:ℝ):=by
  have hdR:(2:ℝ)≤d:=by exact_mod_cast hd
  have h8:0<Real.log 8:=Real.log_pos (by norm_num)
  have H:=Nat.lt_floor_add_one (Real.log (d:ℝ)/(16*Real.log 8))
  have hZ:2≤Real.log (d:ℝ)/(16*Real.log 8):=(le_div_iff₀ (by positivity)).mpr (by linarith)
  have hK:Real.log (d:ℝ)/(32*Real.log 8)≤(shellCount d:ℝ):=by
    unfold shellCount
    have HE:Real.log (d:ℝ)/(32*Real.log 8)=(Real.log (d:ℝ)/(16*Real.log 8))/2:=by ring
    rw [HE]
    linarith
  have hD:(d:ℝ)+2≤(d:ℝ)^2:=by nlinarith
  have hL:=Real.log_le_log (by positivity : 0<(d:ℝ)+2) hD
  rw [Real.log_pow] at hL
  norm_num at hL
  refine le_trans ?_ hK
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hL h8.le]

theorem shellCount_frequency {d:ℕ} (hd:2≤d) (hlog:16*Real.log Real.pi≤Real.log (d:ℝ))
    (b:GeometricBasis) {k:ℕ} (hk:k∈range (shellCount d)):
    shellFrequency b k≤(d:ℝ)^((1:ℝ)/8):=by
  have hdR:1≤(d:ℝ):=by exact_mod_cast Nat.le_trans (by norm_num:1≤2) hd
  have h8:0<Real.log 8:=Real.log_pos (by norm_num)
  have H:=Nat.floor_le (show 0≤Real.log (d:ℝ)/(16*Real.log 8) by exact div_nonneg (Real.log_nonneg hdR) (by positivity))
  change (shellCount d:ℝ)≤_ at H
  have hK:k+1≤shellCount d:=by exact Nat.succ_le_iff.mpr (Finset.mem_range.mp hk)
  have hK':(k:ℝ)+1≤(shellCount d:ℝ):=by exact_mod_cast hK
  have hKR:(k:ℝ)+1≤Real.log (d:ℝ)/(16*Real.log 8):=hK'.trans H
  have hpow:(8:ℝ)^(k+1)≤(d:ℝ)^((1:ℝ)/16):=by
    apply (Real.log_le_log_iff (by positivity : (0:ℝ)<(8:ℝ)^(k+1)) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hdR) _)).mp
    rw [Real.log_pow,Real.log_rpow (by positivity : 0<(d:ℝ))]
    push_cast
    have HH:((k:ℝ)+1)*(16*Real.log 8)≤Real.log (d:ℝ):=(le_div_iff₀ (by positivity)).mp hKR
    nlinarith
  have hPi:Real.pi≤(d:ℝ)^((1:ℝ)/16):=by
    apply (Real.log_le_log_iff Real.pi_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hdR) _)).mp
    rw [Real.log_rpow (by positivity : 0<(d:ℝ))]
    linarith
  have hc:(match b with | .ball=>1 | .cube=>Real.pi)≤Real.pi:=by
    cases b
    · change 1≤Real.pi;linarith [Real.pi_gt_three]
    · exact le_rfl
  have hc0:0≤(match b with | .ball=>1 | .cube=>Real.pi):=by cases b <;> positivity
  unfold shellFrequency
  calc
    _≤(d:ℝ)^((1:ℝ)/16)*(d:ℝ)^((1:ℝ)/16):=
      mul_le_mul (hc.trans hPi) hpow (by positivity) (by positivity)
    _=_:=by rw [←Real.rpow_add (by positivity : 0<(d:ℝ))];norm_num

theorem shellFrequency_sum_bound (b:GeometricBasis) (K:ℕ) {L:ℝ} (hL:0≤L)
    (hf:∀ k∈range K,shellFrequency b k≤L):
    (∑ k∈range K,shellFrequency b k)≤(8/7:ℝ)*L:=by
  cases K with
  | zero=>simp;positivity
  | succ k=>
    let c:ℝ:=match b with | .ball=>1 | .cube=>Real.pi
    have hc:0≤c:=by cases b <;> positivity
    have hE:∀ j:ℕ,shellFrequency b j=8*c*8^j:=by
      intro j
      unfold shellFrequency c
      cases b <;> simp only [pow_succ] <;> ring
    simp_rw [hE,←Finset.mul_sum,geom_sum_eq (by norm_num:(8:ℝ)≠1)]
    have hTop:shellFrequency b k≤L:=hf k (Finset.mem_range.mpr (by omega))
    rw [hE] at hTop
    have H:8*c*((8:ℝ)^(k+1)-1)/(8-1)≤(8/7:ℝ)*L:=by
      rw [pow_succ]
      nlinarith
    calc
      _=8*c*((8:ℝ)^(k+1)-1)/(8-1):=by ring
      _≤_:=H


theorem shellFrequency_recip_sum_bound (b:GeometricBasis) (K:ℕ):
    ∑ k∈range K,(shellFrequency b k)⁻¹≤1:=by
  have H:∀ j:ℕ,(2:ℝ)^(j+1)≤shellFrequency b j:=by
    intro j
    unfold shellFrequency
    have hC:1≤(match b with | .ball=>1 | .cube=>Real.pi):=by
      cases b
      · exact le_rfl
      · change 1≤Real.pi;linarith [Real.pi_gt_three]
    exact (pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ)≤8) (j+1)).trans (le_mul_of_one_le_left (by positivity) hC)
  calc
    _≤∑ k∈range K,((2:ℝ)^(k+1))⁻¹:=Finset.sum_le_sum fun j _=>(inv_le_inv₀ (shellFrequency_pos b j) (by positivity)).mpr (H j)
    _=∑ k∈range K,((1/2:ℝ)^(k+1)):=by simp only [one_div,inv_pow]
    _≤_:=by
      have HH:∀ k:ℕ,(∑ j∈range k,((1/2:ℝ)^(j+1)))=1-(1/2:ℝ)^k:=by
        intro k
        induction k with
        | zero=>simp
        | succ k ih=>rw [Finset.sum_range_succ,ih,pow_succ];ring
      rw [HH]
      exact sub_le_self _ (by positivity)

end
end R248.Actual
