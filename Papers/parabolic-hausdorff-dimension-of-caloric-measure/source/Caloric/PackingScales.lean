import Caloric.ActualParabolic

/-! The exact scales in Theorem 3. Zero-based k denotes the
step j=k+1; generation k has size R k. No rounding or model. -/
noncomputable section
open scoped BigOperators ENNReal NNReal Topology
namespace Caloric.Actual
open Filter Real Finset

def packAstep (k : ℕ) : ℕ := 2^((k+1)^2)
def packA (k : ℕ) : ℕ := ∑ i∈range k,packAstep i
def packM (n k : ℕ) : ℕ := 2^(n*packAstep k)
def packCount (n k : ℕ) : ℕ := packM n k^(n+2)
def packP (n k : ℕ) : ℕ := 2^(n*(n+2)*packA k)
def packEll (n k : ℕ) : ℝ := (2:ℝ)^(1-((n+2)*packAstep k:ℕ):ℤ)
def packR (n k : ℕ) : ℝ := (2:ℝ)^((k:ℤ)-((n+2)*packA k:ℕ))
def packV (n k : ℕ) : ℝ := packR n k / (packM n k:ℝ)

theorem packAstep_pos (k:ℕ) : 0<packAstep k := by unfold packAstep;positivity
theorem packAstep_two (k:ℕ) : 2≤packAstep k := by
  unfold packAstep
  have h : 1≤(k+1)^2 := Nat.succ_le_of_lt (pow_pos (Nat.succ_pos k) _)
  simpa using Nat.pow_le_pow_right (by decide:0<(2:ℕ)) h

@[simp] theorem packA_zero : packA 0=0 := by simp [packA]
theorem packA_succ (k : ℕ) : packA (k+1)=packA k+packAstep k := by
  simp [packA,Finset.sum_range_succ]
theorem packA_ge (k:ℕ) : 2*k≤packA k := by
  induction k with
  | zero => simp
  | succ k hk => rw [packA_succ]; have := packAstep_two k;omega

theorem packM_pos (n k:ℕ) : 0<packM n k := by unfold packM;positivity
theorem packCount_pos (n k:ℕ) : 0<packCount n k := by unfold packCount; exact pow_pos (packM_pos n k) _
theorem packP_pos (n k:ℕ) : 0<packP n k := by unfold packP;positivity
theorem packEll_pos (n k:ℕ) : 0<packEll n k := by unfold packEll;positivity
theorem packR_pos (n k:ℕ) : 0<packR n k := by unfold packR;positivity
theorem packV_pos (n k:ℕ) : 0<packV n k := div_pos (packR_pos n k) (by exact_mod_cast packM_pos n k)
@[simp] theorem packR_zero (n:ℕ) : packR n 0=1 := by simp [packR]
@[simp] theorem packP_zero (n:ℕ) : packP n 0=1 := by simp [packP]
theorem packR_succ (n k:ℕ) : packR n (k+1)=packR n k*packEll n k := by
  unfold packR packEll
  rw [←zpow_add₀ (by norm_num : (2:ℝ)≠0),packA_succ]
  push_cast
  congr 1
  ring
theorem packP_succ (n k:ℕ) : packP n (k+1)=packP n k*packCount n k := by
  unfold packP packCount packM
  rw [packA_succ,←pow_mul,←pow_add]
  congr 1
  ring

/-- The literal child occupancy is at most 1/8. In fact the
first step already gives m*ell=1/8. -/
theorem packM_mul_ell (n k:ℕ) : (packM n k:ℝ)*packEll n k≤1/8 := by
  unfold packM packEll
  push_cast
  rw [←zpow_natCast,←zpow_add₀ (by norm_num:(2:ℝ)≠0)]
  have he : ((n*packAstep k:ℕ):ℤ)+(1-((n+2)*packAstep k:ℕ):ℤ)≤-3 := by
    have h : (2:ℤ)≤(packAstep k:ℤ) := by exact_mod_cast packAstep_two k
    push_cast
    nlinarith
  calc
    _≤(2:ℝ)^(-3:ℤ) := zpow_le_zpow_right₀ (by norm_num) he
    _=1/8 := by norm_num
theorem packEll_le (n k:ℕ) : packEll n k≤1/8 := by
  have h : (1:ℝ)≤(packM n k:ℝ) := by exact_mod_cast packM_pos n k
  have h' := mul_le_mul_of_nonneg_right h (packEll_pos n k).le
  simpa using h'.trans (packM_mul_ell n k)
theorem packR_succ_le_spacing (n k:ℕ) : packR n (k+1)≤packV n k/8 := by
  rw [packR_succ,packV]
  have hm : (0:ℝ)<packM n k := by exact_mod_cast packM_pos n k
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<8)).2
  apply (le_div_iff₀ hm).2
  nlinarith [mul_le_mul_of_nonneg_left (packM_mul_ell n k) (packR_pos n k).le]
theorem packR_decreasing (n:ℕ) : Antitone (packR n) := by
  apply antitone_nat_of_succ_le
  intro k
  rw [packR_succ]
  exact mul_le_of_le_one_right (packR_pos n k).le ((packEll_le n k).trans (by norm_num))
theorem packR_le_geometric (n k:ℕ) : packR n k≤(1/8:ℝ)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [packR_succ,pow_succ]
    exact mul_le_mul ih (packEll_le n k) (packEll_pos n k).le (by positivity)
theorem packR_tendsto_zero (n:ℕ) : Tendsto (packR n) atTop (𝓝 0) :=
  squeeze_zero (fun k=>(packR_pos n k).le) (packR_le_geometric n)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
theorem packV_le_R (n k:ℕ) : packV n k≤packR n k := by
  unfold packV
  exact div_le_self (packR_pos n k).le (by exact_mod_cast packM_pos n k)
theorem packV_tendsto_zero (n:ℕ) : Tendsto (packV n) atTop (𝓝 0) :=
  squeeze_zero (fun k=>(packV_pos n k).le) (packV_le_R n) (packR_tendsto_zero n)

/-- Exact telescoping cancellation responsible for the summable
critical potential tail. -/
theorem packP_mul_R_pow (n k : ℕ) : (packP n k:ℝ)*(packR n k)^n=(2:ℝ)^(n*k) := by
  unfold packP packR
  push_cast
  rw [←zpow_natCast (2:ℝ) (n*(n+2)*packA k),←zpow_natCast (2^((k:ℤ)-((n:ℤ)+2)*(packA k:ℤ))) n,
    ←zpow_mul,←zpow_add₀ (by norm_num:(2:ℝ)≠0),←zpow_natCast (2:ℝ) (n*k)]
  congr 1
  push_cast
  ring

theorem packA_le (k:ℕ) : packA k≤k*2^(k^2) := by
  unfold packA
  calc
    _≤∑ i∈range k,2^(k^2) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      unfold packAstep
      exact Nat.pow_le_pow_right (by decide:0<(2:ℕ))
        (Nat.pow_le_pow_left (by omega : i+1≤k) 2)
    _=_ := by simp [nsmul_eq_mul]

/- The ratio A_k/a_{k+1} ≤ k 2^{-2k-1}, and k≤2^k.
This yields a geometric upper bound, avoiding an asymptotic
approximation to the enormous integers. -/
theorem packA_over_step_le (k:ℕ) : (packA k:ℝ)/(packAstep k:ℝ)≤(1/2:ℝ)^k := by
  have hA : (packA k:ℝ)≤(k:ℝ)*(2:ℝ)^(k^2) := by exact_mod_cast packA_le k
  have hk : (k:ℝ)≤(2:ℝ)^k := by
    clear hA
    induction k with
    | zero => norm_num
    | succ k hk =>
      push_cast
      rw [pow_succ]
      have h : (1:ℝ)≤2^k := one_le_pow₀ (by norm_num)
      linarith
  have hp := mul_le_mul_of_nonneg_right hk (pow_nonneg (by norm_num:(0:ℝ)≤2) (k^2))
  unfold packAstep
  push_cast
  apply (div_le_iff₀ (by positivity : 0<(2:ℝ)^((k+1)^2))).2
  refine (hA.trans hp).trans ?_
  have hpow : (k+1)^2=k+(k+k^2+1) := by ring
  rw [hpow,pow_add (2:ℝ) k (k+k^2+1),show (1/2:ℝ)=2⁻¹ by norm_num,inv_pow]
  rw [←mul_assoc,inv_mul_cancel₀ (by positivity : (2:ℝ)^k≠0),one_mul,←pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem packA_ratio_zero : Tendsto (fun k=>(packA k:ℝ)/(packAstep k:ℝ)) atTop (𝓝 0) :=
  squeeze_zero (fun _=>by positivity) packA_over_step_le
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
theorem pack_index_ratio_zero : Tendsto (fun k:ℕ=>(k:ℝ)/(packAstep k:ℝ)) atTop (𝓝 0) :=
  squeeze_zero (fun k=>div_nonneg (by positivity) (by positivity)) (fun k=>(div_le_div_of_nonneg_right
    (by exact_mod_cast (show k≤packA k from by have := packA_ge k;omega))
    (by exact_mod_cast (packAstep_pos k).le)).trans (packA_over_step_le k))
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

end Caloric.Actual
