import R17.MarkovRows

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1200000

/-- Causal geometric decay convolution, excluding the current slot
in its argument. Actual finite dyadic history weights are recovered
by evaluating at k+1. -/
def pastDecay (c:ℕ→ℝ):ℕ→ℝ
  | 0=>0
  | k+1=>c k+pastDecay c k/2

lemma pastDecay_nonneg (c:ℕ→ℝ) (hc:∀k,0≤c k):
    ∀k,0≤pastDecay c k:=by
  intro k
  induction k with
  | zero=>norm_num [pastDecay]
  | succ k ih=>exact add_nonneg (hc k) (div_nonneg ih (by norm_num))

lemma pastDecay_le (c:ℕ→ℝ) {B:ℝ} (hB:0≤B) (hc:∀k,c k≤B):
    ∀k,pastDecay c k≤2*B:=by
  intro k
  induction k with
  | zero=>simp [pastDecay];linarith
  | succ k ih=>rw [pastDecay];linarith [hc k]

lemma pastDecay_sum_formula (c:ℕ→ℝ) (k:ℕ):
    pastDecay c (k+1)=∑l∈range (k+1),(1/2:ℝ)^(k-l)*c l:=by
  induction k with
  | zero=>simp [pastDecay]
  | succ k ih=>
    rw [pastDecay,ih,sum_range_succ (fun l=>(1/2:ℝ)^(k+1-l)*c l) (k+1),Nat.sub_self,pow_zero,one_mul,add_comm]
    congr 1
    rw [sum_div]
    apply sum_congr rfl
    intro l hl
    have h:l≤k:=by have H:=mem_range.mp hl;omega
    rw [show k+1-l=k-l+1 by omega,pow_succ]
    ring

/-- The geometric antecedent budget on an arbitrary suffix. The
whole pre-birth history is charged only once, via the initial state. -/
theorem pastDecay_suffix (c:ℕ→ℝ) (hc:∀k,0≤c k) (m n:ℕ):
    (∑k∈range n,pastDecay c (m+k+1))+pastDecay c (m+n)≤
       2*(∑k∈range n,c (m+k))+pastDecay c m:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    rw [sum_range_succ,sum_range_succ,show m+(n+1)=m+n+1 by omega,pastDecay]
    linarith

theorem pastDecay_suffix_bound (c:ℕ→ℝ) (hc:∀k,0≤c k) {B:ℝ} (hB:0≤B)
    (hBc:∀k,c k≤B) (m n:ℕ):
    (∑k∈range n,pastDecay c (m+k+1))≤2*(∑k∈range n,c (m+k))+2*B:=by
  linarith [pastDecay_suffix c hc m n,pastDecay_nonneg c hc (m+n),pastDecay_le c hB hBc m]

/-- Source double weighted history sum, uniformly over the number of
scales and the birth time. Before birth costs only 8B, not mB. -/
theorem double_pastDecay_suffix (c:ℕ→ℝ) (hc:∀k,0≤c k) {B:ℝ} (hB:0≤B)
    (hBc:∀k,c k≤B) (m n:ℕ):
    (∑k∈range n,pastDecay (fun l=>pastDecay c (l+1)) (m+k+1))≤
      4*(∑k∈range n,c (m+k))+8*B:=by
  let e:=fun l=>pastDecay c (l+1)
  have he:∀l,0≤e l:=fun l=>pastDecay_nonneg c hc _
  have hE:∀l,e l≤2*B:=fun l=>pastDecay_le c hB hBc _
  have H:=pastDecay_suffix_bound e he (show 0≤2*B by positivity) hE m n
  have H':=(pastDecay_suffix_bound c hc hB hBc m n)
  change (∑k∈range n,e (m+k))≤2*(∑k∈range n,c (m+k))+2*B at H'
  change _ ≤ _
  linarith only [H,H']

end
end R17
