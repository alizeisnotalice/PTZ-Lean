import R17.CancellationExpansion

namespace R17
open Real Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {I:Type*} [Fintype I] [DecidableEq I]

def reverseScaleTail (r:ℝ) (E:ℕ→ℝ) (k:ℕ):ℝ :=
    ∑l∈range (k+1),r^(k-l)*E l

lemma reverseScaleTail_succ (r:ℝ) (E:ℕ→ℝ) (k:ℕ):
    reverseScaleTail r E (k+1)=r*reverseScaleTail r E k+E (k+1) := by
  unfold reverseScaleTail
  rw [sum_range_succ,mul_sum,Nat.sub_self,pow_zero,one_mul]
  congr 1
  apply sum_congr rfl
  intro l hl
  have h:l≤k:=by simpa only [mem_range,Nat.lt_succ_iff] using hl
  rw [show k+1-l=k-l+1 by omega,pow_succ]
  ring

theorem reverseScaleTail_nonneg {r:ℝ} (hr:0≤r) {E:ℕ→ℝ} (hE:∀k,0≤E k) (k:ℕ):
    0≤reverseScaleTail r E k := sum_nonneg fun l _=>mul_nonneg (pow_nonneg hr _) (hE l)

/-- Exact geometric Hardy cost by a receiver recurrence; no rearrangement
of an infinite series or unbounded depth factor. -/
theorem reverseScaleTail_sum {r:ℝ} (hr:0≤r) (hr':r<1) (E:ℕ→ℝ) (hE:∀k,0≤E k):
    ∀N,(∑k∈range (N+1),reverseScaleTail r E k)≤(1-r)⁻¹*∑k∈range (N+1),E k := by
  have htel:∀N,(1-r)*(∑k∈range (N+1),reverseScaleTail r E k)+r*reverseScaleTail r E N=
      ∑k∈range (N+1),E k := by
    intro N
    induction N with
    | zero =>
      simp [reverseScaleTail]
      ring
    | succ N ih =>
      rw [sum_range_succ (f:=reverseScaleTail r E),sum_range_succ (f:=E),reverseScaleTail_succ]
      nlinarith [ih]
  intro N
  have H: (1-r)*(∑k∈range (N+1),reverseScaleTail r E k)≤∑k∈range (N+1),E k:=by
    linarith [htel N,mul_nonneg hr (reverseScaleTail_nonneg hr hE N)]
  have hpos:0<1-r:=by linarith
  have H':(∑k∈range (N+1),reverseScaleTail r E k)≤(∑k∈range (N+1),E k)/(1-r):=
    (le_div_iff₀ hpos).2 (by rw [mul_comm];exact H)
  simpa only [div_eq_mul_inv,mul_comm] using H'

/-- Source D_p charges, expressed in reverse level order. W describes
the actual neighbour incidence (possibly a bounded nonnegative
majorant); C is its true column overlap. -/
def finiteErrorCharge (r:ℝ) (W:ℕ→I→I→ℝ) (w:ℕ→I→I→ℝ) (E:ℕ→I→ℝ)
    (k:ℕ) (p:I):ℝ :=
    ∑q,W k p q*(∑l∈range (k+1),r^(k-l)*∑z,composedCoeff w k l q z*E l z)

theorem finiteErrorCharge_level {r C:ℝ} (hr:0≤r) (hC:0≤C)
    (W:ℕ→I→I→ℝ) (w:ℕ→I→I→ℝ) (E:ℕ→I→ℝ)
    (hW:∀k p q,0≤W k p q) (hWcol:∀k q,∑p,W k p q≤C)
    (hw:∀k p q,0≤w k p q) (hcol:∀k q,∑p,w k p q=1) (hE:∀k p,0≤E k p) (k:ℕ):
    (∑p,finiteErrorCharge r W w E k p)≤
      C*reverseScaleTail r (fun l=>∑z,E l z) k := by
  let U:=fun q=>∑l∈range (k+1),r^(k-l)*∑z,composedCoeff w k l q z*E l z
  have hU:∀q,0≤U q:=fun q=>sum_nonneg fun l _=>mul_nonneg (pow_nonneg hr _) (sum_nonneg
    fun z _=>mul_nonneg (composedCoeff_nonneg w hw _ _ _ _) (hE l z))
  unfold finiteErrorCharge
  change (∑p,∑q,W k p q*U q)≤_
  rw [sum_comm]
  simp_rw [←sum_mul]
  refine (sum_le_sum (fun q _=>mul_le_mul_of_nonneg_right (hWcol k q) (hU q))).trans_eq ?_
  rw [←mul_sum]
  congr 1
  unfold U reverseScaleTail
  rw [sum_comm]
  apply sum_congr rfl
  intro l hl
  rw [←mul_sum,sum_comm]
  simp_rw [←sum_mul,composedCoeff_column w hcol k l (by simpa only [mem_range,Nat.lt_succ_iff] using hl),one_mul]

/-- Full global D_p total variation estimate for the actual composed
coefficients and uniformly bounded local overlap. The geometric factor
is (1-r)^-1, independent of the number of levels. -/
theorem finiteErrorCharge_total {r C:ℝ} (hr:0≤r) (hr':r<1) (hC:0≤C)
    (W:ℕ→I→I→ℝ) (w:ℕ→I→I→ℝ) (E:ℕ→I→ℝ)
    (hW:∀k p q,0≤W k p q) (hWcol:∀k q,∑p,W k p q≤C)
    (hw:∀k p q,0≤w k p q) (hcol:∀k q,∑p,w k p q=1) (hE:∀k p,0≤E k p) (N:ℕ):
    (∑k∈range (N+1),∑p,finiteErrorCharge r W w E k p)≤
      C*(1-r)⁻¹*(∑l∈range (N+1),∑z,E l z) := by
  refine (sum_le_sum (fun k _=>finiteErrorCharge_level hr hC W w E hW hWcol hw hcol hE k)).trans ?_
  rw [←mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (reverseScaleTail_sum hr hr' (fun l=>∑z,E l z)
    (fun _=>sum_nonneg fun z _=>hE _ z) N) hC

end
end R17
