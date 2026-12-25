import R17.GeometricHistoryBudget
import R17.DirectionPathBudget
import R17.DirectionBadLabels

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1700000
variable {I:Type*} [Fintype I] [DecidableEq I]

/-- A uniform row-cost cap controls the cost of replacing a marginal
by a different one in a true finite marginal expectation. -/
lemma weighted_rowCost_compare (a b f:I→ℝ) {B:ℝ}
    (hf:∀i,0≤f i∧f i≤B):
    (∑i,a i*f i)≤(∑i,b i*f i)+B*rowL1 a b:=by
  unfold rowL1
  rw [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  have H:=mul_le_mul_of_nonneg_right (le_abs_self (a i-b i)) (hf i).1
  have H':=mul_le_mul_of_nonneg_left (hf i).2 (abs_nonneg (a i-b i))
  nlinarith

/-- Endpoint-to-neighborhood propagation of the actual row costs.
All geometric weights remain literal powers of 1/2. -/
theorem marginal_history_cost (P Q:ℕ→I→I→ℝ) (u:I→ℝ)
    (hu:∀i,0≤u i) (hP:∀k,RowStochastic (P k)) (hQ:∀k,RowStochastic (Q k))
    (a c:ℕ→I→ℝ) (B C:ℝ) (hB:0≤B) (hC:0≤C)
    (ha:∀k i,0≤a k i∧a k i≤B) (hc:∀k i,0≤c k i)
    {j:ℕ}
    (hrow:∀i,a j i≤C*c j i)
    (hdiff:∀l<j,∀i,rowL1 (P l i) (Q l i)≤C*(1/2:ℝ)^(j-l)*c l i):
    let g:=fun l=>∑i,marginals Q u l i*c l i
    (∑i,marginals P u j i*a j i)≤(C+B*C)*pastDecay g (j+1):=by
  let g:=fun l=>∑i,marginals Q u l i*c l i
  have hgn:∀l,0≤g l:=fun l=>sum_nonneg (fun i _=>mul_nonneg (marginals_nonneg Q u hu hQ l i) (hc l i))
  have H:=weighted_rowCost_compare (marginals P u j) (marginals Q u j) (a j) (ha j)
  have H1:(∑i,marginals Q u j i*a j i)≤C*g j:=by
    unfold g
    rw [mul_sum]
    apply sum_le_sum
    intro i _
    simpa [mul_left_comm] using mul_le_mul_of_nonneg_left (hrow i) (marginals_nonneg Q u hu hQ j i)
  have H2:rowL1 (marginals P u j) (marginals Q u j)≤C*(pastDecay g j/2):=by
    refine (marginals_compare P Q u hu hP hQ j).trans ?_
    have Hbound:(∑l∈range j,∑i,marginals Q u l i*rowL1 (P l i) (Q l i))≤
      ∑l∈range j,C*(1/2:ℝ)^(j-l)*g l:=by
      apply sum_le_sum
      intro l hl
      unfold g
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      simpa [mul_assoc,mul_left_comm,mul_comm] using
        mul_le_mul_of_nonneg_left (hdiff l (mem_range.mp hl) i) (marginals_nonneg Q u hu hQ l i)
    refine Hbound.trans_eq ?_
    simp_rw [mul_assoc]
    rw [←mul_sum]
    congr 1
    cases j with
    | zero=>simp [pastDecay]
    | succ j=>
      rw [pastDecay_sum_formula g j,sum_div]
      apply sum_congr rfl
      intro l hl
      have H:l≤j:=by have h:=mem_range.mp hl;omega
      rw [show j+1-l=j-l+1 by omega,pow_succ]
      ring
  have H3:=mul_le_mul_of_nonneg_left H2 hB
  change _≤_
  rw [pastDecay]
  have hp:=pastDecay_nonneg g hgn j
  nlinarith [mul_nonneg (mul_nonneg hB hC) (hgn j),mul_nonneg hC hp]

variable {d:ℕ} {Z:Type*} [Fintype Z]

/-- The mixed process uses a forced row at zero and true replacement
rows thereafter. First forced rate is one, as in source §4. -/
def mixedDirectionRow (τ:ℝ) (lab:I→X d) (θ:ℕ→Z→X d) (ν:ℕ→Z→I)
    (φ:ℕ→Z→ℝ) (k:ℕ):I→I→ℝ:=
  if k=0 then forcedRow (ν k) (φ k) else replacementRow τ lab (θ k) (ν k) (φ k)

def mixedDirectionRate (τ:ℝ) (lab:I→X d) (θ:ℕ→Z→X d) (φ:ℕ→Z→ℝ)
    (u:I→ℝ) (k:ℕ):ℝ:=
  if k=0 then 1 else expectedReplacement τ lab (θ k) (φ k) u

lemma mixedDirection_stochastic {τ:ℝ} (hτ:0<τ) (lab:I→X d)
    (θ:ℕ→Z→X d) (ν:ℕ→Z→I) (φ:ℕ→Z→ℝ) (hφ:∀k z,0≤φ k z) (hs:∀k,∑z,φ k z=1):
    ∀k,RowStochastic (mixedDirectionRow τ lab θ ν φ k):=by
  intro k
  unfold mixedDirectionRow
  split_ifs
  · exact forcedRow_stochastic _ _ (hφ k) (hs k)
  · exact replacementRow_stochastic hτ lab _ _ _ (hφ k) (hs k)

/-- Exact absorbing-string budget on an arbitrary suffix of the mixed
process. This handles arbitrary birth levels with the actual incoming
marginal and counts the forced initial transition as one exceptional step. -/
theorem mixedAngular_suffix {τ:ℝ} (hτ:0<τ) (lab:I→X d)
    (θ:ℕ→Z→X d) (ν:ℕ→Z→I) (φ:ℕ→Z→ℝ) (hφ:∀k z,0≤φ k z) (hs:∀k,∑z,φ k z=1)
    (u:I→ℝ) (hu:∀i,0≤u i) (hum:∑i,u i=1)
    (mark:ℕ→X d) (bad:ℕ→Bool) {m N:ℕ} (hm:m≤N)
    (hinitial:bad 0=true)
    (hmark:∀k∈Icc m N,bad k=false→mark (k+1)=mark k)
    (hnear:∀k∈Icc m N,bad k=false→∀z,φ k z≠0→‖θ k z-mark k‖≤3*τ/16)
    (hν:∀k z,‖lab (ν k z)-θ k z‖≤τ/16):
    let P:=mixedDirectionRow τ lab θ ν φ
    (∑k∈Icc m N,mixedDirectionRate τ lab θ φ (marginals P u k) k)≤
      1+2*∑k∈Icc m N,(if bad k then (1:ℝ) else 0):=by
  let P:=mixedDirectionRow τ lab θ ν φ
  let R:=fun k=>mixedDirectionRate τ lab θ φ (marginals P u k) k
  let S:=fun k=>univ.filter (fun n=>‖lab n-mark k‖≤τ/4)
  let M:=fun k=>subsetMass (S k) (marginals P u k)
  have hP:=mixedDirection_stochastic hτ lab θ ν φ hφ hs
  have hmn:=marginals_nonneg P u hu hP
  have hm':∀k,∑i,marginals P u k i=1:=fun k=>(marginals_mass _ _ hP k).trans hum
  have hM0:∀k,0≤M k:=fun k=>subsetMass_nonneg _ _ (hmn k)
  have hM1:∀k,M k≤1:=fun k=>(subsetMass_le_total _ _ (hmn k)).trans_eq (hm' k)
  have hR:∀k,R k≤1:=by
    intro k
    unfold R mixedDirectionRate
    split_ifs
    · exact le_rfl
    · exact expectedReplacement_le_one hτ lab _ _ (hφ k) (hs k) _ (hmn k) (hm' k)
  have H:∀k∈Icc m N,R k≤M (k+1)-M k+2*(if bad k then (1:ℝ) else 0):=by
    intro k hk
    cases hb:bad k
    · have hk0:k≠0:=by intro H;rw [H,hinitial] at hb;contradiction
      have Hgeo:=good_geometry_absorption hτ lab (θ k) (ν k) (φ k) (mark k) (hnear k hk hb) (hν k)
      have Habs:=good_step_absorption lab (θ k) (ν k) (φ k) (hs k) (S k) Hgeo.1 Hgeo.2 (marginals P u k)
      have He:M (k+1)=M k+R k:=by
        unfold M R mixedDirectionRate
        rw [if_neg hk0]
        unfold S
        rw [hmark k hk hb]
        change subsetMass _ (rowPush (marginals P u k) (P k))=_
        unfold P mixedDirectionRow
        rw [if_neg hk0]
        exact Habs
      simp [hb]
      linarith
    · simp [hb]
      linarith [hR k,hM0 (k+1),hM1 k]
  have Hb:=sum_le_sum (s:=Icc m N) (fun k hk=>H k hk)
  rw [sum_add_distrib,←mul_sum] at Hb
  have he:Icc m N=Ico m (N+1):=by ext k;simp only [mem_Icc,mem_Ico];omega
  rw [he,sum_Ico_sub M (by omega),←he] at Hb
  change _≤_
  linarith [hM1 (N+1),hM0 m]

end
end R17
