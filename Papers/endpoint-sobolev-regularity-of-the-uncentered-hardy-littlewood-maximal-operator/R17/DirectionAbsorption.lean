import R17.DirectionTransition

namespace R17
open Real Metric Set Finset
open scoped BigOperators Classical ENNReal NNReal
noncomputable section
set_option maxHeartbeats 1300000
variable {d:ℕ}
variable {I Z:Type*} [Fintype I] [DecidableEq I] [Fintype Z]

lemma pointMass_sum_in (S:Finset I) (i:I):
    (∑j∈S,pointMass i j)=if i∈S then 1 else 0:=by simp [pointMass]

/-- A label set containing every active replacement target and requiring
zero replacement probability for all its members absorbs all subsequent
replacement mass. This is the exact finite stochastic counterpart of
the source's "one replacement per good string" argument. -/
theorem replacement_absorbs {τ:ℝ} (lab:I→X d) (θ:Z→X d) (ν:Z→I) (φ:Z→ℝ)
    (hs:∑z,φ z=1) (S:Finset I)
    (hν:∀z,φ z≠0→ ν z∈S)
    (hzero:∀n∈S,∀z,φ z≠0→ replaceProbability τ (lab n) (θ z)=0)
    (n:I):
    (∑j∈S,replacementRow τ lab θ ν φ n j)=
      (if n∈S then 1 else 0)+replacementRate τ lab θ φ n := by
  unfold replacementRow replacementRate
  rw [sum_comm]
  simp_rw [←mul_sum,sum_add_distrib,←mul_sum,pointMass_sum_in]
  have he:∀z,φ z*((1-replaceProbability τ (lab n) (θ z))*(if n∈S then 1 else 0)+
      replaceProbability τ (lab n) (θ z)*(if ν z∈S then 1 else 0))=
      φ z*(if n∈S then 1 else 0)+φ z*replaceProbability τ (lab n) (θ z):=by
    intro z
    by_cases hz:φ z=0
    · simp [hz]
    · rw [if_pos (hν z hz)]
      by_cases hn:n∈S
      · simp [hn,hzero n hn z hz]
      · simp [hn]
  simp_rw [he]
  rw [sum_add_distrib,←sum_mul,hs,one_mul]

def subsetMass (S:Finset I) (u:I→ℝ):ℝ:=∑j∈S,u j

def expectedReplacement (τ:ℝ) (lab:I→X d) (θ:Z→X d) (φ:Z→ℝ) (u:I→ℝ):ℝ :=
  ∑ n,u n*replacementRate τ lab θ φ n

lemma expectedReplacement_nonneg {τ:ℝ} (lab:I→X d) (θ:Z→X d) (φ:Z→ℝ)
    (hφ:∀z,0≤φ z) (u:I→ℝ) (hu:∀i,0≤u i):
    0≤expectedReplacement τ lab θ φ u:=
  sum_nonneg fun i _=>mul_nonneg (hu i) (replacementRate_nonneg lab θ φ hφ i)

lemma subsetMass_nonneg (S:Finset I) (u:I→ℝ) (hu:∀i,0≤u i):
    0≤subsetMass S u:=sum_nonneg fun i _=>hu i
lemma subsetMass_le_total (S:Finset I) (u:I→ℝ) (hu:∀i,0≤u i):
    subsetMass S u≤∑i,u i:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=>hu i)

theorem good_step_absorption {τ:ℝ} (lab:I→X d) (θ:Z→X d) (ν:Z→I) (φ:Z→ℝ)
    (hs:∑z,φ z=1) (S:Finset I)
    (hν:∀z,φ z≠0→ ν z∈S)
    (hzero:∀n∈S,∀z,φ z≠0→ replaceProbability τ (lab n) (θ z)=0)
    (u:I→ℝ):
    subsetMass S (rowPush u (replacementRow τ lab θ ν φ))=
      subsetMass S u+expectedReplacement τ lab θ φ u := by
  unfold subsetMass rowPush expectedReplacement
  rw [sum_comm]
  simp_rw [←mul_sum,replacement_absorbs lab θ ν φ hs S hν hzero,mul_add,sum_add_distrib]
  congr 1
  simp_rw [mul_ite,mul_one,mul_zero]
  rw [sum_ite]
  simp

/-- The geometric net tolerance in source §4 forces all good-string
targets into a common absorbing label set. Every original direction
θ at such a step lies in a ball of radius 3τ/16 about the fixed mark. -/
theorem good_geometry_absorption {τ:ℝ} (hτ:0<τ) (lab:I→X d) (θ:Z→X d)
    (ν:Z→I) (φ:Z→ℝ) (mark:X d)
    (hnear:∀z,φ z≠0→‖θ z-mark‖≤3*τ/16)
    (hν:∀z,‖lab (ν z)-θ z‖≤τ/16):
    let S:=univ.filter (fun n=>‖lab n-mark‖≤τ/4)
    (∀z,φ z≠0→ ν z∈S)∧
    (∀n∈S,∀z,φ z≠0→ replaceProbability τ (lab n) (θ z)=0) := by
  dsimp
  constructor
  · intro z hz
    rw [mem_filter]
    refine ⟨mem_univ _,?_⟩
    have H:=norm_add_le (lab (ν z)-θ z) (θ z-mark)
    rw [sub_add_sub_cancel] at H
    linarith [hν z,hnear z hz]
  · intro n hn z hz
    have Hn:‖lab n-mark‖≤τ/4:=(mem_filter.mp hn).2
    apply replaceProbability_zero hτ
    have H:=norm_sub_le (lab n-mark) (θ z-mark)
    rw [sub_sub_sub_cancel_right] at H
    linarith [hnear z hz]

/-- No fixed hidden Markov probability space is needed: for actual
finite marginal transitions in a good string, total expected
replacement rate telescopes to a difference of two masses in [0,1]. -/
theorem good_string_budget {τ:ℝ} (hτ:0<τ) (lab:I→X d)
    (θ:ℕ→Z→X d) (ν:ℕ→Z→I) (φ:ℕ→Z→ℝ)
    (hφ:∀k z,0≤φ k z) (hs:∀k,∑z,φ k z=1)
    (u:I→ℝ) (hu:∀i,0≤u i) (hum:∑i,u i=1)
    (S:Finset I) (N:ℕ)
    (hν:∀k<N,∀z,φ k z≠0→ ν k z∈S)
    (hzero:∀k<N,∀n∈S,∀z,φ k z≠0→ replaceProbability τ (lab n) (θ k z)=0):
    let P:=fun k=>replacementRow τ lab (θ k) (ν k) (φ k)
    (∑k∈range N,expectedReplacement τ lab (θ k) (φ k) (marginals P u k))≤1 := by
  let P:=fun k=>replacementRow τ lab (θ k) (ν k) (φ k)
  have hP:∀k,RowStochastic (P k):=fun k=>replacementRow_stochastic hτ lab (θ k) (ν k) (φ k) (hφ k) (hs k)
  have hmn:=marginals_nonneg P u hu hP
  have hm:∀k,∑i,marginals P u k i=1:=by
    intro k
    induction k with
    | zero => exact hum
    | succ k ih =>
      change (∑i,rowPush (marginals P u k) (P k) i)=1
      rw [rowPush_mass _ (hP k),ih]
  have htel:∀k≤N,(∑j∈range k,expectedReplacement τ lab (θ j) (φ j) (marginals P u j))+
      subsetMass S u=subsetMass S (marginals P u k):=by
    intro k
    induction k with
    | zero => simp [marginals]
    | succ k ih =>
      intro hk
      rw [sum_range_succ]
      have H:=good_step_absorption lab (θ k) (ν k) (φ k) (hs k) S
        (hν k (by omega)) (hzero k (by omega)) (marginals P u k)
      change subsetMass S (marginals P u (k+1))=_ at H
      linarith [ih (by omega)]
  have H1 := subsetMass_le_total S _ (hmn N)
  rw [hm N] at H1
  linarith [htel N le_rfl,subsetMass_nonneg S _ hu]

end
end R17
