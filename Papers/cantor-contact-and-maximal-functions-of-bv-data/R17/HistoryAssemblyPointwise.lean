import R17.FiniteHistoryRegularity
import R17.ActualGradientGrid
import R17.GeometricHistoryBudget

namespace R17
open MeasureTheory Finset Set Real Filter
open scoped ENNReal NNReal Topology Classical BigOperators Gradient
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)] {I:Type*} [Fintype I] [DecidableEq I]

def spatialRunMass (N:ℕ) (P:ℕ→I→I→X d→ℝ) (u:Fin (N+1)×I→ℝ)
    (k:ℕ) (i:Fin (N+1)) (n:I) (x:X d):ℝ:=
  runMass N (fun l a b=>P l a b x) u k i n

lemma spatialRunMass_bounds (N:ℕ) (P:ℕ→I→I→X d→ℝ) (u:Fin (N+1)×I→ℝ)
    (hu:∀a,0 ≤ u a) (hum:∑a,u a=1) (hP:∀l x,RowStochastic (fun i j=>P l i j x))
    (k:ℕ) (i:Fin (N+1)) (n:I) (x:X d):0 ≤ spatialRunMass N P u k i n x ∧ spatialRunMass N P u k i n x ≤ 1:=by
  exact actualMarginal_bounds _ u hu hum (fun l=>runStartRow_stochastic (timeTag N l) (hP l x)) (k+1) (i,n)

lemma spatialRunMass_future_zero (N:ℕ) (P:ℕ→I→I→X d→ℝ) (u:Fin (N+1)×I→ℝ)
    (hu0:∀a,0 < a.1.val→u a=0) {k:ℕ} (hk:k ≤ N) {i:Fin (N+1)} (hi:k < i.val) (n:I):
    spatialRunMass N P u k i n=0:=by
  funext x
  exact runMass_future_zero N _ u hu0 k hk i hi n

lemma spatialRunMass_lipschitz (N:ℕ) (P:ℕ→I→I→X d→ℝ) (u:Fin (N+1)×I→ℝ)
    (hu:∀a,0 ≤ u a) (hum:∑a,u a=1) (hP:∀l x,RowStochastic (fun i j=>P l i j x))
    (hLip:∀l i j,∃K:ℝ≥0,LipschitzWith K (P l i j)) (k:ℕ) (i:Fin (N+1)) (n:I):
    ∃K:ℝ≥0,LipschitzWith K (spatialRunMass N P u k i n):=runMass_lipschitz N P u hu hum hP hLip k i n

def runStartRate (N:ℕ) (P:ℕ→I→I→X d→ℝ) (u:Fin (N+1)×I→ℝ)
    (k:ℕ) (x:X d):ℝ:=∑n,spatialRunMass N P u k (timeTag N k) n x

def runLabelRate (N:ℕ) (P:ℕ→I→I→X d→ℝ) (u:Fin (N+1)×I→ℝ)
    (k:ℕ) (n:I) (x:X d):ℝ:=∑i:Fin (N+1),spatialRunMass N P u k i n x

def runDerivativeRate (N:ℕ) (P:ℕ→I→I→X d→ℝ) (u:Fin (N+1)×I→ℝ)
    (k:ℕ) (x:X d):ℝ:=
  ∑i:Fin (N+1),∑n:I,‖fderiv ℝ (spatialRunMass N P u k i n) x‖

/-- Rearrange the actual running-increment sums from start-major to
time-major order, using the exact future-zero property of the true
Markov law. This equality applies to arbitrary signed rewards. -/
lemma runMass_reward_reorder (N:ℕ) (P:ℕ→I→I→ℝ) (u:Fin (N+1)×I→ℝ)
    (hu0:∀a,0 < a.1.val→u a=0) (reward:ℕ→Fin (N+1)→I→ℝ):
    (∑i:Fin (N+1),∑n:I,∑k∈Finset.Icc i.val N,runMass N P u k i n*reward k i n)=
      ∑k∈range (N+1),∑i:Fin (N+1),∑n:I,runMass N P u k i n*reward k i n:=by
  have H:∀i:Fin (N+1),∀n:I,
      (∑k∈Finset.Icc i.val N,runMass N P u k i n*reward k i n)=
      ∑k∈range (N+1),runMass N P u k i n*reward k i n:=by
    intro i n
    apply sum_subset (by intro k hk;exact mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2))
    intro k hk hnot
    have hi:k < i.val:=by
      have H1:=mem_range.mp hk
      rw [Finset.mem_Icc,not_and_or] at hnot
      omega
    rw [runMass_future_zero N P u hu0 k (by have H:=mem_range.mp hk;omega) i hi n,zero_mul]
  simp_rw [H]
  rw [sum_comm]
  calc
    _=∑n:I,∑k∈range (N+1),∑i:Fin (N+1),runMass N P u k i n*reward k i n:=by
      apply sum_congr rfl;intro n _;rw [sum_comm]
    _=∑k∈range (N+1),∑n:I,∑i:Fin (N+1),runMass N P u k i n*reward k i n:=by rw [sum_comm]
    _=_:=by apply sum_congr rfl;intro k _;rw [sum_comm]

/-- Literal finite signed-history inequality, in time-major order.
The baseline has the true start rate, and the cone error has the true
post-transition label marginal. -/
theorem fullMaximum_history_timeMajor (N:ℕ) (P:ℕ→I→I→X d→ℝ)
    (u:Fin (N+1)×I→ℝ) (hu:∀a,0 ≤ u a) (hu0:∀a,0 < a.1.val→u a=0)
    (hum:∑a,u a=1) (hP:∀k x,RowStochastic (fun i j=>P k i j x))
    (G H:ℕ→X d→ℝ) (lab:I→X d) (hlab:∀n,‖lab n‖=1) {x:X d}
    (hg:∀k,DifferentiableAt ℝ (G k) x) (hh:∀k,DifferentiableAt ℝ (H k) x)
    (hq:∀i k,DifferentiableAt ℝ (blockMaximum G i k) x)
    {γ:ℝ} (hγ:0 ≤ γ):
    γ*‖gradient (blockMaximum G 0 N) x‖ ≤ (∑k∈range (N+1),runStartRate N P u k x*‖gradient (H k) x‖)+
      (∑k∈range (N+1),∑i:Fin (N+1),∑n:I,spatialRunMass N P u k i n x*fderiv ℝ (blockIncrement G H i.val k) x (lab n))+
      (1+γ)*(∑k∈range (N+1),∑n:I,runLabelRate N P u k n x*reverseConeError (lab n) (gradient (G k) x) γ):=by
  let b:=fun k i n=>spatialRunMass N P u k i n x
  let p:=fun k=>gradient (G k) x
  let h:=fun k=>gradient (H k) x
  let q:=fun i k=>gradient (blockMaximum G i k) x
  have hSource:=fullMaximum_signed_history N (fun l a b=>P l a b x) u hu hu0 hum (fun l=>hP l x)
    G lab hlab p q h (fun k _=>(hg k).hasGradientAt) (fun i k _ _=>(hq i k).hasGradientAt) hγ
  have HB:∀i:Fin (N+1),∀n,0 ≤ b i.val i n:=fun i n=> (spatialRunMass_bounds N P u hu hum hP i.val i n x).1
  have hbase:(∑i:Fin (N+1),∑n:I,b i.val i n*@inner ℝ _ _ (lab n) (h i.val)) ≤ ∑k∈range (N+1),runStartRate N P u k x*‖h k‖:=by
    calc
      _≤∑i:Fin (N+1),∑n:I,b i.val i n*‖h i.val‖:=by
        apply sum_le_sum;intro i _
        apply sum_le_sum;intro n _
        apply mul_le_mul_of_nonneg_left _ (HB i n)
        have HH:=real_inner_le_norm (lab n) (h i.val)
        simpa [hlab n] using HH
      _=∑k∈range (N+1),runStartRate N P u k x*‖h k‖:=by
        rw [←Fin.sum_univ_eq_sum_range]
        apply sum_congr rfl;intro i _
        have he:timeTag N i.val=i:=Fin.ext (min_eq_left (Nat.le_of_lt_succ i.isLt))
        unfold runStartRate
        rw [he,sum_mul]
  have hinc:∀(i:Fin (N+1)) (k:ℕ) (n:I),i.val ≤ k→
      @inner ℝ _ _ (lab n) (blockIncrementGradient h q i.val k)=fderiv ℝ (blockIncrement G H i.val k) x (lab n):=by
    intro i k n hik
    have HH:=blockIncrement_hasGradient G H q h (fun i k _=>(hq i k).hasGradientAt) (fun k=>(hh k).hasGradientAt) hik
    rw [←HH.gradient,←gradient_directional_inner]
    rfl
  have hincsum:(∑i:Fin (N+1),∑n:I,∑k∈Finset.Icc i.val N,b k i n*@inner ℝ _ _ (lab n) (blockIncrementGradient h q i.val k))=
      ∑k∈range (N+1),∑i:Fin (N+1),∑n:I,b k i n*fderiv ℝ (blockIncrement G H i.val k) x (lab n):=by
    calc
      _=∑i:Fin (N+1),∑n:I,∑k∈Finset.Icc i.val N,b k i n*fderiv ℝ (blockIncrement G H i.val k) x (lab n):=by
        apply sum_congr rfl;intro i _
        apply sum_congr rfl;intro n _
        apply sum_congr rfl;intro k hk
        rw [hinc i k n (Finset.mem_Icc.mp hk).1]
      _=_:=runMass_reward_reorder N (fun l a b=>P l a b x) u hu0 _
  have herr:(∑i:Fin (N+1),∑n:I,∑k∈Finset.Icc i.val N,b k i n*reverseConeError (lab n) (p k) γ)=
      ∑k∈range (N+1),∑n:I,runLabelRate N P u k n x*reverseConeError (lab n) (p k) γ:=by
    change (∑i:Fin (N+1),∑n:I,∑k∈Finset.Icc i.val N,runMass N (fun l a b=>P l a b x) u k i n*reverseConeError (lab n) (p k) γ)=_
    rw [runMass_reward_reorder N (fun l a b=>P l a b x) u hu0 (fun k _ n=>reverseConeError (lab n) (p k) γ)]
    apply sum_congr rfl;intro k _
    rw [sum_comm]
    simp_rw [←sum_mul]
    rfl
  change γ*‖q 0 N‖ ≤ ∑i:Fin (N+1),∑n:I,(b i.val i n*@inner ℝ _ _ (lab n) (h i.val)+
    (∑l∈Finset.Icc i.val N,b l i n*@inner ℝ _ _ (lab n) (blockIncrementGradient h q i.val l))+
    (1+γ)*∑l∈Finset.Icc i.val N,b l i n*reverseConeError (lab n) (p l) γ) at hSource
  simp_rw [sum_add_distrib,←mul_sum] at hSource
  rw [hincsum,herr] at hSource
  exact hSource.trans (add_le_add_right (add_le_add_right hbase _) _)

end
end R17
