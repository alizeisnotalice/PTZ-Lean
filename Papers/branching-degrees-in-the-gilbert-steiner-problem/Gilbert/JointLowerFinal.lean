import Gilbert.JointLowerFiniteConstruction
import Gilbert.JointLowerBudgetNet
import Gilbert.JointLowerSmall
import Gilbert.JointLowerFinalAux
open Set Filter
open scoped Topology BigOperators
noncomputable section
namespace GS.JointLower
set_option maxHeartbeats 2600000

/-- Glue the scalar budget estimates to the actual finite geometric receiver.
The only input still left to discharge is the sparse budget selection. -/
theorem realized_of_sparse_budget (q:ℕ→ℕ) (a:ℕ→ℝ) (hq:Tendsto q atTop atTop)
    (ha:∀ j,a j∈Ioo (0:ℝ) (1/2)) (ha0:Tendsto a atTop (𝓝 0))
    {c:ℝ} (hc:0<c) (hc1:c<1)
    (s₀:ℕ) (L₀:ℝ) (hL₀:0 ≤ L₀) (S:ℕ→Finset ℕ)
    (scope : ∀ᶠ j in atTop,∀ s:ℕ,2 ≤ s → s ≤ targetK (q j) c (a j) → s₀ ≤ s →
      L₀ ≤ Real.log ((2*(targetK (q j) c (a j):ℝ))/s) → s∈S j)
    (large : ∀ᶠ j in atTop,∀ s∈S j,0<s ∧
      1 ≤ lambda (2*(targetK (q j) c (a j):ℝ)) (1-a j) s)
    (sparse : ∀ᶠ j in atTop,
      sparseBudget (q j) (sampleK (q j) (targetK (q j) c (a j))) (S j)
        (fun s=>lambda (2*(targetK (q j) c (a j):ℝ)) (1-a j) s) < 1/4) :
    ∀ᶠ j in atTop,targetN (q j) c (a j)∈equalMassCounts (q j+1) (1-a j) := by
  let k (j:ℕ) := targetK (q j) c (a j)
  let n (j:ℕ) : ℝ := 2*(k j:ℝ)
  let p (j:ℕ) := 1-a j
  let m (j:ℕ) := sampleK (q j) (k j)
  let B := denseB L₀
  let ξ := denseXi c L₀
  let M (j:ℕ) := gridM (q j) ξ
  have haP (j:ℕ) : 0<a j := (ha j).1
  have p1 (j:ℕ) : p j<1 := by dsimp[p];linarith [haP j]
  have pp (j:ℕ) : 1/2<p j := by dsimp[p];linarith [(ha j).2]
  have pt:Tendsto p atTop (𝓝 1) := by simpa [p] using (tendsto_const_nhds (x:=(1:ℝ))).sub ha0
  have ξp:0<ξ := xi_pos hc hc1
  have B0:0 ≤ B := Real.sqrt_nonneg _
  have nt:Tendsto n atTop atTop := by
    have h:=targetN_tendsto q a hq haP ha0 hc
    simpa only [n,k,targetN,Nat.cast_mul,Nat.cast_ofNat] using h
  have small := all_small n p nt pt p1 s₀
  have nb := netBudget_eventually q a hq haP ha0 hc hc1 ξp B0
  have pb := pairBudget_eventually q a hq haP ha0 hc hc1
  have ratio := sampleK_ratio_tendsto q a hq haP ha0 hc
  have ovs := ratio.eventually_lt_const (by linarith [gap_pos hc hc1] : (1:ℝ)<1+gapRatio c/4)
  have two := ratio.eventually_lt_const (by norm_num : (1:ℝ)<2)
  have kp := target_eventually_pos q a hq haP ha0 hc
  filter_upwards [scope,large,sparse,small,nb,pb,ovs,two,kp,hq.eventually (eventually_ge_atTop (1:ℕ))] with j hscope hlarge hsparse hsmall hnb hpb hov htwo hkp hqj
  have hQ : 0<q j := by omega
  have hK : 0<k j := hkp
  have hKM : k j ≤ m j := sampleK_lower _ _
  have hMp : 0<M j := (gridM_bounds _ ξp).1
  have hpow : n j^(2*(1-p j))-1 ≤ c*(1-p j)*(q j:ℝ) := by
    have hN : 1 ≤ targetN (q j) c (a j) := by unfold targetN;omega
    have H := (target_power_bounds (Nat.cast_nonneg (α:=ℝ) (q j)) hc (haP j)
      (by linarith [(ha j).2] : 2*a j ≤ 1) hN).2
    simpa only [n,k,p,sub_sub_cancel,targetN,Nat.cast_mul,Nat.cast_ofNat] using H
  have hmesh : 2*(q j:ℝ)/(M j:ℝ) ≤ ξ := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hMp)).mpr
    have H := (gridM_bounds (q j) ξp).2.1
    exact (div_le_iff₀ ξp).mp H |>.trans_eq (mul_comm _ _)
  have hR : 0<(q j:ℝ)+B := add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hQ) B0
  have hC : ∀ s:ℕ,2 ≤ s→s ≤ k j→1+(99/100:ℝ)*((s:ℝ)-1) ≤ lambda (n j) (p j) s ∨ s∈S j ∨
    (∃ t:ℝ,0<t ∧ 0 ≤ denseShift (n j) L₀ s ∧ 0 ≤ lambda (n j) (p j) s ∧
      (s:ℝ)*denseShift (n j) L₀ s+2*(m j:ℝ)*(Real.exp (t^2/2-t*denseShift (n j) L₀ s)/(Real.exp 1*t)+ξ+2*(q j:ℝ)/(M j:ℝ)) ≤ Real.sqrt ((q j:ℝ)*(s:ℝ)*lambda (n j) (p j) s)) :=
    size_criteria hQ hK (p1 j) hc hc1 hpow (S j) hscope hsmall hov.le htwo.le hmesh
  have hbud : sparseBudget (q j) (m j) (S j) (fun s=>lambda (n j) (p j) s) +
      netBudget (q j) (k j) (m j) (M j) B ξ + pairBudget (q j) (k j) (m j) < 1 := by
    change sparseBudget (q j) (m j) (S j) (fun s=>lambda (n j) (p j) s)<1/4 at hsparse
    change netBudget (q j) (k j) (m j) (M j) B ξ<1/4 at hnb
    change pairBudget (q j) (k j) (m j)<1/4 at hpb
    linarith
  change 2*k j∈equalMassCounts (q j+1) (p j)
  exact finite_joint_lower hQ hK hKM hMp (pp j) (p1 j) (S j) hlarge
    (denseShift (n j) L₀) B ξ (fun i _=>denseShift_bound hL₀ i) hR ξp hbud hC
end GS.JointLower
