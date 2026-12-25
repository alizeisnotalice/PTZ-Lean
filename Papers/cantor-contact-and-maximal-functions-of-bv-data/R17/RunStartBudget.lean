import R17.RunIncrementAssembly

namespace R17
open Finset Real MeasureTheory
open scoped BigOperators Classical Gradient
noncomputable section
set_option maxHeartbeats 1900000
variable {I:Type*} [Fintype I] [DecidableEq I]

lemma runMass_label (N:ℕ) (P:ℕ→I→I→ℝ) (u:Fin (N+1)×I→ℝ) (k:ℕ) (n:I):
    (∑i:Fin (N+1),runMass N P u k i n)=marginals P (labelProjection u) (k+1) n:=by
  have H:=actualRunMarginal_projection (d:=1) (timeTag N) (fun k i j (_:X 1)=>P k i j) u (0:X 1)
    (k+1) n
  exact H

lemma runMass_start_zero (N:ℕ) (P:ℕ→I→I→ℝ) (u:Fin (N+1)×I→ℝ)
    (hP:∀k,RowStochastic (P k)) (hum:∑a,u a=1) (hu:∀a,0< a.1.val→u a=0):
    (∑n,runMass N P u 0 (timeTag N 0) n)=1:=by
  rw [←runMass_mass N P u hP hum 0,sum_eq_single (timeTag N 0)]
  · intro i _ hi
    apply sum_eq_zero
    intro n _
    exact runMass_future_zero N P u hu 0 (Nat.zero_le _) i
      (by
        have H:i.val≠0:=by intro H;apply hi;apply Fin.ext;simpa [timeTag] using H
        exact Nat.pos_of_ne_zero H) n
  · simp

/-- The starting-mass marginal is the genuine probability of a new
label. At k=0 it is one regardless of the forced label. At subsequent
times this is exactly the off-diagonal transition probability. -/
theorem runMass_start_succ (N:ℕ) (P:ℕ→I→I→ℝ) (u:Fin (N+1)×I→ℝ)
    (hP:∀k,RowStochastic (P k)) (hu:∀a,0< a.1.val→u a=0)
    {k:ℕ} (hk:k<N):
    (∑n,runMass N P u (k+1) (timeTag N (k+1)) n)=
      ∑j,marginals P (labelProjection u) (k+1) j*(1-P (k+1) j j):=by
  let r:=timeTag N (k+1)
  simp_rw [runMass_succ]
  rw [sum_comm]
  have H:∀a:Fin (N+1)×I,(∑n,runMass N P u k a.1 a.2*runStartRow r (P (k+1)) a (r,n))=
      runMass N P u k a.1 a.2*(1-P (k+1) a.2 a.2):=by
    intro a
    by_cases ha:k<a.1.val
    · rw [runMass_future_zero N P u hu k hk.le a.1 ha a.2]
      simp
    · have hr:r≠a.1:=by
        intro he
        have he':=congrArg Fin.val he
        change (timeTag N (k+1)).val=a.1.val at he'
        rw [timeTag_val (by omega)] at he'
        omega
      have Hrow:∀n:I,runStartRow r (P (k+1)) a (r,n)=if n=a.2 then 0 else P (k+1) a.2 n:=by
        intro n
        by_cases he:n=a.2
        · simp [runStartRow,he,hr]
        · simp [runStartRow,he]
      simp_rw [Hrow,←mul_sum]
      have Hsum:(∑n:I,if n=a.2 then 0 else P (k+1) a.2 n)=1-P (k+1) a.2 a.2:=by
        have H:=sum_erase_add _ (fun n:I=>P (k+1) a.2 n) (mem_univ a.2)
        rw [(hP (k+1)).2] at H
        have he:(∑n:I,if n=a.2 then 0 else P (k+1) a.2 n)=∑n∈univ.erase a.2,P (k+1) a.2 n:=by
          rw [show univ.erase a.2=univ.filter (fun n=>n≠a.2) by ext n;simp]
          rw [sum_filter]
          apply sum_congr rfl
          intro n _
          by_cases h:n=a.2 <;> simp [h]
        rw [he]
        linarith
      rw [Hsum]
  change (∑a:Fin (N+1)×I,∑n,runMass N P u k a.1 a.2*runStartRow r (P (k+1)) a (r,n))=_
  simp_rw [H]
  rw [Fintype.sum_prod_type,sum_comm]
  simp_rw [←sum_mul,runMass_label]

variable {d:ℕ}

/-- Actual grouped spatial run-mass derivative bound (time k denotes
the first k+1 transitions, including the forced initial row). -/
theorem runMass_spatial_gradient (N:ℕ) (P:ℕ→I→I→X d→ℝ)
    (u:Fin (N+1)×I→ℝ) {x:X d} (hu:∀a,0≤u a)
    (hs:∀k,RowStochastic (fun i j=>P k i j x))
    (hd:∀k i j,DifferentiableAt ℝ (P k i j) x) (k:ℕ):
    (∑i:Fin (N+1),∑n:I,‖fderiv ℝ (fun y=>runMass N (fun l a b=>P l a b y) u k i n) x‖)≤
      ∑l∈range (k+1),∑n,marginals (fun j a b=>P j a b x) (labelProjection u) l n*
        ∑j,‖fderiv ℝ (P l n j) x‖:=by
  have H:=actualRunMarginal_gradient (timeTag N) P u hu hs hd (k+1)
  rw [Fintype.sum_prod_type] at H
  exact H

end
end R17
