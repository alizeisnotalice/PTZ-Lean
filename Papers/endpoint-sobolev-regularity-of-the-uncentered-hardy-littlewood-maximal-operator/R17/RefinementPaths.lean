import R17.GridMassDefect
import R17.BirthFlow
import Mathlib.Data.Fin.Tuple.Basic

namespace R17
open Finset Real
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {I E:Type*} [Fintype I] [DecidableEq I]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Unrolled actual refinement path coefficient: a path of length k+1
has the product of its consecutive interpolation weights. The recursive
form exactly matches the append operation on finite tuples. -/
def prefixCoeff (w:ℕ→I→I→ℝ):(k:ℕ)→(Fin (k+1)→I)→ℝ
  | 0,p => 1
  | k+1,p => prefixCoeff w k (Fin.init p)*w k ((Fin.init p) (Fin.last k)) (p (Fin.last (k+1)))

lemma prefixCoeff_snoc (w:ℕ→I→I→ℝ) (k:ℕ) (p:Fin (k+1)→I) (q:I):
    prefixCoeff w (k+1) (Fin.snoc p q)=prefixCoeff w k p*w k (p (Fin.last k)) q := by
  rw [prefixCoeff,Fin.init_snoc,Fin.snoc_last]

lemma prefixCoeff_nonneg (w:ℕ→I→I→ℝ) (hw:∀k p q,0≤w k p q):
    ∀k p,0≤prefixCoeff w k p:=by
  intro k
  induction k with
  | zero => intro p;norm_num [prefixCoeff]
  | succ k ih =>
    intro p
    exact mul_nonneg (ih _) (hw k _ _)

/-- Exact path coefficient marginal at every terminal label: refinement
columns stochastic imply the coefficients of all paths ending there sum
to one, with no independence or uniform-path assumption. -/
theorem prefixCoeff_column (w:ℕ→I→I→ℝ) (hc:∀k q,∑p,w k p q=1):
    ∀k q,(∑p:Fin (k+1)→I,if p (Fin.last k)=q then prefixCoeff w k p else 0)=1 := by
  intro k
  induction k with
  | zero =>
    intro q
    rw [sum_eq_single (fun _=>q)]
    · simp [prefixCoeff]
    · intro p hp hne
      have hn:p (Fin.last 0)≠q:=by
        intro he
        apply hne
        funext i
        have hi : i = Fin.last 0 := by apply Fin.ext; omega
        rw [hi,he]
      rw [if_neg hn]
    · simp
  | succ k ih =>
    intro q
    let E:=Fin.snocEquiv (fun _ :Fin (k+2)=>I)
    have hEq:
      (∑p:Fin (k+2)→I,if p (Fin.last (k+1))=q then prefixCoeff w (k+1) p else 0)=
        ∑t:I×(Fin (k+1)→I),if t.1=q then prefixCoeff w k t.2*w k (t.2 (Fin.last k)) t.1 else 0 := by
      apply Fintype.sum_equiv E.symm
      intro p
      change (if p (Fin.last (k+1))=q then prefixCoeff w (k+1) p else 0)=
        if p (Fin.last (k+1))=q then prefixCoeff w k (Fin.init p)*w k ((Fin.init p) (Fin.last k)) (p (Fin.last (k+1))) else 0
      rw [prefixCoeff]
    rw [hEq,Fintype.sum_prod_type]
    -- Sum over the terminal q first.
    have h1:(∑a:I,∑p:Fin (k+1)→I,if a=q then prefixCoeff w k p*w k (p (Fin.last k)) a else 0)=
        ∑p:Fin (k+1)→I,prefixCoeff w k p*w k (p (Fin.last k)) q := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [sum_eq_single q]
      · simp
      · intro b _ hne
        simp [hne]
      · simp
    -- regroup prefix tuples by their last label.
    have h2:(∑p:Fin (k+1)→I,prefixCoeff w k p*w k (p (Fin.last k)) q)=
        ∑i:I,w k i q*(∑p:Fin (k+1)→I,if p (Fin.last k)=i then prefixCoeff w k p else 0) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [sum_eq_single (p (Fin.last k))]
      · simp [mul_comm]
      · intro b hb hne
        rw [if_neg (Ne.symm hne),mul_zero]
      · simp
    rw [h1,h2]
    simp_rw [ih,mul_one]
    exact hc k q

def prefixMass (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (k:ℕ) (p:Fin (k+1)→I):ℝ :=
  prefixCoeff w k p*a k (p (Fin.last k))

lemma prefixMass_snoc (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (k:ℕ) (p:Fin (k+1)→I) (q:I):
    prefixMass w a (k+1) (Fin.snoc p q)=prefixCoeff w k p*w k (p (Fin.last k)) q*a (k+1) q:=by
  rw [prefixMass,prefixCoeff_snoc,Fin.snoc_last]

/-- The actual children of every unrolled prefix preserve its vector,
while the scalar mass may increase. This is the exact conservation
used by the stopped-angle forest. -/
theorem prefixMass_vector_refine (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ) (θ:ℕ→I→E)
    (hvec:∀k i,(∑q,(w k i q*a (k+1) q) • θ (k+1) q)=a k i • θ k i)
    (k:ℕ) (p:Fin (k+1)→I):
    (∑q,prefixMass w a (k+1) (Fin.snoc p q) • θ (k+1) q)=
      prefixMass w a k p • θ k (p (Fin.last k)) := by
  simp_rw [prefixMass_snoc,mul_assoc,mul_smul]
  rw [←smul_sum]
  simp_rw [←mul_smul]
  rw [hvec,prefixMass,mul_smul]

theorem prefixMass_scalar_refine (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hw:∀k i j,0≤w k i j)
    (ha:∀k i,a k i≤∑q,w k i q*a (k+1) q)
    (k:ℕ) (p:Fin (k+1)→I):
    prefixMass w a k p≤∑q,prefixMass w a (k+1) (Fin.snoc p q) := by
  unfold prefixMass
  simp_rw [prefixCoeff_snoc,Fin.snoc_last,mul_assoc,←mul_sum]
  exact mul_le_mul_of_nonneg_left (ha k _) (prefixCoeff_nonneg w hw k p)

/-- Exact scalar total mass at a level of the unrolled tree. -/
theorem prefixMass_level_total (w:ℕ→I→I→ℝ) (a:ℕ→I→ℝ)
    (hc:∀k q,∑p,w k p q=1) (k:ℕ):
    (∑p:Fin (k+1)→I,prefixMass w a k p)=∑q,a k q := by
  unfold prefixMass
  have H:(∑p:Fin (k+1)→I,prefixCoeff w k p*a k (p (Fin.last k)))=
    ∑q:I,a k q*(∑p:Fin (k+1)→I,if p (Fin.last k)=q then prefixCoeff w k p else 0):=by
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [sum_eq_single (p (Fin.last k))]
    · simp [mul_comm]
    · intro b hb hne
      rw [if_neg (Ne.symm hne),mul_zero]
    · simp
  rw [H]
  simp_rw [prefixCoeff_column w hc,mul_one]

end
end R17
