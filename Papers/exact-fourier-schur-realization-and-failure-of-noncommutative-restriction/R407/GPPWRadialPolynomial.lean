import R407.GPPWRadialCore
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
namespace R407
open scoped BigOperators InnerProductSpace
open Polynomial
noncomputable section

/-- Monic polynomial recurrence for the actual radial words. -/
def gppwQ : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | 2 => X^2-4
  | n+3 => X*gppwQ (n+2)-3*gppwQ (n+1)

lemma gppwQ_recurrence (n:ℕ) :
    X*gppwQ (n+1)=gppwQ (n+2)+(if n=0 then 4 else 3)*gppwQ n := by
  cases n with
  | zero => simp [gppwQ]; ring
  | succ n =>
    change X*gppwQ (n+2)=X*gppwQ (n+2)-3*gppwQ (n+1)+3*gppwQ (n+1)
    ring

lemma gppwQ_mul_X_span (n:ℕ) :
    X*gppwQ n ∈ Submodule.span ℝ (Set.range gppwQ) := by
  let S := Submodule.span ℝ (Set.range gppwQ)
  have hQ (k:ℕ):gppwQ k ∈ S := Submodule.subset_span ⟨k,rfl⟩
  cases n with
  | zero => simpa [gppwQ] using hQ 1
  | succ n =>
    rw [gppwQ_recurrence]
    apply S.add_mem (hQ (n+2))
    have h : (if n=0 then 4 else 3 : ℝ[X]) = C (if n=0 then 4 else 3 : ℝ) := by
      split_ifs <;> symm <;> exact map_ofNat _ _
    rw [h,← Polynomial.smul_eq_C_mul]
    exact S.smul_mem _ (hQ n)

lemma gppwQ_span : Submodule.span ℝ (Set.range gppwQ) = ⊤ := by
  let S := Submodule.span ℝ (Set.range gppwQ)
  have hmul (p:ℝ[X]) (hp:p∈S) : X*p∈S := by
    apply Submodule.span_induction (p:=fun a _=> X*a∈S) ?_ ?_ ?_ ?_ hp
    · rintro a ⟨n,rfl⟩
      exact gppwQ_mul_X_span n
    · simp
    · intro a b ha hb hA hB
      rw [mul_add]
      exact S.add_mem hA hB
    · intro c a ha hA
      rw [mul_smul_comm]
      exact S.smul_mem c hA
  have hpw (n:ℕ): (X:ℝ[X])^n∈S := by
    induction n with
    | zero => exact Submodule.subset_span ⟨0,by simp [gppwQ]⟩
    | succ n ih => rw [pow_succ']; exact hmul _ ih
  apply top_unique
  intro p hp
  clear hp
  induction p using Polynomial.induction_on' with
  | add a b ha hb => exact S.add_mem ha hb
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,← Polynomial.smul_eq_C_mul]
    exact S.smul_mem c (hpw n)

lemma gppwQ_aeval (n:ℕ) : (aeval gppwAdjacency) (gppwQ n) = gppwRadialOp n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [gppwQ,gppwRadial_zero]
    | succ n =>
      cases n with
      | zero => simp [gppwQ,gppwRadial_one]
      | succ n =>
        have h := gppw_radial_recurrence n
        have h1 := ih (n+1) (by omega)
        have h0 := ih n (by omega)
        rw [show gppwQ (n+2)=X*gppwQ (n+1)-(if n=0 then (4:ℝ[X]) else 3)*gppwQ n by
          rw [gppwQ_recurrence]; abel]
        rw [map_sub,map_mul,aeval_X,h1,map_mul,h0]
        have hcast : (aeval gppwAdjacency) (if n=0 then (4:ℝ[X]) else 3) =
          (if n=0 then (4:ℕ) else 3) • (1:GPPWOp) := by
          split_ifs <;> simp [nsmul_eq_mul,map_ofNat]
        rw [hcast,smul_mul_assoc,one_mul, h]
        abel

#print axioms gppwQ_span
#print axioms gppwQ_aeval
end
end R407
