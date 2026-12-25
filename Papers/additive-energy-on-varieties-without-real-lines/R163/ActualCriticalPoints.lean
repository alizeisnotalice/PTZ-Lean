import R163.ActualComponentEquationBound
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.MvPolynomial

namespace R163.Actual
open Set MvPolynomial Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

theorem pderiv_totalDegree_le {K:Type*} [Field K] {n:ℕ}
    (P:MvPolynomial (Fin n) K) (i:Fin n) :
    (pderiv i P).totalDegree≤P.totalDegree := by
  conv_lhs => rw [←P.support_sum_monomial_coeff, map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [pderiv_monomial]
  apply (totalDegree_monomial_le _ _).trans
  have h:=le_totalDegree hm
  -- The sum of the truncated exponents is no greater than the old sum.
  have hm' : (m - (Finsupp.single i 1 : Fin n →₀ ℕ)).sum (fun _ e => e) ≤ m.sum (fun _ e => e) := by
    rw [Finsupp.sum_fintype _ _ (fun _=>rfl),Finsupp.sum_fintype _ _ (fun _=>rfl)]
    exact Finset.sum_le_sum (fun j _=>by change m j - (Finsupp.single i 1 : Fin n →₀ ℕ) j ≤ m j; exact Nat.sub_le _ _)
  exact hm'.trans h

theorem eval_line_derivative {n:ℕ} (P:MvPolynomial (Fin n) ℝ) (x:RealCoords n) (i:Fin n) :
    HasDerivAt (fun t:ℝ=>MvPolynomial.eval (x+t • (Pi.single i (1:ℝ):RealCoords n)) P)
      (MvPolynomial.eval x (pderiv i P)) 0 := by
  classical
  induction P using MvPolynomial.induction_on with
  | C c => simpa using (hasDerivAt_const (x:=0) c)
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p j hp =>
    have hcoord : HasDerivAt (fun t:ℝ=>(x+t • (Pi.single i (1:ℝ):RealCoords n)) j) ((Pi.single i (1:ℝ):RealCoords n) j) 0 := by
      simpa only [Pi.add_apply, Pi.smul_apply,smul_eq_mul,one_mul] using
        (hasDerivAt_id (0:ℝ)).mul_const ((Pi.single i (1:ℝ):RealCoords n) j) |>.const_add (x j)
    convert hp.mul hcoord using 1
    · ext t
      simp
    · simp only [pderiv_mul,pderiv_X,map_add,map_mul,MvPolynomial.eval_X,zero_smul,add_zero]
      have h: MvPolynomial.eval x (Pi.single (M:=fun _=>MvPolynomial (Fin n) ℝ) i 1 j)=(Pi.single i (1:ℝ):RealCoords n) j := by
        by_cases hij:j=i <;> simp [Pi.single_apply,hij,eq_comm]
      rw [h]

theorem localMax_P_partial_zero {n:ℕ} (P:MvPolynomial (Fin n) ℝ) (x:RealCoords n)
    (h:IsLocalMax (fun y=>MvPolynomial.eval y P) x) (i:Fin n) : MvPolynomial.eval x (pderiv i P)=0 := by
  apply IsLocalMax.hasDerivAt_eq_zero _ (eval_line_derivative P x i)
  have hc:Continuous (fun t:ℝ=>x+t • (Pi.single i (1:ℝ):RealCoords n)):=continuous_const.add (continuous_id.smul continuous_const)
  have ht: (fun t:ℝ=>x+t • (Pi.single i (1:ℝ):RealCoords n)) 0=x:=by simp
  have hc' : Tendsto (fun t:ℝ=>x+t • (Pi.single i (1:ℝ):RealCoords n)) (𝓝 0) (𝓝 x) := by
    have hct:=hc.continuousAt (x:=0)
    change Tendsto _ (𝓝 (0:ℝ)) (𝓝 ((fun t:ℝ=>x+t • (Pi.single i (1:ℝ):RealCoords n)) 0)) at hct
    rw [ht] at hct
    exact hct
  have h' := hc'.eventually h
  change ∀ᶠ t in 𝓝 (0:ℝ), MvPolynomial.eval (x+t • (Pi.single i (1:ℝ):RealCoords n)) P ≤ MvPolynomial.eval (x+0 • (Pi.single i (1:ℝ):RealCoords n)) P
  simpa only [zero_smul,add_zero] using h'

theorem eval_growth {n:ℕ} (P:MvPolynomial (Fin n) ℝ) (x:RealCoords n) :
    |MvPolynomial.eval x P|≤(∑ m∈P.support,|MvPolynomial.coeff m P|) * max 1 ‖x‖ ^ P.totalDegree := by
  conv_lhs => rw [←P.support_sum_monomial_coeff,map_sum]
  rw [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro m hm
  rw [MvPolynomial.eval_monomial,abs_mul, Finsupp.prod_fintype]
  rw [Finset.abs_prod]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  calc
    _ ≤ ∏ j:Fin n,max 1 ‖x‖ ^ m j := by
      apply Finset.prod_le_prod (fun _ _=>abs_nonneg _)
      intro j _
      rw [abs_pow]
      have hh : |x j| ≤ max 1 ‖x‖ := by
        simpa only [Real.norm_eq_abs] using ((norm_le_pi_norm x j).trans (le_max_right (1:ℝ) ‖x‖))
      exact pow_le_pow_left₀ (abs_nonneg _) hh _
    _ = max 1 ‖x‖ ^ (∑ j:Fin n,m j) := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := by
      apply pow_le_pow_right₀ (le_max_left _ _)
      have he : m.sum (fun _ e=>e)=∑ j:Fin n,m j:=Finsupp.sum_fintype _ _ (fun _=>rfl)
      rw [←he]
      exact le_totalDegree hm
  exact fun _=>pow_zero _

end
end R163.Actual
