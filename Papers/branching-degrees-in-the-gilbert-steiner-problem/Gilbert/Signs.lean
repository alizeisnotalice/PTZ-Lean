import Gilbert.EntropyReceiver
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace GS.Signs
def bit (b : Bool) : ℝ := if b then 1 else -1

/-- Explicit finite and unnormalized: the left side is a sum over *every*
binary sign vector, not a probabilistic assumption. -/
theorem linear_mgf {k : ℕ} (v : Fin k→ℝ) (t : ℝ) :
    (∑ σ : Fin k→Bool, Real.exp (t*∑ i,bit (σ i)*v i)) ≤
      (2:ℝ)^k*Real.exp (t^2*(∑ i,(v i)^2)/2) := by
  classical
  have L (σ : Fin k→Bool) : Real.exp (t*∑ i,bit (σ i)*v i) = ∏ i,Real.exp (t*bit (σ i)*v i) := by
    rw [Finset.mul_sum,Real.exp_sum]; apply Finset.prod_congr rfl; intro i _; congr 1; ring
  rw [Finset.sum_congr rfl (fun σ _ => L σ),←Fintype.prod_sum (fun (i : Fin k) (b : Bool) => Real.exp (t*bit b*v i))]
  have one (i:Fin k) : (∑ b : Bool,Real.exp (t*bit b*v i)) ≤ 2*Real.exp ((t*v i)^2/2) := by
    rw [Fintype.sum_bool]
    have := mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq (t*v i)) (by norm_num : (0:ℝ)≤2)
    rw [Real.cosh_eq] at this
    change Real.exp (t*(1:ℝ)*v i) + Real.exp (t*(-1:ℝ)*v i) ≤ _
    simp only [mul_one,mul_neg_one,neg_mul]; linarith
  apply (Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (fun i _ => one i)).trans
  apply le_of_eq
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,←Real.exp_sum]
  congr 2
  rw [←Finset.sum_div,Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro i _; ring

private theorem sq_form (t x : ℝ) : Real.exp (-(t^2))*Real.exp (x*t)=
    Real.exp (x^2/4)*Real.exp (-1*(t-x/2)^2) := by rw [←Real.exp_add,←Real.exp_add]; congr 1; ring

theorem kernel_integrable (x : ℝ) : Integrable (fun t : ℝ => Real.exp (-(t^2))*Real.exp (x*t)) := by
  simp_rw [sq_form]
  exact ((integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1)).comp_sub_right (x/2)).const_mul _

theorem kernel_integral (x : ℝ) :
    (∫ t : ℝ, Real.exp (-(t^2))*Real.exp (x*t)) = Real.exp (x^2/4)*Real.sqrt Real.pi := by
  simp_rw [sq_form]
  rw [integral_const_mul]
  have trans := integral_add_right_eq_self (μ:=volume) (fun z : ℝ => Real.exp (-1*z^2)) (-x/2)
  have val : (∫ t : ℝ, Real.exp (-1*(t-x/2)^2))=Real.sqrt Real.pi := by
    convert trans.trans (by simpa only [div_one] using integral_gaussian (1:ℝ)) using 1
    congr 1; funext t; congr 2; ring
  rw [val]

/-- Gaussian mixing converts a finite linear mgf estimate into a squared-norm
mgf estimate in one coordinate. No axiom about independence is assumed. -/
theorem square_mgf {ι : Type*} [Fintype ι] (X : ι→ℝ) (V c : ℝ) (C : 0<1-V*c^2/2)
    (lin : ∀ t:ℝ,(∑ i,Real.exp (t*X i))≤(Fintype.card ι:ℝ)*Real.exp (V*t^2/2)) :
    (∑ i,Real.exp ((c*X i)^2/4))≤ (Fintype.card ι:ℝ)/Real.sqrt (1-V*c^2/2) := by
  let a := 1-V*c^2/2
  let N : ℝ := Fintype.card ι
  have pos : 0<Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have zpos : 0<Real.sqrt a := Real.sqrt_pos.2 C
  have le (t : ℝ) : (∑ i,Real.exp (-(t^2))*Real.exp ((c*X i)*t)) ≤ N*Real.exp (-a*t^2) := by
    rw [←Finset.mul_sum]
    have x := mul_le_mul_of_nonneg_left (lin (c*t)) (Real.exp_pos (-(t^2))).le
    have E : Real.exp (-(t^2))*Real.exp (V*(c*t)^2/2)=Real.exp (-a*t^2) := by rw [←Real.exp_add]; congr 1; dsimp only [a]; ring
    calc
      _ = Real.exp (-(t^2))*(∑ i, Real.exp ((c*t)*X i)) := by congr 1; apply Finset.sum_congr rfl; intro i _; congr 1; ring
      _ ≤ _ := x
      _ = N*Real.exp (-a*t^2) := by rw [←E]; dsimp only [N]; ring
  have int := integral_mono (integrable_finset_sum _ (fun i _ => kernel_integrable (c*X i)))
    ((integrable_exp_neg_mul_sq C).const_mul N) le
  rw [integral_finset_sum _ (fun i _ => kernel_integrable (c*X i)),integral_const_mul,integral_gaussian,
    Finset.sum_congr rfl (fun i _ => kernel_integral (c*X i)),←Finset.sum_mul,Real.sqrt_div Real.pi_pos.le] at int
  apply (mul_le_mul_right pos).mp
  convert int using 1; dsimp only [N,a]; ring
end GS.Signs
