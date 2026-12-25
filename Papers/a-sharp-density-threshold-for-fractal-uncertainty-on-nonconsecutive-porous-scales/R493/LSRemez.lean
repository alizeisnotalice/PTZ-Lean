import R493.LSNodes
import R493.LSProduct
open Set MeasureTheory Finset Polynomial
open scoped BigOperators
noncomputable section
namespace R493.LS
set_option maxHeartbeats 2000000

theorem within_distance {a b x y : ℝ} (hx:x∈Icc a b) (hy:y∈Icc a b) :
    |x-y|≤b-a := abs_le.mpr ⟨by linarith [hx.1,hx.2,hy.1,hy.2],by linarith [hx.1,hx.2,hy.1,hy.2]⟩

theorem poly_bound {n : ℕ} {u : Fin (n+1)→ℝ} {a b h M : ℝ}
    (hab:a≤b) (hh:0<h) (hM:0≤M) (hmono:StrictMono u)
    (hInt:∀ i,u i∈Icc a b)
    (hsep:∀ i j:Fin (n+1),h*|(j.val:ℝ)-(i.val:ℝ)|≤|u j-u i|)
    (P:Polynomial ℂ) (hP:P.natDegree≤n) (hv:∀ i, ‖P.eval (u i:ℂ)‖≤M)
    (x:ℝ) (hx:x∈Icc a b) :
    ‖P.eval (x:ℂ)‖ ≤ ((n+1:ℕ):ℝ)*( (2*(b-a)/h)^n / (n.factorial:ℝ))*M := by
  classical
  have hba : 0 ≤ b-a := sub_nonneg.mpr hab
  let v : Fin (n+1)→ℂ := fun i=>(u i:ℂ)
  have hinj : Function.Injective v := fun i j h=> hmono.injective (Complex.ofReal_injective h)
  have hdeg : P.degree < ↑((univ : Finset (Fin (n+1))).card) := by
    have h0 : P.degree≤(P.natDegree:WithBot ℕ) := P.degree_le_natDegree
    simp only [Finset.card_univ,Fintype.card_fin]
    exact h0.trans_lt (by exact_mod_cast (Nat.lt_succ_of_le hP))
  have hEq := Lagrange.eq_interpolate (v:=v) (s:=univ) hinj.injOn hdeg
  have hbd (i:Fin (n+1)) : ‖(Lagrange.basis univ v i).eval (x:ℂ)‖ ≤ (2*(b-a)/h)^n/(n.factorial:ℝ) := by
    let U := (univ:Finset (Fin (n+1))).erase i
    have hU : U.card=n := by simp [U]
    let A : ℝ := (i.val.factorial:ℝ)*((n-i.val).factorial:ℝ)
    have hA : 0 < A := by dsimp[A]; positivity
    have hden : h^n*A≤∏ j ∈ U, |u i-u j| := by
      calc
        _ = ∏ j ∈ U, h*|(j.val:ℝ)-(i.val:ℝ)| := by
          rw [Finset.prod_mul_distrib,Finset.prod_const,hU]
          congr 1
          dsimp [A,U]
          simpa using (index_abs_prod i).symm
        _ ≤ _ := by
          apply prod_le_prod (fun _ _=>by positivity)
          intro j hj
          rw [abs_sub_comm (u i) (u j)]
          exact hsep i j
    have hnum : ∏ j ∈ U,|x-u j|≤(b-a)^n := by
      calc
        _ ≤ ∏ _ ∈ U,(b-a) := prod_le_prod (fun _ _=>abs_nonneg _) (fun j _=>within_distance hx (hInt j))
        _ = _ := by rw [Finset.prod_const,hU]
    have hval : ‖(Lagrange.basis univ v i).eval (x:ℂ)‖ =
      (∏ j ∈ U,|x-u j|)/(∏ j ∈ U,|u i-u j|) := by
      simp only [Lagrange.basis,Polynomial.eval_prod,norm_prod,Lagrange.basisDivisor,
        eval_mul,eval_C,eval_sub,eval_X,norm_mul,norm_inv,v,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
      rw [Finset.prod_mul_distrib,Finset.prod_inv_distrib,div_eq_mul_inv,mul_comm]
    rw [hval]
    calc
      _ ≤ (b-a)^n/(h^n*A) := div_le_div_of_nonneg_right hnum (lt_of_lt_of_le (by positivity) hden).le
        |>.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
      _ = ((b-a)/h)^n/A := by rw [div_pow]; field_simp
      _ ≤ (2*(b-a)/h)^n/(n.factorial:ℝ) := by
        rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,div_le_iff₀ hA]
        rw [show 2*(b-a)/h=2*((b-a)/h) by ring,mul_pow]
        have ht := mul_le_mul_of_nonneg_left (factorial_binomial_bound (show i.val ≤ n by omega))
          (show 0≤((b-a)/h)^n by positivity)
        dsimp[A]
        nlinarith only [ht]
  conv_lhs => rw [hEq,Lagrange.interpolate_apply,Polynomial.eval_finset_sum]
  simp_rw [Polynomial.eval_mul,Polynomial.eval_C]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i : Fin (n+1), M*((2*(b-a)/h)^n/(n.factorial:ℝ)) := by
      apply Finset.sum_le_sum; intro i _
      rw [norm_mul]
      exact mul_le_mul (hv i) (hbd i) (norm_nonneg _) hM
    _ = _ := by simp [Finset.sum_const,nsmul_eq_mul]; ring
end R493.LS
