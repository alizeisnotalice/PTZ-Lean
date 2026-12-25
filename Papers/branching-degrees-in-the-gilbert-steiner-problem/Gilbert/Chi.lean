import Gilbert.Signs
noncomputable section
open scoped BigOperators
namespace GS.Signs
/-- Gaussian comparison plus a counting argument over q independent rows.
We use the finite sample space J^q itself, with no external probability oracle. -/
theorem square_tail {J : Type*} [Fintype J] [DecidableEq J] (q : ℕ) (X : J → ℝ) (V c Y : ℝ)
    (a0 : 0<1-V*c^2/2)
    (mgf : ∀ t:ℝ,(∑ i,Real.exp (t*X i))≤(Fintype.card J:ℝ)*Real.exp (V*t^2/2)) :
    ((Finset.univ.filter (fun j : Fin q→J => Y ≤ ∑ i,(X (j i))^2)).card:ℝ)*
      Real.exp (c^2*Y/4) ≤ ((Fintype.card J:ℝ)/Real.sqrt (1-V*c^2/2))^q := by
  classical
  let f (j : Fin q→J) := Real.exp (c^2*(∑ i,(X (j i))^2)/4)
  let B := Finset.univ.filter (fun j : Fin q→J => Y ≤ ∑ i,(X (j i))^2)
  have pt (j : Fin q→J) (hj : j∈B) : Real.exp (c^2*Y/4) ≤ f j := by
    apply Real.exp_le_exp.mpr
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hj).2 (sq_nonneg c)) (by norm_num)
  change (B.card:ℝ)*_ ≤ _
  rw [←nsmul_eq_mul,←Finset.sum_const]
  apply (Finset.sum_le_sum pt).trans
  apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun j _ _ => (Real.exp_pos _).le)).trans
  have form (j : Fin q→J) : f j=∏ i,Real.exp ((c*X (j i))^2/4) := by
    dsimp only [f]
    rw [←Real.exp_sum]; congr 1
    rw [Finset.mul_sum,Finset.sum_div]; apply Finset.sum_congr rfl; intro i _; ring
  rw [Finset.sum_congr rfl (fun j _ => form j),←Fintype.prod_sum (fun (_ : Fin q) (j : J) => Real.exp ((c*X j)^2/4)),
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le)) (square_mgf X V c a0 mgf) _

/-- Exact chi-square Chernoff factor for q finite independent subgaussians. -/
theorem chi {J : Type*} [Fintype J] [DecidableEq J] (q : ℕ) (X : J → ℝ) {V ell : ℝ}
    (V0 : 0<V) (ell1 : 1≤ell) (mgf : ∀ t:ℝ,(∑ i,Real.exp (t*X i))≤(Fintype.card J:ℝ)*Real.exp (V*t^2/2)) :
    ((Finset.univ.filter (fun j : Fin q→J => (q:ℝ)*V*ell ≤ ∑ i,(X (j i))^2)).card:ℝ) ≤
      (Fintype.card J:ℝ)^q * Real.exp (-(q:ℝ)*(ell-1-Real.log ell)/2) := by
  classical
  let c := Real.sqrt (2*(1-1/ell)/V)
  have lp : 0<ell := by linarith
  have Q : 0≤1-1/ell := sub_nonneg.mpr ((div_le_one lp).mpr ell1)
  have cs : c^2=2*(1-1/ell)/V := Real.sq_sqrt (by positivity)
  have a : 1-V*c^2/2=1/ell := by rw [cs]; field_simp [V0.ne',lp.ne']; ring
  have ct : c^2*((q:ℝ)*V*ell)/4=(q:ℝ)*(ell-1)/2 := by rw [cs]; field_simp [V0.ne',lp.ne']; ring
  have T := square_tail q X V c ((q:ℝ)*V*ell) (by rw [a]; positivity) mgf
  rw [a,ct,Real.sqrt_div (by norm_num : (0:ℝ)≤1),Real.sqrt_one,div_div_eq_mul_div,div_one,mul_pow] at T
  have sq : (Real.sqrt ell)^q = Real.exp ((q:ℝ)*(Real.log ell/2)) := by
    rw [Real.exp_nat_mul,←Real.log_sqrt lp.le,Real.exp_log (Real.sqrt_pos.mpr lp)]
  rw [sq] at T
  apply (mul_le_mul_right (Real.exp_pos ((q:ℝ)*(ell-1)/2))).mp
  apply T.trans
  apply le_of_eq
  rw [mul_assoc,←Real.exp_add]
  congr 2; ring

/-- Every matrix entry is a fair sign; the signed combination v is deterministic.
Taking coefficients in {−1,0,1} makes V precisely the number of selected coordinates. -/
theorem sign_matrix_chi (k q : ℕ) (v : Fin k→ℝ) (ell : ℝ) (L : 1≤ell)
    (pos : 0<∑ i,(v i)^2) :
    ((Finset.univ.filter (fun A : Fin q→Fin k→Bool =>
      (q:ℝ)*(∑ i,(v i)^2)*ell ≤ ∑ j,(∑ i,bit (A j i)*v i)^2)).card:ℝ) ≤
      ((2:ℝ)^k)^q*Real.exp (-(q:ℝ)*(ell-1-Real.log ell)/2) := by
  classical
  have D : (Fintype.card (Fin k→Bool):ℝ)=(2:ℝ)^k := by simp
  apply (chi q (fun σ : Fin k→Bool => ∑ i,bit (σ i)*v i) pos L (fun t => by
    rw [D,mul_comm (∑ i,(v i)^2)]; exact linear_mgf v t)).trans_eq
  rw [D]
end GS.Signs
