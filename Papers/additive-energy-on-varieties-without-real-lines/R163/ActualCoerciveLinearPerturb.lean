import R163.ActualCriticalIncidence

/-! Uniformly small linear perturbations of the true polynomial coercive
objective. Its positive components never leave the cut complement. -/
namespace R163.Actual
open Set MvPolynomial Filter
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000

theorem actual_coercivePoly_degree {n:ℕ} (P:MvPolynomial (Fin n) ℝ) (δ:ℝ):
    (coercivePoly P δ).totalDegree≤2*P.totalDegree+2:=by
  unfold coercivePoly
  apply (totalDegree_sub _ _).trans
  apply max_le
  · exact (totalDegree_pow P 2).trans (by omega)
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    apply (totalDegree_add _ _).trans
    apply max_le
    · simp
    · apply totalDegree_finsetSum_le
      intro i hi
      rw [totalDegree_X_pow]

theorem abs_le_one_add_evenpow (x:ℝ) (d:ℕ):|x|≤1+x^(2*d+2):=by
  have he:|x|^(2*d+2)=x^(2*d+2):=by
    rw [show 2*d+2=(d+1)*2 by ring,pow_mul,pow_mul,←abs_pow,sq_abs]
  rw [←he]
  by_cases H:|x|≤1
  · exact H.trans (by linarith [pow_nonneg (abs_nonneg x) (2*d+2)])
  · have hh:|x|≤|x|^(2*d+2):=by
      simpa only [pow_one] using pow_le_pow_right₀ (show 1≤|x| by linarith) (show 1≤2*d+2 by omega)
    linarith

theorem linearPerturb_eval_abs_le {n:ℕ} (a x:RealCoords n) (d:ℕ):
    |MvPolynomial.eval x (linearPerturb a)|≤(n:ℝ)*‖a‖*(1+∑ i:Fin n,x i^(2*d+2)):=by
  rw [linearPerturb_eval]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hsum:∀ i:Fin n,|a i*x i|≤‖a‖*(1+∑ j:Fin n,x j^(2*d+2)):=by
    intro i
    rw [abs_mul]
    have ha:|a i|≤‖a‖:=by simpa only [Real.norm_eq_abs] using norm_le_pi_norm a i
    have hxi:x i^(2*d+2)≤∑ j:Fin n,x j^(2*d+2):=Finset.single_le_sum (f:=fun j:Fin n=>x j^(2*d+2)) (fun j _=>by
      change 0≤x j^(2*d+2)
      rw [show 2*d+2=(d+1)*2 by ring,pow_mul]
      exact sq_nonneg _) (Finset.mem_univ i)
    exact mul_le_mul ha ((abs_le_one_add_evenpow (x i) d).trans (add_le_add_left hxi 1)) (abs_nonneg _) (norm_nonneg _)
  calc
    _≤∑ i:Fin n,‖a‖*(1+∑ j:Fin n,x j^(2*d+2)):=Finset.sum_le_sum (fun i _=>hsum i)
    _=_:=by simp [mul_assoc]

theorem actual_coercive_linear_sandwich {n:ℕ} (P:MvPolynomial (Fin (n+1)) ℝ)
    (δ:ℝ) (hδ:0<δ) (a:RealCoords (n+1)) (ha:‖a‖<δ/(2*(n+1:ℝ)))
    (x:RealCoords (n+1)):
    MvPolynomial.eval x (coercivePoly P (2*δ))≤
        MvPolynomial.eval x (coercivePoly P δ+linearPerturb a) ∧ 
      MvPolynomial.eval x (coercivePoly P δ+linearPerturb a)≤
        MvPolynomial.eval x (coercivePoly P (δ/2)):=by
  have hA:0≤1+∑ i:Fin (n+1),x i^(2*P.totalDegree+2):=by linarith [even_sum_nonneg x P.totalDegree]
  have hn:0<(2*(n+1:ℝ)):=by positivity
  have ha':(n+1:ℝ)*‖a‖≤δ/2:=by
    have H:‖a‖*(2*(n+1:ℝ))<δ:=(lt_div_iff₀ hn).mp ha
    linarith
  have H:|MvPolynomial.eval x (linearPerturb a)|≤δ/2*(1+∑ i:Fin (n+1),x i^(2*P.totalDegree+2)):=
    (linearPerturb_eval_abs_le a x P.totalDegree).trans (by
      push_cast
      exact mul_le_mul_of_nonneg_right ha' hA)
  have h1:=le_trans (le_abs_self _) H
  have h2:=le_trans (neg_le_abs _) H
  simp only [coercivePoly_eval,map_add]
  constructor <;> linarith [mul_nonneg hδ.le hA]

theorem actual_coercive_positive_at_finite {n:ℕ} {T:Type*} [Fintype T] [Nonempty T]
    (P:MvPolynomial (Fin (n+1)) ℝ) (x:T → RealCoords (n+1))
    (hx:∀ i,x i∈polynomialComplement P):
    ∃ δ:ℝ,0<δ ∧ ∀ i,0<MvPolynomial.eval (x i) (coercivePoly P (2*δ)):=by
  classical
  let A (z:RealCoords (n+1)):=1+∑ j:Fin (n+1),z j^(2*P.totalDegree+2)
  have hA:∀ z,0<A z:=fun z=>by dsimp [A];linarith [even_sum_nonneg z P.totalDegree]
  let r:T → ℝ:=fun i=>(MvPolynomial.eval (x i) P)^2/A (x i)
  have hr:∀ i,0<r i:=fun i=>div_pos (sq_pos_of_ne_zero (hx i)) (hA _)
  obtain ⟨i0,hi0,hmin⟩:=Finset.exists_min_image (Finset.univ:Finset T) r Finset.univ_nonempty
  let δ:=r i0/4
  have hδ:0<δ:=div_pos (hr i0) (by norm_num)
  refine ⟨δ,hδ,fun i=>?_⟩
  rw [coercivePoly_eval]
  have hh:2*δ<r i:=lt_of_lt_of_le (by dsimp [δ];linarith [hr i0]) (hmin i (Finset.mem_univ _))
  exact sub_pos.mpr ((lt_div_iff₀ (hA _)).mp hh)

end
end R163.Actual
