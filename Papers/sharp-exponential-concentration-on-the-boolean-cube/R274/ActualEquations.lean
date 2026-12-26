import R274.ActualPublicV2

namespace R274
open Finset
open scoped BigOperators
noncomputable section

/-- Literal normalized product minimizer (2), including the original objective
and all degree/normalization constraints. -/
theorem actual_equation_2 {n d:ℕ} (hd:d≤n):
    ∃ r:Fin d→ℕ, StrictMono r ∧ (∀ i,1≤r i ∧ r i≤n) ∧
      ∃ P:Polynomial ℝ, P.natDegree≤d ∧ P.eval 0=1 ∧
      (∀ Q:Polynomial ℝ,Q.natDegree≤d→Q.eval 0=1→L1Obj n P≤L1Obj n Q) ∧
      ∀ x:ℝ,P.eval x=∏ i:Fin d,(1-x/(r i:ℝ)):=by
  obtain ⟨r,hr,hrm,hmin⟩:=exists_minimizer_with_d_roots hd
  refine ⟨r,hr,hrm,polyOfRoots (rootSet r),(natDegree_polyOfRoots_le _).trans ?_,
    eval_polyOfRoots_zero _,hmin,?_⟩
  · rw [rootSet,Finset.card_image_of_injective _ hr.injective,Finset.card_univ,Fintype.card_fin]
  · intro x
    rw [eval_polyOfRoots,rootSet,Finset.prod_image (fun i hi j hj he=>hr.injective he)]

theorem actual_equation_4 {n k:ℕ} (hk:k≤n):
    w n k≤W n k ∧ W n k=((n+1:ℕ):ℝ)/((n+1-k:ℕ):ℝ)*w n k ∧
      W n k≤(n+1:ℝ)*w n k:=by
  refine ⟨w_le_W _ _,?_,W_le_mul_w hk⟩
  have h:=W_eq_ratio_mul_w hk
  have hden:0<((n+1-k:ℕ):ℝ):=by exact_mod_cast (show 0<n+1-k by omega)
  rw [div_mul_eq_mul_div,eq_div_iff hden.ne']
  simpa only [Nat.cast_add,Nat.cast_one] using h

lemma eval_roots_nonzero {S:Finset ℕ} (hS:∀ r∈S,0<r) {k:ℕ} (hk:k∉S):
    (polyOfRoots S).eval (k:ℝ)≠0:=by
  rw [eval_polyOfRoots,Finset.prod_ne_zero_iff]
  intro r hr he
  have hr0:0<(r:ℝ):=by exact_mod_cast hS r hr
  have H:(k:ℝ)/(r:ℝ)=1:=by linarith
  have heq:(k:ℝ)=(r:ℝ):=(div_eq_one_iff_eq hr0.ne').mp H
  have heq':k=r:=by exact_mod_cast heq
  exact hk (heq'.symm ▸ hr)

/-- Literal quotient in (3), with its nonvanishing denominator proved. -/
theorem actual_equation_3 {n d:ℕ} (hn:1≤n) {r:Fin d→ℕ}
    (hr:StrictMono r) (hrm:∀ i,1≤r i ∧ r i≤n)
    {k:ℕ} (hk:k≤n) (hnot:k∉rootSet r):
    |(polyOfRoots (oddRoots r)).eval (k:ℝ)/(polyOfRoots (evenRoots r)).eval (k:ℝ)|≤(n:ℝ)^4:=by
  have hpos:∀ j∈evenRoots r,0<j:=by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i,hi,rfl⟩
    exact (hrm i).1
  have hne:((polyOfRoots (evenRoots r)).eval (k:ℝ))≠0:=
    eval_roots_nonzero hpos (fun h=>hnot (evenRoots_subset_rootSet r h))
  rw [abs_div,div_le_iff₀ (abs_pos.mpr hne)]
  exact outside_root_bound hn hr hrm hk hnot

/-- Equation (5) as the exact quantitative quotient. -/
theorem actual_equation_5 {n d:ℕ} {r:Fin d→ℕ}
    (hr:StrictMono r) (hrm:∀ i,1≤r i ∧ r i≤n)
    {k:ℕ} (hk2:2≤k) (hkn:k+2≤n) (hm:k-1∈oddRoots r) (hp:k+1∈oddRoots r)
    (hnot:k∉oddRoots r):
    (((k:ℝ)+1)/((k:ℝ)-1))*((((n+1-k:ℕ):ℝ)+1)/(((n+1-k:ℕ):ℝ)-1))≤
      |(polyOfRoots (oddRoots r)).eval ((k-2:ℕ):ℝ)*(polyOfRoots (oddRoots r)).eval ((k+2:ℕ):ℝ)|/
        ((polyOfRoots (oddRoots r)).eval (k:ℝ))^2:=by
  have hpos:∀ j∈oddRoots r,0<j:=by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i,hi,rfl⟩
    exact (hrm i).1
  have hne:((polyOfRoots (oddRoots r)).eval (k:ℝ))≠0:=eval_roots_nonzero hpos hnot
  exact (le_div_iff₀ (sq_pos_of_ne_zero hne)).mpr (interior_P1_ratio_bound hr hrm hk2 hkn hm hp hnot)

def eq6Factor (n k:ℕ):ℝ:=
  ((k:ℝ)*((k:ℝ)+1)/(((k:ℝ)-1)*((k:ℝ)+2)))*
  (((n+1-k:ℕ):ℝ)*(((n+1-k:ℕ):ℝ)+1)/
    ((((n+1-k:ℕ):ℝ)-1)*(((n+1-k:ℕ):ℝ)+2)))

/-- The exact quantitative (6), not merely the resulting log-convexity. -/
theorem actual_equation_6 {n d:ℕ} {r:Fin d→ℕ}
    (hr:StrictMono r) (hrm:∀ i,1≤r i ∧ r i≤n)
    {k:ℕ} (hk2:2≤k) (hkn:k+2≤n) (hm:k-1∈oddRoots r) (hp:k+1∈oddRoots r)
    (hnot:k∉oddRoots r):
    1<eq6Factor n k ∧
    eq6Factor n k≤
      ((W n (k-2)*((polyOfRoots (oddRoots r)).eval ((k-2:ℕ):ℝ))^2)*
       (W n (k+2)*((polyOfRoots (oddRoots r)).eval ((k+2:ℕ):ℝ))^2))/
      (W n k*((polyOfRoots (oddRoots r)).eval (k:ℝ))^2)^2:=by
  let h:ℝ:=((n+1-k:ℕ):ℝ)
  let P:=polyOfRoots (oddRoots r)
  have hk:1<(k:ℝ):=by exact_mod_cast (show 1<k by omega)
  have hh:1<h:=by dsimp [h];exact_mod_cast (show 1<n+1-k by omega)
  let A:=((k:ℝ)*((k:ℝ)+1)/(((k:ℝ)-1)*((k:ℝ)+2)))
  let B:=h*(h+1)/((h-1)*(h+2))
  let C:=((k:ℝ)+1)/((k:ℝ)-1)*((h+1)/(h-1))
  let R:=((k:ℝ)*((k:ℝ)-1)*h*(h-1))/(((k:ℝ)+1)*((k:ℝ)+2)*(h+1)*(h+2))
  have hA:1<A:=by dsimp [A];rw [one_lt_div (mul_pos (sub_pos.mpr hk) (by linarith))];nlinarith
  have hB:1<B:=by dsimp [B];rw [one_lt_div (mul_pos (sub_pos.mpr hh) (by linarith))];nlinarith
  have hfactor:eq6Factor n k=A*B:=rfl
  have hAB:1<A*B:=by nlinarith
  refine ⟨hfactor.symm ▸ hAB,?_⟩
  have hpos:∀ j∈oddRoots r,0<j:=by
    intro j hj
    rcases Finset.mem_image.mp hj with ⟨i,hi,rfl⟩
    exact (hrm i).1
  have hne:P.eval (k:ℝ)≠0:=eval_roots_nonzero hpos hnot
  have hden:0<(W n k*P.eval (k:ℝ)^2)^2:=sq_pos_of_ne_zero
    (mul_ne_zero (W_pos (by omega)).ne' (pow_ne_zero _ hne))
  apply (le_div_iff₀ hden).mpr
  have hC:0≤C:=by
    dsimp [C]
    exact mul_nonneg (div_nonneg (by linarith) (sub_nonneg.mpr hk.le)) (div_nonneg (by linarith) (sub_nonneg.mpr hh.le))
  have H:C*P.eval (k:ℝ)^2≤|P.eval ((k-2:ℕ):ℝ)*P.eval ((k+2:ℕ):ℝ)|:=
    interior_P1_ratio_bound hr hrm hk2 hkn hm hp hnot
  have Hsq:(C*P.eval (k:ℝ)^2)^2≤P.eval ((k-2:ℕ):ℝ)^2*P.eval ((k+2:ℕ):ℝ)^2:=by
    have hs:=pow_le_pow_left₀ (mul_nonneg hC (sq_nonneg _)) H 2
    rw [sq_abs] at hs
    simpa only [mul_pow] using hs
  have hR:W n (k-2)*W n (k+2)=(W n k)^2*R:=by
    dsimp [R]
    rw [mul_div_assoc',eq_div_iff (by positivity)]
    exact W_ratio_identity hk2 hkn
  have hcoef:R*C^2=A*B:=by
    dsimp [R,C,A,B]
    field_simp [show (k:ℝ)-1≠0 by linarith,show h-1≠0 by linarith]
    <;> ring
  calc
    eq6Factor n k*(W n k*P.eval (k:ℝ)^2)^2
        =(W n k)^2*R*(C*P.eval (k:ℝ)^2)^2:=by rw [hfactor,←hcoef];ring
    _=W n (k-2)*W n (k+2)*(C*P.eval (k:ℝ)^2)^2:=by rw [←hR]
    _≤W n (k-2)*W n (k+2)*(P.eval ((k-2:ℕ):ℝ)^2*P.eval ((k+2:ℕ):ℝ)^2):=
      mul_le_mul_of_nonneg_left Hsq (mul_nonneg (W_pos (by omega)).le (W_pos (by omega)).le)
    _=(W n (k-2)*P.eval ((k-2:ℕ):ℝ)^2)*(W n (k+2)*P.eval ((k+2:ℕ):ℝ)^2):=by ring

/-- Actual terminal matched-pair product (8), with L=n−q. -/
theorem actual_equation_8 {n q:ℕ} (hq:q≤n):
    ∏ j∈Finset.range (q/2),(1+((n-q:ℕ):ℝ)/((2*j+1:ℕ):ℝ))^2 ≤
      ((q:ℝ)+1)*(Nat.choose n q:ℝ):=by
  simpa only [Nat.add_sub_of_le hq] using prod_odd_sq_le_choose (n-q) q

/-- Direct original PS counting statement at every fixed delta, with a
uniform explicit logarithmic error, for signed or complex polynomials. -/
theorem actual_PS_fixed_delta {n d:ℕ} (hn:1≤n) {δ:ℝ} (hδ:δ∈Set.Icc 0 1)
    (hd:(d:ℝ)≤δ*(n:ℝ)) (f:(Fin n→Bool)→ℂ) (hf:HasDegreeLe n d f):
    ‖f‖≤Real.exp (-(n:ℝ)*(Real.log 2-binEntropy (δ/2))+20*Real.log ((n:ℝ)+2))*∑ x,‖f x‖:=by
  have hn0:0<(n:ℝ):=by exact_mod_cast hn
  have hdR:(d:ℝ)≤(n:ℝ):=hd.trans (by simpa using mul_le_mul_of_nonneg_right hδ.2 hn0.le)
  have hdN:d≤n:=by exact_mod_cast hdR
  have hx:(d:ℝ)/(2*n)≤δ/2:=(div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have h0:0≤(d:ℝ)/(2*n):=by positivity
  have h1:δ/2≤1/2:=by linarith [hδ.2]
  have hE:=binEntropy_mono_on_Icc_half (show (d:ℝ)/(2*n)∈Set.Icc 0 (1/2) from ⟨h0,hx.trans h1⟩)
    (show δ/2∈Set.Icc 0 (1/2) from ⟨by linarith [hδ.1],h1⟩) hx
  refine (actual_uniform_counting_bound hn hdN f hf).trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _=>norm_nonneg _))
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left hE hn0.le]

/-- The exact same optimal constant using arbitrary multivariate
complex polynomials of total degree ≤d and nonzero restriction. -/
theorem actualN_eq_mvPolynomialSup (n d:ℕ):
    actualN n d=sSup {a:ℝ|∃ P:MvPolynomial (Fin n) ℂ, P.totalDegree≤d ∧
      (fun x=>MvPolynomial.eval (bitC x) P)≠0 ∧
      a=‖fun x=>MvPolynomial.eval (bitC x) P‖/cubeL1 (fun x=>MvPolynomial.eval (bitC x) P)}:=by
  unfold actualN
  congr 1
  ext a
  constructor
  · rintro ⟨f,hf,hf0,rfl⟩
    obtain ⟨P,hP,he⟩:=(degree_iff_polynomial_restriction f).mp hf
    have he':f=(fun x=>MvPolynomial.eval (bitC x) P):=funext he
    subst f
    exact ⟨P,hP,hf0,rfl⟩
  · rintro ⟨P,hP,hP0,rfl⟩
    exact ⟨_,polynomial_restriction_degree P hP,hP0,rfl⟩

end
end R274
