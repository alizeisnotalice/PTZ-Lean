import Mathlib
namespace R339.CSWZ
open scoped BigOperators Classical
open Set Finset
noncomputable section
set_option maxHeartbeats 4000000

/-- Genuine independent finite sampling MGF. The proof factors the
sum over all functions by the product-sum identity. Reused from our
verified finite sampling formalization (Gilbert--Steiner), with the
actual statements proved afresh here. -/
theorem finite_tail {J:Type*} [Fintype J] [DecidableEq J]
    (m:ℕ) (X:J→ℝ) (s Y M:ℝ) (hs:0≤s)
    (hM:∑ j,Real.exp (s*X j) ≤ (Fintype.card J:ℝ)*M) :
    ((Finset.univ.filter (fun ω:Fin m→J=>Y≤∑ i,X (ω i))).card:ℝ)≤
      (Fintype.card J:ℝ)^m*M^m*Real.exp (-s*Y) := by
  classical
  let B := Finset.univ.filter (fun ω:Fin m→J=>Y≤∑ i,X (ω i))
  have H : (B.card:ℝ)*Real.exp (s*Y) ≤ ∑ ω:Fin m→J,Real.exp (s*∑ i,X (ω i)) := by
    rw [←nsmul_eq_mul,←Finset.sum_const]
    apply (Finset.sum_le_sum (fun ω hω=>Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hω).2 hs))).trans
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) (fun _ _ _=>(Real.exp_pos _).le)
  have he (ω:Fin m→J) : Real.exp (s*∑ i,X (ω i))=∏ i,Real.exp (s*X (ω i)) := by rw [Finset.mul_sum,Real.exp_sum]
  simp_rw [he] at H
  rw [←Fintype.prod_sum (fun (_:Fin m) (j:J)=>Real.exp (s*X j)),Finset.prod_const,Finset.card_univ,Fintype.card_fin] at H
  have H' := H.trans (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _=>(Real.exp_pos _).le)) hM m)
  change (B.card:ℝ) ≤ _
  apply (mul_le_mul_right (Real.exp_pos (s*Y))).mp
  rw [mul_assoc,←Real.exp_add,show -s*Y+s*Y=0 by ring,Real.exp_zero,mul_one,←mul_pow]
  exact H'

lemma exp_chord_unit {x:ℝ}(hx:0≤x)(hx1:x≤1):Real.exp x≤1+(Real.exp 1-1)*x:=by
  have H:=convexOn_exp.2 (Set.mem_univ (1:ℝ)) (Set.mem_univ (0:ℝ)) hx (sub_nonneg.mpr hx1) (by ring: x+(1-x)=1)
  simp only [smul_eq_mul,mul_one,mul_zero,add_zero,Real.exp_zero] at H
  nlinarith
lemma finite_small_mean_mgf {J:Type*}[Fintype J][Nonempty J](X:J→ℝ){μ:ℝ}
    (hX:∀j,0≤X j∧X j≤1)(hμ:∑j,X j≤(Fintype.card J:ℝ)*μ):
    ∑j,Real.exp (X j)≤(Fintype.card J:ℝ)*Real.exp ((Real.exp 1-1)*μ):=by
  have hE:0≤Real.exp 1-1:=sub_nonneg.mpr (Real.one_le_exp (by norm_num))
  calc
    _≤∑j:J,(1+(Real.exp 1-1)*X j):=Finset.sum_le_sum fun j _=>exp_chord_unit (hX j).1 (hX j).2
    _=(Fintype.card J:ℝ)+(Real.exp 1-1)*(∑ j,X j):=by rw [Finset.sum_add_distrib,←Finset.mul_sum];simp
    _≤(Fintype.card J:ℝ)+(Real.exp 1-1)*((Fintype.card J:ℝ)*μ):=add_le_add_left (mul_le_mul_of_nonneg_left hμ hE) _
    _=(Fintype.card J:ℝ)*(1+(Real.exp 1-1)*μ):=by ring
    _≤_:=mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ((Real.exp 1-1)*μ)]) (Nat.cast_nonneg _)

/-- Exact finite multiplicative Chernoff tail for independent samples
of a [0,L]-valued variable with only an upper bound on its mean.
In contrast with additive Hoeffding, the expected count can be O(L)
while the threshold is much larger; this is the required union-bound
regime for Katz–Tao translations. -/
theorem finite_chernoff_small_mean {J:Type*}[Fintype J][DecidableEq J][Nonempty J]
    (m:ℕ)(X:J→ℝ){L μ Y:ℝ}(hL:0<L)(hX:∀j,0≤X j∧X j≤L)
    (hμ:∑j,X j≤(Fintype.card J:ℝ)*μ):
    ((Finset.univ.filter (fun ω:Fin m→J=>Y≤∑i,X (ω i))).card:ℝ)≤
      (Fintype.card J:ℝ)^m*Real.exp ((Real.exp 1-1)*(m:ℝ)*μ/L-Y/L):=by
  let Z:=fun j=>X j/L
  have hZ:∀j,0≤Z j∧Z j≤1:=fun j=>⟨div_nonneg (hX j).1 hL.le,(div_le_one hL).mpr (hX j).2⟩
  have hZM:∑j,Z j≤(Fintype.card J:ℝ)*(μ/L):=by
    unfold Z
    rw [←Finset.sum_div]
    have H:=div_le_div_of_nonneg_right hμ hL.le
    convert H using 1 <;> ring
  have H:=finite_tail m Z 1 (Y/L) (Real.exp ((Real.exp 1-1)*(μ/L))) (by norm_num) (by simpa using finite_small_mean_mgf Z hZ hZM)
  have he:∀ω:Fin m→J,(Y/L≤∑i,Z (ω i))↔Y≤∑i,X (ω i):=by
    intro ω
    unfold Z
    rw [←Finset.sum_div,div_le_div_iff_of_pos_right hL]
  simp_rw [he,←Real.exp_nat_mul,mul_assoc,←Real.exp_add] at H
  refine H.trans_eq ?_
  congr 2
  ring
end
end R339.CSWZ
