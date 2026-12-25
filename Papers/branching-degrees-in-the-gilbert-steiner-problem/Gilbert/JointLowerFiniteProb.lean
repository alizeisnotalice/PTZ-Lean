import Gilbert.Signs
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
open scoped BigOperators
noncomputable section
namespace GS.JointLower
set_option maxHeartbeats 1600000

/-- Elementary moment-to-count tail bound for independent finite samples. -/
theorem finite_tail {J:Type*} [Fintype J] [DecidableEq J]
    (m:ℕ) (X:J→ℝ) (s Y M:ℝ) (hs:0 ≤ s)
    (hM:∑ j,Real.exp (s*X j) ≤ (Fintype.card J:ℝ)*M) :
    ((Finset.univ.filter (fun ω:Fin m→J=>Y ≤ ∑ i,X (ω i))).card:ℝ) ≤
      (Fintype.card J:ℝ)^m*M^m*Real.exp (-s*Y) := by
  classical
  let B := Finset.univ.filter (fun ω:Fin m→J=>Y ≤ ∑ i,X (ω i))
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

/-- Centered bounded variables have a subgaussian MGF on an arbitrary finite
uniform population: proof by the chord between ±R rather than any
assumption about the law. -/
theorem bounded_mgf {J:Type*} [Fintype J] (X:J→ℝ) (R:ℝ)
    (hR:0<R) (hX:∀ i,|X i| ≤ R) (hμ:∑ i,X i=0) (s:ℝ) :
    ∑ i, Real.exp (s*X i) ≤ (Fintype.card J:ℝ)*Real.exp (s^2*R^2/2) := by
  let a (i:J) := (1+X i/R)/2
  let b (i:J) := (1-X i/R)/2
  have ha (i:J) : 0 ≤ a i := by
    dsimp[a];have H := (le_div_iff₀ hR).mpr (show (-1:ℝ)*R ≤ X i by linarith [(abs_le.mp (hX i)).1]);linarith
  have hb (i:J) : 0 ≤ b i := by
    dsimp[b];have H := (div_le_iff₀ hR).mpr (show X i ≤ (1:ℝ)*R by linarith [(abs_le.mp (hX i)).2]);linarith
  have hab (i:J) : a i+b i=1 := by dsimp[a,b];ring
  have hp (i:J) : Real.exp (s*X i) ≤ a i*Real.exp (s*R)+b i*Real.exp (-s*R) := by
    have H := convexOn_exp.2 (Set.mem_univ (s*R)) (Set.mem_univ (-s*R)) (ha i) (hb i) (hab i)
    simp only [smul_eq_mul] at H
    rw [show a i*(s*R)+b i*(-s*R)=s*X i by dsimp[a,b];field_simp [hR.ne'];ring] at H
    exact H
  have hA : ∑ i,a i=(Fintype.card J:ℝ)/2 := by
    dsimp[a];rw [←Finset.sum_div,Finset.sum_add_distrib,←Finset.sum_div,hμ];simp
  have hB : ∑ i,b i=(Fintype.card J:ℝ)/2 := by
    dsimp[b];rw [←Finset.sum_div,Finset.sum_sub_distrib,←Finset.sum_div,hμ];simp
  apply (Finset.sum_le_sum fun i _=>hp i).trans
  rw [Finset.sum_add_distrib,←Finset.sum_mul,←Finset.sum_mul,hA,hB,show -s*R= -(s*R) by ring]
  have H := mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq (s*R)) (Nat.cast_nonneg (Fintype.card J))
  rw [Real.cosh_eq,mul_pow] at H
  convert H using 1 <;> ring

/-- Explicit finite Hoeffding receiver, enough for uniform empirical positive
parts via a polynomial number of scalar coordinates. -/
theorem bounded_average_tail {J:Type*} [Fintype J] [DecidableEq J] [Nonempty J]
    (m:ℕ) (X:J→ℝ) (R ξ:ℝ) (hR:0<R) (hξ:0<ξ)
    (hX:∀ i,X i∈Set.Icc (0:ℝ) R) :
    ((Finset.univ.filter (fun ω:Fin m→J=>
      (m:ℝ)*((∑ j,X j)/(Fintype.card J:ℝ)+ξ) ≤ ∑ i,X (ω i))).card:ℝ) ≤
      (Fintype.card J:ℝ)^m*Real.exp (-(m:ℝ)*ξ^2/(2*R^2)) := by
  classical
  let μ := (∑ j,X j)/(Fintype.card J:ℝ)
  let s := ξ/R^2
  have hn : 0<(Fintype.card J:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hμ : μ∈Set.Icc (0:ℝ) R := by
    constructor
    · exact div_nonneg (Finset.sum_nonneg (fun i _=>(hX i).1)) hn.le
    · apply (div_le_iff₀ hn).mpr
      exact (Finset.sum_le_sum (g:=fun _=>R) fun i _=>(hX i).2).trans_eq (by simp [mul_comm])
  let C (j:J) := X j-μ
  have hc : ∑ j,C j=0 := by
    dsimp[C,μ];rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
    field_simp [hn.ne']
  have hC (j:J) : |C j| ≤ R := by dsimp[C]; exact abs_le.mpr ⟨by linarith [(hX j).1,hμ.2],by linarith [(hX j).2,hμ.1]⟩
  have H := finite_tail m C s ((m:ℝ)*ξ) (Real.exp (s^2*R^2/2))
    (div_nonneg hξ.le (sq_nonneg R)) (bounded_mgf C R hR hC hc s)
  have he (ω:Fin m→J) : (m:ℝ)*(μ+ξ) ≤ ∑ i,X (ω i) ↔ (m:ℝ)*ξ ≤ ∑ i,C (ω i) := by
    dsimp[C];rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin];constructor <;> intro hh <;> linarith
  have hB : (Finset.univ.filter (fun ω:Fin m→J=>(m:ℝ)*(μ+ξ) ≤ ∑ i,X (ω i))) =
    (Finset.univ.filter (fun ω:Fin m→J=>(m:ℝ)*ξ ≤ ∑ i,C (ω i))) := by ext ω;simp [he]
  change ((Finset.univ.filter (fun ω:Fin m→J=>(m:ℝ)*(μ+ξ) ≤ ∑ i,X (ω i))).card:ℝ) ≤ _
  rw [hB]
  apply H.trans_eq
  rw [←Real.exp_nat_mul, mul_assoc,←Real.exp_add]
  congr 2
  dsimp[s];field_simp [hR.ne'];ring

end GS.JointLower
