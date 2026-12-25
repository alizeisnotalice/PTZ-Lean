import Gilbert.JointLowerFiniteProb
import Gilbert.FrameColumns
import Mathlib.Data.Complex.ExponentialBounds
open scoped BigOperators RealInnerProductSpace
noncomputable section
namespace GS.JointLower
open Signs
set_option maxHeartbeats 1600000

def flip {k:ℕ} (i:Fin k) : (Fin k→Bool) ≃ (Fin k→Bool) where
  toFun σ j := if j=i then !σ j else σ j
  invFun σ j := if j=i then !σ j else σ j
  left_inv σ := by ext j;by_cases h:j=i <;> simp[h]
  right_inv σ := by ext j;by_cases h:j=i <;> simp[h]

def pairSign {k:ℕ} (i j:Fin k) (σ:Fin k→Bool) := bit (σ i)*bit (σ j)
lemma pairSign_flip {k:ℕ} {i j:Fin k} (hij:i≠j) (σ:Fin k→Bool) :
    pairSign i j (flip i σ)= -pairSign i j σ := by
  unfold pairSign;change bit (if i=i then !σ i else σ i)*bit (if j=i then !σ j else σ j)=_
  simp only [if_pos rfl,if_neg hij.symm]
  cases σ i <;> cases σ j <;> norm_num [bit]

lemma pairSign_vals {k:ℕ} (i j:Fin k) (σ:Fin k→Bool) : pairSign i j σ=1 ∨ pairSign i j σ= -1 := by
  unfold pairSign;cases σ i <;> cases σ j <;> norm_num [bit]

lemma pair_mgf {k:ℕ} {i j:Fin k} (hij:i≠j) (s:ℝ) :
    ∑ σ:Fin k→Bool,Real.exp (s*pairSign i j σ) = (2:ℝ)^k*Real.cosh s := by
  classical
  have hflip := (flip i).sum_comp (fun σ=>Real.exp (s*pairSign i j σ))
  simp only [pairSign_flip hij] at hflip
  have hpt (σ:Fin k→Bool) : Real.exp (s*pairSign i j σ)+Real.exp (s*(-pairSign i j σ))=2*Real.cosh s := by
    rw [Real.cosh_eq]
    rcases pairSign_vals i j σ with h|h <;> rw [h] <;> ring
  have H : 2*(∑ σ:Fin k→Bool,Real.exp (s*pairSign i j σ))= (2:ℝ)^k*(2*Real.cosh s) := by
    calc
      _ = (∑ σ:Fin k→Bool,(Real.exp (s*pairSign i j σ)+Real.exp (s*(-pairSign i j σ)))) := by
        rw [Finset.sum_add_distrib,hflip];ring
      _ = _ := by simp only [hpt,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
  linarith

lemma cosh_three : Real.cosh 3 ≤ Real.exp (47/20) := by
  have hh : Real.exp (-6) ≤ (1/64:ℝ) := by
    rw [Real.exp_neg,one_div]
    apply (inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<64)).mpr
    have h : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have H := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) h 6
    rw [←Real.exp_nat_mul] at H
    norm_num at H ⊢;exact H
  have hp : 0<1+Real.exp (-6) := by positivity
  have hl := Real.log_le_sub_one_of_pos hp
  have hlog : Real.log (Real.cosh 3) ≤ 47/20 := by
    have he : Real.cosh 3=Real.exp 3*(1+Real.exp (-6))/2 := by
      rw [Real.cosh_eq,mul_add,mul_one,←Real.exp_add];norm_num
    rw [he,Real.log_div (by positivity : Real.exp 3*(1+Real.exp (-6))≠0) (by norm_num),
      Real.log_mul (Real.exp_ne_zero _) hp.ne',Real.log_exp]
    linarith [Real.log_two_gt_d9]
  rw [←Real.exp_log (Real.cosh_pos 3)]
  exact Real.exp_le_exp.mpr hlog

lemma pair_pos_tail {k q:ℕ} {i j:Fin k} (hij:i≠j) :
    ((Finset.univ.filter (fun A:Fin q→Fin k→Bool=>
      (99/100:ℝ)*q ≤ ∑ a,pairSign i j (A a))).card:ℝ) ≤ ((2:ℝ)^k)^q*Real.exp (-(3/5:ℝ)*q) := by
  classical
  have H := finite_tail q (pairSign i j) 3 ((99/100:ℝ)*q) (Real.exp (47/20)) (by norm_num)
    (by rw [pair_mgf hij];simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_left cosh_three (by positivity))
  apply H.trans
  rw [←Real.exp_nat_mul,mul_assoc,←Real.exp_add,show (Fintype.card (Fin k→Bool):ℝ)=(2:ℝ)^k by simp]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) q])) (pow_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) k) q)

lemma pair_neg_tail {k q:ℕ} {i j:Fin k} (hij:i≠j) :
    ((Finset.univ.filter (fun A:Fin q→Fin k→Bool=>
      (99/100:ℝ)*q ≤ ∑ a,-pairSign i j (A a))).card:ℝ) ≤ ((2:ℝ)^k)^q*Real.exp (-(3/5:ℝ)*q) := by
  classical
  have H := finite_tail q (fun σ=> -pairSign i j σ) 3 ((99/100:ℝ)*q) (Real.exp (47/20)) (by norm_num)
    (by change (∑ σ:Fin k→Bool,Real.exp (3*(-pairSign i j σ))) ≤ _
        simp_rw [mul_neg,←neg_mul]
        rw [pair_mgf hij,Real.cosh_neg]; simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_left cosh_three (by positivity))
  apply H.trans
  rw [←Real.exp_nat_mul,mul_assoc,←Real.exp_add,show (Fintype.card (Fin k→Bool):ℝ)=(2:ℝ)^k by simp]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) q])) (pow_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) k) q)

lemma column_inner {k q:ℕ} (hq:0<q) (A:Fin q→Fin k→Bool) (i j:Fin k) :
    ⟪column A i,column A j⟫=(∑ a,pairSign i j (A a))/(q:ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,star_trivial]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl;intro a _
  change (bit (A a j)/Real.sqrt q)*(bit (A a i)/Real.sqrt q)=pairSign i j (A a)/(q:ℝ)
  rw [←mul_div_mul_comm,←sq,Real.sq_sqrt (Nat.cast_nonneg q),pairSign,mul_comm (bit (A a j))]

def pairBad {k q:ℕ} (i j:Fin k) : Finset (Fin q→Fin k→Bool) :=
  Finset.univ.filter (fun A=> (99/100:ℝ) ≤ |⟪column A i,column A j⟫|)

theorem pair_bad_count {k q:ℕ} (hq:0<q) {i j:Fin k} (hij:i≠j) :
    ((pairBad (q:=q) i j).card:ℝ) ≤ 2*((2:ℝ)^k)^q*Real.exp (-(3/5:ℝ)*q) := by
  classical
  let B := Finset.univ.filter (fun A:Fin q→Fin k→Bool=>(99/100:ℝ)*q ≤ ∑ a,pairSign i j (A a))
  let C := Finset.univ.filter (fun A:Fin q→Fin k→Bool=>(99/100:ℝ)*q ≤ ∑ a,-pairSign i j (A a))
  have hs : pairBad (q:=q) i j ⊆ B∪C := by
    intro A hA
    have H := (Finset.mem_filter.mp hA).2
    rw [column_inner hq,abs_div,abs_of_pos (a:=(q:ℝ)) (show 0<(q:ℝ) by exact_mod_cast hq),le_div_iff₀ (Nat.cast_pos.mpr hq),le_abs] at H
    rcases H with H|H
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,H⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [Finset.sum_neg_distrib] using H⟩))
  have H : ((pairBad (q:=q) i j).card:ℝ) ≤ B.card+C.card := by exact_mod_cast (Finset.card_le_card hs).trans (Finset.card_union_le B C)
  have HB := pair_pos_tail (q:=q) hij
  have HC := pair_neg_tail (q:=q) hij
  change (B.card:ℝ) ≤ _ at HB;change (C.card:ℝ) ≤ _ at HC
  linarith

end GS.JointLower
