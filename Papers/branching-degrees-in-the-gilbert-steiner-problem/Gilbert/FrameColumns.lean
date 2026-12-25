import Gilbert.Frame
noncomputable section
open scoped BigOperators
namespace GS.Signs
def column {q k : ℕ} (A : Fin q → Fin k → Bool) (i : Fin k) : Space q :=
  (EuclideanSpace.equiv (Fin q) ℝ).symm (fun j => bit (A j i)/Real.sqrt q)

theorem column_unit {q k : ℕ} (hq : 0<q) (A : Fin q→Fin k→Bool) (i : Fin k) : ‖column A i‖=1 := by
  have qp : (0:ℝ)<q := by exact_mod_cast hq
  have coord (j : Fin q) : ‖column A i j‖^2=1/(q:ℝ) := by
    change ‖bit (A j i)/Real.sqrt q‖^2=_
    rw [Real.norm_eq_abs,sq_abs,div_pow,Real.sq_sqrt qp.le]
    cases A j i <;> norm_num [bit]
  have sq := PiLp.norm_sq_eq_of_L2 (fun _ : Fin q => ℝ) (column A i)
  simp only [coord,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sq
  have M : (q:ℝ)*(1/(q:ℝ))=1 := by field_simp
  rw [M] at sq
  nlinarith [norm_nonneg (column A i)]

theorem norm_combination {k q : ℕ} (A : Fin q→Fin k→Bool) (v : Fin k→ℝ) :
    ‖∑ i,v i • column A i‖^2 = (∑ a,(∑ i,bit (A a i)*v i)^2)/(q:ℝ) := by
  let F := EuclideanSpace.equiv (Fin q) ℝ
  have calc_coord (j:Fin q) : (∑ i,v i • column A i) j=(∑ i,bit (A j i)*v i)/Real.sqrt q := by
    change F (∑ i,v i • column A i) j=_
    rw [map_sum,Finset.sum_apply,Finset.sum_div]
    apply Finset.sum_congr rfl; intro i _
    change v i*(bit (A j i)/Real.sqrt q)=_
    ring
  rw [PiLp.norm_sq_eq_of_L2,Finset.sum_div]
  apply Finset.sum_congr rfl; intro a _
  rw [calc_coord,Real.norm_eq_abs,sq_abs,div_pow,Real.sq_sqrt (Nat.cast_nonneg q)]

theorem exists_frame {ι : Type*} [DecidableEq ι] (t : Finset ι) (k q : ℕ) (hq : 0<q)
    (v : ι → Fin k → ℝ) (u : ι → ℝ) (h1 : ∀ j∈t,1≤u j)
    (hpos : ∀ j∈t,0<∑ i,(v j i)^2)
    (hbudget : (∑ j∈t,Real.exp (-(q:ℝ)*(u j-1-Real.log (u j))/2))<1) :
    ∃ E : Fin k→Space q, (∀ i,‖E i‖=1) ∧
      ∀ j∈t, ‖∑ i,v j i • E i‖^2 < (∑ i,(v j i)^2)*u j := by
  obtain ⟨A,hA⟩ := simultaneous t k q v u h1 hpos hbudget
  refine ⟨column A,column_unit hq A,fun j hj => ?_⟩
  rw [norm_combination]
  apply (div_lt_iff₀ (Nat.cast_pos.mpr hq : 0<(q:ℝ))).mpr
  simpa only [mul_assoc,mul_comm,mul_left_comm] using hA j hj

/-- Exact number of choices of s columns, with arbitrarily assigned signs, is
binom(k,s) 2^s, estimated in the entropy scale, not crudely by (2k)^s. -/
theorem signed_choices_le (k s : ℕ) (hs : 0<s) (hk : 0<k) :
    (k.choose s:ℝ)*2^s ≤ Real.exp ((s:ℝ)*(1+Real.log (2*k/s))) := by
  have sp : (0:ℝ)<s := by exact_mod_cast hs
  have kp : (0:ℝ)<k := by exact_mod_cast hk
  have M := Real.pow_div_factorial_le_exp (s:ℝ) sp.le s
  have e := mul_le_mul_of_nonneg_left M (by positivity : 0≤(2*(k:ℝ)/s)^s)
  have form : (2*(k:ℝ)/s)^s*((s:ℝ)^s/(s.factorial:ℝ))=(k:ℝ)^s/(s.factorial:ℝ)*2^s := by
    rw [div_pow,mul_pow]
    field_simp; ring
  rw [form] at e
  apply (mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div s k) (by positivity : (0:ℝ)≤2^s)).trans
  apply e.trans_eq
  rw [add_comm 1, mul_add,Real.exp_add,Real.exp_nat_mul, Real.exp_log (by positivity),mul_one]
end GS.Signs
