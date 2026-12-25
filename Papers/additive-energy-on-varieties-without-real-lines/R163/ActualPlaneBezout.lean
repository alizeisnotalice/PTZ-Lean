import R163.ActualLowDegree
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Elementary finite filtered-polynomial proof of the plane Bézout
bound. The only inputs are genuine polynomial degrees, coprimality of
a prime factor, and interpolation on actual finite point sets. -/
namespace R163.Actual
open Set MvPolynomial Ideal RingHom Polynomial
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

abbrev degreeSpace (n N : ℕ) := restrictTotalDegree (Fin n) ℂ N

def planeMonomialIndex (N : ℕ) := {m : Fin 2→₀ ℕ // m.sum (fun _ e=>e)≤N}

theorem plane_exponent_sum (m : Fin 2→₀ ℕ) : m.sum (fun _ e=>e)=m 0+m 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _=>rfl),Fin.sum_univ_two]

def planeIndexEquiv (N : ℕ) : planeMonomialIndex N≃Σ i : Fin (N+1),Fin (N+1-i.val) where
  toFun m :=
    let h : m.val 0+m.val 1≤N := (plane_exponent_sum m.val).symm ▸ m.2
    ⟨⟨m.val 0,by omega⟩,⟨m.val 1,by change m.val 1<N+1-m.val 0; omega⟩⟩
  invFun u :=
    ⟨Finsupp.equivFunOnFinite.symm (Fin.cons u.1.val (fun _ : Fin 1=>u.2.val)),by
      rw [plane_exponent_sum]
      change u.1.val+u.2.val≤N
      have h₁:=u.1.isLt
      have h₂:=u.2.isLt
      omega⟩
  left_inv m := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [Finsupp.coe_equivFunOnFinite_symm]
  right_inv u := by
    rcases u with ⟨i,j⟩
    simp [Finsupp.coe_equivFunOnFinite_symm]

theorem plane_triangular_double (N : ℕ) :
    2*(∑ i : Fin (N+1), (N+1-i.val))=(N+1)*(N+2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,Nat.sub_zero,Fin.val_succ]
    have he (i : Fin (N+1)) : N+1+1-(i.val+1)=N+1-i.val := by omega
    simp_rw [he]
    nlinarith

/-- Actual dimension of each triangular bivariate degree filtration;
the doubled form avoids any rounding ambiguity. -/
theorem plane_degreeSpace_finrank_double (N : ℕ) :
    2*Module.finrank ℂ (degreeSpace 2 N)=(N+1)*(N+2) := by
  classical
  letI : Fintype (planeMonomialIndex N) := Fintype.ofEquiv _ (planeIndexEquiv N).symm
  have hdim : Module.finrank ℂ (degreeSpace 2 N)=Fintype.card (planeMonomialIndex N) :=
    Module.finrank_eq_card_basis (basisRestrictSupport ℂ {m : Fin 2→₀ ℕ | m.sum (fun _ e=>e)≤N})
  rw [hdim,Fintype.card_congr (planeIndexEquiv N),Fintype.card_sigma]
  simpa only [Fintype.card_fin] using plane_triangular_double N

def finiteEvaluation {n N : ℕ} (T : Finset (ComplexCoords n)) :
    degreeSpace n N →ₗ[ℂ] (T→ℂ) where
  toFun p x := MvPolynomial.eval x.val p.val
  map_add' p q := by funext x; exact map_add _ _ _
  map_smul' a p := by funext x; simp [Algebra.smul_def]

/-- True pointwise Lagrange interpolation on an arbitrary finite set,
degree no more than the cardinality (in fact one less if nonempty). -/
theorem finiteEvaluation_surjective {n N : ℕ} (T : Finset (ComplexCoords n)) (hTN : T.card≤N) :
    Function.Surjective (finiteEvaluation (N:=N) T) := by
  classical
  have hex : ∀ x:T, ∃ r : degreeSpace n N, ∀ y:T,
      finiteEvaluation T r y=if y=x then 1 else 0 := by
    intro x
    let S := (T.erase x.val : Set (ComplexCoords n))
    have hxS : x.val∉S := by simp [S]
    obtain ⟨a,ha⟩ := exists_real_row_separating_finite (T.erase x.val).finite_toSet hxS
    let L := realLinearForm a
    let l := fun z : ComplexCoords n=>MvPolynomial.eval z L
    let f := fun y : ComplexCoords n=>MvPolynomial.C ((l x.val-l y)⁻¹)*(L-MvPolynomial.C (l y))
    let r := ∏ y∈T.erase x.val,f y
    have hf (y : ComplexCoords n) : (f y).totalDegree≤1 := by
      unfold f
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_C,zero_add]
      exact (totalDegree_sub _ _).trans (by rw [totalDegree_C,max_eq_left (Nat.zero_le _)]; exact realLinearForm_degree a)
    have hr : r.totalDegree≤N := by
      unfold r
      refine (totalDegree_finset_prod _ _).trans ?_
      exact (Finset.sum_le_sum (fun y hy=>hf y)).trans (by rw [Finset.sum_const, nsmul_eq_mul,mul_one]; exact (Finset.card_le_card (Finset.erase_subset _ _)).trans hTN)
    refine ⟨⟨r,(mem_restrictTotalDegree _ _ _).2 hr⟩,?_⟩
    intro y
    change MvPolynomial.eval y.val r=_
    by_cases h : y=x
    · subst y
      rw [if_pos rfl]
      unfold r
      rw [map_prod]
      apply Finset.prod_eq_one
      intro z hz
      have hl : l x.val≠l z := by
        rw [show l x.val=MvPolynomial.eval x.val L from rfl,show l z=MvPolynomial.eval z L from rfl,
          realLinearForm_eval,realLinearForm_eval]
        exact ha z hz
      change MvPolynomial.eval x.val (f z)=1
      simp only [f,map_mul,MvPolynomial.eval_C,map_sub]
      exact inv_mul_cancel₀ (sub_ne_zero.mpr hl)
    · rw [if_neg h]
      have hy : y.val∈T.erase x.val := Finset.mem_erase.mpr
        ⟨fun h'=>h (Subtype.ext h'),y.2⟩
      unfold r
      rw [map_prod]
      exact Finset.prod_eq_zero hy (by simp [f,l])
  choose r hr using hex
  intro b
  refine ⟨∑ x:T,b x•r x,?_⟩
  funext y
  rw [map_sum]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,hr]
  rw [Finset.sum_eq_single y]
  · simp
  · intro x hx hne
    simp [Ne.symm hne]
  · simp

end
end R163.Actual
