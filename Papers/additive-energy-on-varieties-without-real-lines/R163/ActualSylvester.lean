import R163.ActualBorsukTransfer
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Genuine coefficient Sylvester determinant for a fixed positive-degree
first polynomial and a second polynomial of bounded degree, including
padded or zero second polynomial. No resultant theorem is postulated. -/
namespace R163.Actual
open Polynomial
open scoped BigOperators Matrix
noncomputable section
set_option maxHeartbeats 1500000

def sylvesterColumn {R:Type*} [CommRing R] {d D:ℕ} (f g:Polynomial R) (j:Fin (D+d)) :
    Polynomial R := Fin.addCases (fun i:Fin D=>f*X^i.val) (fun i:Fin d=>g*X^i.val) j

def sylvesterMatrix {R:Type*} [CommRing R] (d D:ℕ) (f g:Polynomial R) :
    Matrix (Fin (D+d)) (Fin (D+d)) R := fun i j=>(sylvesterColumn f g j).coeff i.val

def sylvester {R:Type*} [CommRing R] (d D:ℕ) (f g:Polynomial R) : R :=
  (sylvesterMatrix d D f g).det

theorem sylvesterColumn_degree {R:Type*} [CommRing R] {d D:ℕ} (f g:Polynomial R)
    (hf:f.natDegree≤d) (hg:g.natDegree≤D) (j:Fin (D+d)) :
    (sylvesterColumn f g j).natDegree<D+d := by
  cases j using Fin.addCases
  · rw [sylvesterColumn,Fin.addCases_left]
    rename_i j
    apply (natDegree_mul_le).trans_lt
    have hh:=natDegree_X_pow_le (R:=R) j.val
    omega
  · rw [sylvesterColumn,Fin.addCases_right]
    rename_i j
    apply (natDegree_mul_le).trans_lt
    have hh:=natDegree_X_pow_le (R:=R) j.val
    omega

theorem sylvesterColumn_eval {R:Type*} [CommRing R] {d D:ℕ} (f g:Polynomial R)
    (a:R) (hf:f.eval a=0) (hg:g.eval a=0) (j:Fin (D+d)) :
    (sylvesterColumn f g j).eval a=0 := by
  cases j using Fin.addCases
  · simp [sylvesterColumn,hf]
  · simp [sylvesterColumn,hg]

theorem sylvester_zero_of_common_root {d D:ℕ} (f g:Polynomial ℂ)
    (hd:0<d) (hf:f.natDegree=d) (hg:g.natDegree≤D)
    (a:ℂ) (hfa:f.eval a=0) (hga:g.eval a=0) : sylvester d D f g=0 := by
  apply Matrix.exists_vecMul_eq_zero_iff.mp
  refine ⟨fun i=>a^i.val,?_,?_⟩
  · intro h
    have he:=congrFun h ⟨0,by omega⟩
    simp at he
  · funext j
    change ∑ i:Fin (D+d),a^i.val*(sylvesterColumn f g j).coeff i.val=0
    simp_rw [mul_comm (a^_)]
    rw [Fin.sum_univ_eq_sum_range (fun i=>(sylvesterColumn f g j).coeff i*a^i)]
    rw [←Polynomial.eval_eq_sum_range' (sylvesterColumn_degree f g hf.le hg j)]
    exact sylvesterColumn_eval f g a hfa hga j

def coeffBlock {R:Type*} [CommRing R] {d:ℕ} (u:Fin d→R) : Polynomial R :=
  ∑ i:Fin d, Polynomial.C (u i)*X^i.val

theorem coeffBlock_coeff {R:Type*} [CommRing R] {d:ℕ} (u:Fin d→R) (i:Fin d) :
    (coeffBlock u).coeff i.val=u i := by
  unfold coeffBlock
  rw [Polynomial.finset_sum_coeff,Finset.sum_eq_single i]
  · simp
  · intro j hj hji
    simp [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,show i.val≠j.val from fun h=>hji (Fin.ext h.symm)]
  · simp

theorem coeffBlock_degree {R:Type*} [CommRing R] [Nontrivial R] {d:ℕ} (u:Fin d→R) :
    (coeffBlock u).degree<d := by
  unfold coeffBlock
  exact Polynomial.degree_sum_fin_lt _

theorem commonRoot_of_not_coprime (f g:Polynomial ℂ) (hf:f≠0) (hc:¬IsCoprime f g) :
    ∃ a:ℂ,f.eval a=0 ∧ g.eval a=0 := by
  let D:=EuclideanDomain.gcd f g
  have hn : ¬IsUnit D:=fun hu=>hc (EuclideanDomain.gcd_isUnit_iff.mp hu)
  have h0:D≠0 := by
    intro hz
    have hh:=EuclideanDomain.gcd_dvd_left f g
    rw [show EuclideanDomain.gcd f g=D from rfl,hz,zero_dvd_iff] at hh
    exact hf hh
  have hd:D.degree≠0 := by
    intro hz
    have hnD:D.natDegree=0:=natDegree_eq_of_degree_eq_some hz
    rw [eq_C_of_natDegree_eq_zero hnD] at hn
    exact hn (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by intro hz'; exact h0 (by rw [eq_C_of_natDegree_eq_zero hnD,hz',map_zero]))))
  obtain ⟨a,ha⟩:=IsAlgClosed.exists_root D hd
  exact ⟨a,(Polynomial.isRoot_gcd_iff_isRoot_left_right.mp ha).1,(Polynomial.isRoot_gcd_iff_isRoot_left_right.mp ha).2⟩

theorem sylvester_common_root_of_zero {d D:ℕ} (f g:Polynomial ℂ)
    (hd:0<d) (hf:f.natDegree=d) (hg:g.natDegree≤D)
    (h:sylvester d D f g=0) : ∃ a:ℂ,f.eval a=0 ∧ g.eval a=0 := by
  have hf0:f≠0 := by intro hz; simp [hz] at hf; omega
  apply commonRoot_of_not_coprime f g hf0
  intro hcop
  obtain ⟨z,hz,hM⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr h
  let w:=coeffBlock (fun i:Fin D=>z (Fin.castAdd d i))
  let v:=coeffBlock (fun i:Fin d=>z (Fin.natAdd D i))
  have hp : f*w+g*v=∑ j:Fin (D+d),Polynomial.C (z j)*sylvesterColumn f g j := by
    rw [Fin.sum_univ_add]
    unfold w v coeffBlock
    simp only [sylvesterColumn,Fin.addCases_left,Fin.addCases_right,Finset.mul_sum]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro i hi <;> ring
  have hdeg : (f*w+g*v).natDegree<D+d := by
    rw [hp]
    refine (Polynomial.natDegree_sum_le_of_forall_le _ _ (n:=D+d-1) ?_).trans_lt (by omega)
    intro j hj
    exact (natDegree_C_mul_le _ _).trans (Nat.le_sub_one_of_lt (sylvesterColumn_degree f g hf.le hg j))
  have hsum0 : f*w+g*v=0 := by
    ext i
    by_cases hi:i<D+d
    · have he:=congrFun hM (⟨i,hi⟩:Fin (D+d))
      rw [hp,Polynomial.finset_sum_coeff]
      change ∑ j:Fin (D+d),(Polynomial.C (z j)*sylvesterColumn f g j).coeff i=0
      simp only [Polynomial.coeff_C_mul]
      change (∑ j:Fin (D+d),(sylvesterColumn f g j).coeff i*z j)=0 at he
      simpa only [mul_comm] using he
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_le (Nat.le_of_not_gt hi)),Polynomial.coeff_zero]
  have hdvd:f∣v := hcop.dvd_of_dvd_mul_left (show f∣g*v by
    refine ⟨-w,?_⟩
    rw [mul_neg,eq_neg_iff_add_eq_zero,add_comm]
    exact hsum0)
  have hv0:v=0 := by
    by_cases hzero:v=0
    · exact hzero
    · exfalso
      have hh:=natDegree_le_of_dvd hdvd hzero
      have hdv : v.degree<d := coeffBlock_degree (fun i:Fin d=>z (Fin.natAdd D i))
      rw [degree_eq_natDegree hzero] at hdv
      rw [hf] at hh
      exact not_lt_of_ge hh (WithBot.coe_lt_coe.mp hdv)
  have hw0:w=0 := (mul_eq_zero.mp (by simpa [hv0] using hsum0)).resolve_left hf0
  apply hz
  funext j
  cases j using Fin.addCases
  · exact (coeffBlock_coeff (fun i:Fin D=>z (Fin.castAdd d i)) _).symm.trans (by rw [show coeffBlock _=w from rfl,hw0,Polynomial.coeff_zero]; rfl)
  · exact (coeffBlock_coeff (fun i:Fin d=>z (Fin.natAdd D i)) _).symm.trans (by rw [show coeffBlock _=v from rfl,hv0,Polynomial.coeff_zero]; rfl)

theorem sylvester_zero_iff {d D:ℕ} (f g:Polynomial ℂ) (hd:0<d)
    (hf:f.natDegree=d) (hg:g.natDegree≤D) :
    sylvester d D f g=0 ↔ ∃ a:ℂ,f.eval a=0 ∧ g.eval a=0 :=
  ⟨sylvester_common_root_of_zero f g hd hf hg,
    fun ⟨a,ha,hb⟩=>sylvester_zero_of_common_root f g hd hf hg a ha hb⟩

end
end R163.Actual
