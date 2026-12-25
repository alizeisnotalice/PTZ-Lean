import R163.ActualSylvester

/-! Exact asymmetric weighted determinant degree. If the two input
polynomials have total degrees d and D (including the eliminated
coordinate), the true Sylvester determinant has parameter degree ≤dD.
This follows from the permutation row-degree conservation, not a
black-box Bezout theorem. -/
namespace R163.Actual
open Set Polynomial MvPolynomial
open scoped BigOperators
noncomputable section

def columnBudget (d D:ℕ) (j:Fin (D+d)) : ℕ :=
  Fin.addCases (fun i:Fin D=>d+i.val) (fun i:Fin d=>D+i.val) j

theorem columnBudget_sum (d D:ℕ) :
    ∑ j:Fin (D+d),columnBudget d D j=d*D+∑ j:Fin (D+d),j.val := by
  rw [Fin.sum_univ_add,Fin.sum_univ_add]
  simp only [columnBudget,Fin.addCases_left,Fin.addCases_right]
  change (Finset.univ.sum (fun i : Fin D => d + i.val)) + (Finset.univ.sum (fun j : Fin d => D + j.val)) = d*D + ((Finset.univ.sum (fun i : Fin D => i.val)) + (Finset.univ.sum (fun j : Fin d => D+j.val)))
  simp [Finset.sum_add_distrib]
  ring

def WeightedDegreeLE {n:ℕ} (P:Polynomial (CoordRing n)) (d:ℕ) : Prop :=
  ∀ i,P.coeff i≠0→(P.coeff i).totalDegree+i≤d

theorem weightedDegree_natDegree {n d:ℕ} {P:Polynomial (CoordRing n)} (h:WeightedDegreeLE P d) :
    P.natDegree≤d := by
  by_cases hP:P=0
  · simp [hP]
  · exact (Nat.le_add_left _ _).trans (h P.natDegree (by simpa only [Polynomial.leadingCoeff] using (leadingCoeff_ne_zero.mpr hP)))

theorem weightedDegree_finSucc {n:ℕ} (P:CoordRing (n+1)) :
    WeightedDegreeLE (MvPolynomial.finSuccEquiv ℂ n P) P.totalDegree :=
  fun i hi=>totalDegree_coeff_finSuccEquiv_add_le P i hi

theorem weightedDegree_mono {n d D:ℕ} {P:Polynomial (CoordRing n)} (h:WeightedDegreeLE P d) (hD:d≤D) :
    WeightedDegreeLE P D := fun i hi=>(h i hi).trans hD

theorem sylvesterColumn_weightedDegree {n d D:ℕ} {f g:Polynomial (CoordRing n)}
    (hf:WeightedDegreeLE f d) (hg:WeightedDegreeLE g D) (j:Fin (D+d)) :
    WeightedDegreeLE (sylvesterColumn f g j) (columnBudget d D j) := by
  cases j using Fin.addCases
  · rename_i j
    rw [sylvesterColumn,columnBudget,Fin.addCases_left,Fin.addCases_left]
    intro i hi
    rw [Polynomial.coeff_mul_X_pow'] at hi ⊢
    by_cases hji:j.val ≤ i
    · rw [if_pos hji] at hi ⊢
      have H:=hf (i-j.val) hi
      omega
    · rw [if_neg hji] at hi
      exact False.elim (hi rfl)
  · rename_i j
    rw [sylvesterColumn,columnBudget,Fin.addCases_right,Fin.addCases_right]
    intro i hi
    rw [Polynomial.coeff_mul_X_pow'] at hi ⊢
    by_cases hji:j.val ≤ i
    · rw [if_pos hji] at hi ⊢
      have H:=hg (i-j.val) hi
      omega
    · rw [if_neg hji] at hi
      exact False.elim (hi rfl)

theorem sylvester_weighted_degree {n d D:ℕ} {f g:Polynomial (CoordRing n)}
    (hf:WeightedDegreeLE f d) (hg:WeightedDegreeLE g D) :
    (sylvester d D f g).totalDegree≤d*D := by
  unfold sylvester
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro σ hσ
  apply (totalDegree_smul_le _ _).trans
  by_cases hz:(∏ i:Fin (D+d),sylvesterMatrix d D f g (σ i) i)=0
  · simp [hz]
  · apply (totalDegree_finset_prod _ _).trans
    have he : ∀ i:Fin (D+d),(sylvesterMatrix d D f g (σ i) i).totalDegree+(σ i).val≤columnBudget d D i := by
      intro i
      exact (sylvesterColumn_weightedDegree hf hg i) (σ i).val
        ((Finset.prod_ne_zero_iff.mp hz) i (Finset.mem_univ i))
    have hb:=Finset.sum_le_sum (fun i (_:i∈Finset.univ)=>he i)
    rw [Finset.sum_add_distrib,columnBudget_sum] at hb
    rw [Equiv.sum_comp σ Fin.val] at hb
    omega

theorem sylvesterColumn_map {R S:Type*} [CommRing R] [CommRing S]
    (e:R→+*S) {d D:ℕ} (f g:Polynomial R) (j:Fin (D+d)) :
    (sylvesterColumn f g j).map e=sylvesterColumn (f.map e) (g.map e) j := by
  cases j using Fin.addCases <;> simp [sylvesterColumn,Polynomial.map_mul,Polynomial.map_pow]

theorem sylvester_map {R S:Type*} [CommRing R] [CommRing S]
    (e:R→+*S) (d D:ℕ) (f g:Polynomial R) :
    e (sylvester d D f g)=sylvester d D (f.map e) (g.map e) := by
  unfold sylvester
  rw [RingHom.map_det]
  congr 1
  ext i j
  change e ((sylvesterColumn f g j).coeff i.val)=(sylvesterColumn (f.map e) (g.map e) j).coeff i.val
  rw [←Polynomial.coeff_map,sylvesterColumn_map]

theorem sylvester_specialize_zero_iff {n d D:ℕ} {f g:Polynomial (CoordRing n)}
    (hf:f.Monic) (hfd:f.natDegree=d) (hd:0<d) (hg:WeightedDegreeLE g D)
    (y:ComplexCoords n) :
    MvPolynomial.eval y (sylvester d D f g)=0 ↔
      ∃ a:ℂ,(f.map (MvPolynomial.eval y)).eval a=0 ∧ (g.map (MvPolynomial.eval y)).eval a=0 := by
  rw [sylvester_map]
  exact sylvester_zero_iff _ _ hd ((hf.natDegree_map _).trans hfd) (natDegree_map_le.trans (weightedDegree_natDegree hg))

end
end R163.Actual
