import R163.ActualSylvesterDegree

/-! Genuine elimination of a finite family over one monic equation. A
single complex parameter combines the other equations. The resultant
vanishes for every parameter exactly when all equations have a common
root, and the degree bound is independent of the size of the family. -/
namespace R163.Actual
open Set Polynomial MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000

def eliminationCombo {n m:ℕ} (G:Fin m→Polynomial (CoordRing n)) (t:ℂ) :
    Polynomial (CoordRing n) :=
  ∑ i:Fin m,Polynomial.C (MvPolynomial.C (t^i.val))*G i

theorem eliminationCombo_weight {n m D:ℕ} (G:Fin m→Polynomial (CoordRing n))
    (h:∀ i,WeightedDegreeLE (G i) D) (t:ℂ) : WeightedDegreeLE (eliminationCombo G t) D := by
  intro k hk
  simp only [eliminationCombo,Polynomial.finset_sum_coeff,Polynomial.coeff_C_mul] at hk ⊢
  by_cases hkd:k≤D
  · have he : (∑ i:Fin m,MvPolynomial.C (t^i.val)*(G i).coeff k).totalDegree≤D-k := by
      apply totalDegree_finsetSum_le
      intro i hi
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_C,zero_add]
      by_cases hz:(G i).coeff k=0
      · simp [hz]
      · have H:=h i k hz
        omega
    omega
  · exfalso
    apply hk
    apply Finset.sum_eq_zero
    intro i hi
    have hz:(G i).coeff k=0 := by
      by_contra hn
      have H:=h i k hn
      omega
    rw [hz,mul_zero]

theorem eliminationCombo_eval {n m:ℕ} (G:Fin m→Polynomial (CoordRing n))
    (t:ℂ) (y:ComplexCoords n) (a:ℂ) :
    ((eliminationCombo G t).map (MvPolynomial.eval y)).eval a=
      (coeffBlock (fun i=>((G i).map (MvPolynomial.eval y)).eval a)).eval t := by
  unfold eliminationCombo coeffBlock
  rw [Polynomial.map_sum]
  change Polynomial.evalRingHom a (∑ i:Fin m, (Polynomial.C (MvPolynomial.C (t^i.val))*G i).map (MvPolynomial.eval y)) =
    Polynomial.evalRingHom t (∑ i:Fin m,Polynomial.C (((G i).map (MvPolynomial.eval y)).eval a)*Polynomial.X^i.val)
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Polynomial.map_mul,Polynomial.eval_mul]
  ring

/-- The exact projected zero set, using all parameter Sylvester polynomials. -/
theorem monic_elimination_iff {n m d D:ℕ} {f:Polynomial (CoordRing n)}
    (hf:f.Monic) (hfd:f.natDegree=d) (hd:0<d) (G:Fin m→Polynomial (CoordRing n))
    (hG:∀ i,WeightedDegreeLE (G i) D) (y:ComplexCoords n) :
    (∃ a:ℂ,(f.map (MvPolynomial.eval y)).eval a=0 ∧
      ∀ i,((G i).map (MvPolynomial.eval y)).eval a=0) ↔
    ∀ t:ℂ,MvPolynomial.eval y (sylvester d D f (eliminationCombo G t))=0 := by
  constructor
  · rintro ⟨a,ha,hGa⟩ t
    apply (sylvester_specialize_zero_iff hf hfd hd (eliminationCombo_weight G hG t) y).mpr
    refine ⟨a,ha,?_⟩
    rw [eliminationCombo_eval]
    simp [coeffBlock,hGa]
  · intro h
    by_contra hno
    push_neg at hno
    let F:=f.map (MvPolynomial.eval y)
    let R: Set ℂ:={a|F.IsRoot a}
    let K:=fun a:ℂ=>coeffBlock (fun i=>((G i).map (MvPolynomial.eval y)).eval a)
    have hR:R.Finite:=Polynomial.finite_setOf_isRoot (hf.map _).ne_zero
    have hK:∀ a∈R,K a≠0 := by
      intro a ha hz
      obtain ⟨i,hi⟩:=hno a ha
      apply hi
      rw [←coeffBlock_coeff (fun i=>((G i).map (MvPolynomial.eval y)).eval a) i,show coeffBlock _=K a from rfl,hz,Polynomial.coeff_zero]
    let Bad: Set ℂ:=⋃ a∈R,{t|(K a).IsRoot t}
    have hBad:Bad.Finite:=hR.biUnion (fun a ha=>Polynomial.finite_setOf_isRoot (hK a ha))
    obtain ⟨t,ht⟩:=hBad.exists_notMem
    obtain ⟨a,ha,hGa⟩:=(sylvester_specialize_zero_iff hf hfd hd (eliminationCombo_weight G hG t) y).mp (h t)
    apply ht
    apply mem_iUnion.mpr
    refine ⟨a,mem_iUnion.mpr ⟨ha,?_⟩⟩
    show (K a).eval t=0
    rw [eliminationCombo_eval] at hGa
    exact hGa

theorem monic_elimination_degree {n m d D:ℕ} {f:Polynomial (CoordRing n)}
    (hf:WeightedDegreeLE f d) (G:Fin m→Polynomial (CoordRing n))
    (hG:∀ i,WeightedDegreeLE (G i) D) (t:ℂ) :
    (sylvester d D f (eliminationCombo G t)).totalDegree≤d*D :=
  sylvester_weighted_degree hf (eliminationCombo_weight G hG t)

/-- Arbitrary family of bounded-degree equations can be replaced by a
finite subfamily with the very same zero set. -/
theorem finite_equations_subfamily {n:ℕ} (S:Set (CoordRing n)) :
    ∃ (m:ℕ) (P:Fin m → CoordRing n), (∀ i,P i∈S) ∧
      {x:ComplexCoords n|∀ p∈S,MvPolynomial.eval x p=0}={x|∀ i,MvPolynomial.eval x (P i)=0} := by
  let I:=Ideal.span S
  obtain ⟨A,hAf,hA⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian (R:=CoordRing n) (M:=CoordRing n) I)
  have hA' : (hAf.toFinset : Set (CoordRing n))⊆Submodule.span (CoordRing n) S := by
    rw [hAf.coe_toFinset]
    change A⊆(I : Set (CoordRing n))
    rw [←hA]
    exact Submodule.subset_span
  obtain ⟨F,hFS,hAF⟩ := Submodule.subset_span_finite_of_subset_span hA'
  have hspan : Ideal.span (F:Set (CoordRing n))=I := by
    apply le_antisymm
    · exact Ideal.span_mono hFS
    · change I≤Submodule.span (CoordRing n) ↑F
      rw [←hA,Submodule.span_le]
      rw [←hAf.coe_toFinset]
      exact hAF
  let P:Fin F.card → CoordRing n:=fun i=>(F.equivFin.symm i).val
  refine ⟨F.card,P,fun i=>hFS (F.equivFin.symm i).2,?_⟩
  change {x|∀ p∈S,MvPolynomial.eval x p=0}={x|∀ i,MvPolynomial.eval x (P i)=0}
  rw [←zeroLocus_span,show Ideal.span S=I from rfl,←hspan,zeroLocus_span]
  ext x
  constructor
  · intro hx i
    exact hx (P i) (F.equivFin.symm i).2
  · intro hx p hp
    simpa [P] using hx (F.equivFin ⟨p,hp⟩)

end
end R163.Actual
