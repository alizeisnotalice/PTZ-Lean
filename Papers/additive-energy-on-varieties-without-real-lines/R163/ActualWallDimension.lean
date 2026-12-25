import R163.ActualCurveBezout

/-! Finite irreducible decomposition and strict dimension decrease of the
genuine polynomial-partition wall. This discharges the dimensional part of
the remaining wall bridge; its quantitative sum-of-degrees part requires
a separate theorem and is not implied by the following statements. -/
namespace R163.Actual
open Set MvPolynomial Ideal
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000

theorem actual_dimension_mono {n : ℕ} {V W : Set (ComplexCoords n)} (hWV : W⊆V) :
    complexDimension W≤complexDimension V := by
  let I := vanishingIdeal V
  let J := vanishingIdeal W
  have hIJ : I≤J := vanishingIdeal_anti_mono hWV
  let f : (CoordRing n⧸I)→+*(CoordRing n⧸J) := Ideal.Quotient.factor hIJ
  apply ringKrullDim_le_of_surjective f
  intro y
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk I a,rfl⟩

theorem actual_irred_dim_nat {n : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsIrreducibleAlgebraic V) : ∃ k : ℕ,complexDimension V=(k:WithBot ℕ∞) := by
  obtain ⟨s,hs,g,M,hgi,hint,hM⟩ := exists_real_linear_integral_inj _ hV.2.ne_top
  have H := actual_integral_injective_dimension g.toRingHom hint hgi
  rw [actual_polynomial_krullDim] at H
  exact ⟨s,H⟩

theorem actual_zeroLocus_algebraic {n : ℕ} (J : Ideal (CoordRing n)) :
    IsAlgebraic (zeroLocus J) :=
  le_antisymm (zeroLocus_vanishingIdeal_le _) (zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus J))

/-- Genuine finite irreducible decomposition over the complex numbers,
obtained from the finite set of minimal primes of the actual vanishing
ideal. The dimension of every component is a finite natural number. -/
theorem actual_finite_irred_cover {n : ℕ} {V : Set (ComplexCoords n)} (hV : IsAlgebraic V) :
    ∃ (m : ℕ) (P : Fin m→Set (ComplexCoords n)) (d : Fin m→ℕ),
      V=⋃ i,P i ∧
        ∀ i,IsIrreducibleAlgebraic (P i) ∧
          complexDimension (P i)=(d i:WithBot ℕ∞) ∧ complexDimension (P i)≤complexDimension V := by
  classical
  let I := vanishingIdeal V
  let hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing (CoordRing n) I
  let F := hfin.toFinset
  let J : Fin F.card → Ideal (CoordRing n) := fun i=>(F.equivFin.symm i).val
  let P := fun i=>zeroLocus (J i)
  have hJ (i : Fin F.card) : (J i).IsPrime ∧ I≤J i :=
    (hfin.mem_toFinset.mp (F.equivFin.symm i).2).1
  have hPir (i : Fin F.card) : IsIrreducibleAlgebraic (P i) := by
    letI : (J i).IsPrime := (hJ i).1
    exact ⟨actual_zeroLocus_algebraic _,(MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (J i)).symm ▸ (hJ i).1⟩
  have hPV (i : Fin F.card) : P i⊆V := by
    intro x hx
    rw [hV]
    exact zeroLocus_anti_mono (hJ i).2 hx
  have hcov : V=⋃ i,P i := by
    ext x
    constructor
    · intro hx
      let Q := vanishingIdeal {x}
      letI : Q.IsMaximal := vanishingIdeal_singleton_isMaximal
      have hIQ : I≤Q := vanishingIdeal_anti_mono (singleton_subset_iff.mpr hx)
      obtain ⟨J',hJ',hJQ⟩ := Ideal.exists_minimalPrimes_le hIQ
      let i := F.equivFin ⟨J',hfin.mem_toFinset.mpr hJ'⟩
      apply mem_iUnion.mpr
      refine ⟨i,?_⟩
      change x∈zeroLocus (J i)
      have he : J i=J' := by simp [J,i]
      rw [he]
      exact zeroLocus_anti_mono hJQ (zeroLocus_vanishingIdeal_le {x} (mem_singleton x))
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact hPV i hi
  choose d hd using fun i=>actual_irred_dim_nat (hPir i)
  exact ⟨F.card,P,d,hcov,fun i=>⟨hPir i,hd i,actual_dimension_mono (hPV i)⟩⟩

def linearComponentPoly {n k : ℕ} (π : ComplexCoords n→ₗ[ℂ]ComplexCoords k) (i : Fin k) :
    CoordRing n :=
  ∑ j : Fin n,MvPolynomial.C (π (Pi.single j 1) i)*MvPolynomial.X j

theorem linearComponentPoly_eval {n k : ℕ} (π : ComplexCoords n→ₗ[ℂ]ComplexCoords k)
    (i : Fin k) (x : ComplexCoords n) :
    MvPolynomial.eval x (linearComponentPoly π i)=π x i := by
  classical
  have hx : (∑ j : Fin n,x j • (Pi.single j (1:ℂ):ComplexCoords n))=x := by
    funext i
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hjn; simp [Ne.symm hjn]
    · simp
  have H := congrArg (fun y=>π y i) hx
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at H
  simp only [linearComponentPoly,map_sum,map_mul,MvPolynomial.eval_C,MvPolynomial.eval_X]
  simpa only [mul_comm] using H

def complexLinearPullback {n k : ℕ} (π : ComplexCoords n→ₗ[ℂ]ComplexCoords k) (q : CoordRing k) :
    CoordRing n := MvPolynomial.aeval (linearComponentPoly π) q

theorem complexLinearPullback_eval {n k : ℕ} (π : ComplexCoords n→ₗ[ℂ]ComplexCoords k)
    (q : CoordRing k) (x : ComplexCoords n) :
    MvPolynomial.eval x (complexLinearPullback π q)=MvPolynomial.eval (π x) q := by
  have H : (MvPolynomial.aeval x).comp (MvPolynomial.aeval (linearComponentPoly π))=MvPolynomial.aeval (π x) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    exact linearComponentPoly_eval π i x
  exact congrArg (fun f : CoordRing k→ₐ[ℂ]ℂ=>f q) H

theorem actual_wall_algebraic_proper {n k : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsAlgebraic V) (π : ComplexCoords n→ₗ[ℂ]ComplexCoords k)
    (hs : π '' V=univ) (q : MvPolynomial (Fin k) ℝ) (hq : q≠0) :
    IsAlgebraic (actualWall V π q) ∧ actualWall V π q ⊂ V := by
  let Q : CoordRing k := MvPolynomial.map Complex.ofRealHom q
  have hQ : Q≠0 := by
    intro he
    apply hq
    apply MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
    simpa [Q] using he
  let F := complexLinearPullback π Q
  have hz : {z | MvPolynomial.eval (π z) Q=0}=zeroLocus (Ideal.span {F}) := by
    rw [zeroLocus_span]
    ext z
    simp only [mem_setOf_eq,mem_singleton_iff,forall_eq]
    rw [complexLinearPullback_eval]
  have hW : actualWall V π q=V∩zeroLocus (Ideal.span {F}) := by
    change V∩{z | MvPolynomial.eval (π z) Q=0}=_
    rw [hz]
  refine ⟨hW.symm ▸ inter_algebraic hV (actual_zeroLocus_algebraic _),inter_subset_left,?_⟩
  obtain ⟨y,hy⟩ : ∃ y : RealCoords k,MvPolynomial.eval (realEmbed y) Q≠0 := by
    by_contra h
    apply hQ
    apply complexPoly_eq_zero_of_real_eval
    intro y
    exact not_ne_iff.mp (fun hne=>h ⟨y,hne⟩)
  have hyt : realEmbed y∈π '' V := by rw [hs]; trivial
  obtain ⟨x,hx,hxy⟩ := hyt
  intro hsub
  have H := (hsub hx).2
  change MvPolynomial.eval (π x) Q=0 at H
  exact hy (hxy ▸ H)

/-- Actual finite irreducible decomposition and dimension of the genuine
wall. No degree-sum assertion is made. -/
theorem actual_wall_irred_dimension {n k : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsIrreducibleAlgebraic V) (hd : complexDimension V=(k:WithBot ℕ∞))
    (π : ComplexCoords n→ₗ[ℂ]ComplexCoords k) (hs : π '' V=univ)
    (q : MvPolynomial (Fin k) ℝ) (hq : q≠0) :
    ∃ (m : ℕ) (P : Fin m→Set (ComplexCoords n)) (d : Fin m→ℕ),
      actualWall V π q=⋃ i,P i ∧
        ∀ i,IsIrreducibleAlgebraic (P i) ∧ complexDimension (P i)=(d i:WithBot ℕ∞) ∧ d i+1≤k := by
  obtain ⟨hW,hprop⟩ := actual_wall_algebraic_proper hV.1 π hs q hq
  obtain ⟨m,P,d,hcov,hP⟩ := actual_finite_irred_cover hW
  refine ⟨m,P,d,hcov,fun i=>⟨(hP i).1,(hP i).2.1,?_⟩⟩
  have hsub : P i⊂V := lt_of_le_of_lt (by rw [hcov]; exact subset_iUnion P i) hprop
  have H := proper_dimension_drop hV (hP i).1.1 hsub
  rw [(hP i).2.1,hd] at H
  exact_mod_cast H

end
end R163.Actual
