import R163.ActualGoingDown

/-! Actual principal-cut purity under a genuine finite linear normalization.
The proof uses going-down over the polynomial base and an explicit
dimension computation for a prime hypersurface. -/
namespace R163.Actual
open Set Ideal Polynomial MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000

theorem prime_hypersurface_dim {n:ℕ} {p:CoordRing (n+1)} (hp:Prime p) :
    ringKrullDim (CoordRing (n+1)⧸Ideal.span {p})=(n:WithBot ℕ∞) := by
  let I:=Ideal.span ({p}:Set (CoordRing (n+1)))
  have hdeg:0<p.totalDegree := by
    by_contra h
    have h0:p.totalDegree=0 := by omega
    have he:=totalDegree_eq_zero_iff_eq_C.mp h0
    have hn: MvPolynomial.coeff 0 p≠0 := fun h=>hp.ne_zero (by rw [he,h,map_zero])
    exact hp.not_unit (he ▸ (isUnit_iff_ne_zero.mpr hn).map MvPolynomial.C)
  obtain ⟨c,hc,htop⟩:=exists_real_linear_direction hp.ne_zero
  let T:=linearElimStep I c (hc 0)
  have hTi:T.IsIntegral:=linearElimStep_integral (Ideal.subset_span (mem_singleton p)) hc htop
  have hTinj:Function.Injective T := by
    apply (RingHom.injective_iff_ker_eq_bot _).mpr
    apply eq_bot_iff.mpr
    intro x hx
    have hx0:T x=0:=hx
    have hz:linearElimBaseHom I c (hc 0) x=0 := by
      apply (linearElimQuotientEquiv I c (hc 0)).injective
      simpa [T,linearElimStep] using hx0
    have hmem : Polynomial.C x∈linearElimIdeal I c (hc 0) := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      exact hz
    unfold linearElimIdeal I at hmem
    rw [Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton] at hmem
    by_contra hxn
    have hxne:x≠0:=fun h=>hxn (h ▸ Ideal.zero_mem _)
    have hC:Polynomial.C x≠0:=Polynomial.C_ne_zero.mpr hxne
    have hdvd:=Polynomial.natDegree_le_of_dvd hmem hC
    rw [linearElimEquiv_apply,(linearElim_top hc htop).1,Polynomial.natDegree_C] at hdvd
    omega
  exact (actual_integral_injective_dimension T.toRingHom hTi hTinj).trans (actual_polynomial_krullDim n)

theorem prime_factor_in_ideal {R:Type*} [CommRing R] [IsDomain R] [NormalizationMonoid R]
    [UniqueFactorizationMonoid R] (P:Ideal R) [P.IsPrime] {q:R} (h0:q≠0) (hq:q∈P) :
    ∃ p:R,Prime p ∧ p∣q ∧ p∈P := by
  let F:=UniqueFactorizationMonoid.normalizedFactors q
  have hF : F.prod∈P := by
    obtain ⟨r,hr⟩:=(UniqueFactorizationMonoid.prod_normalizedFactors h0).symm.dvd
    rw [hr]
    exact Ideal.mul_mem_right _ _ hq
  have hex : ∀ L:Multiset R,L.prod∈P→∃ p∈L,p∈P := by
    intro L
    induction L using Multiset.induction_on with
    | empty =>
      intro hL
      simp at hL
      exact False.elim (Ideal.IsPrime.ne_top inferInstance ((Ideal.eq_top_iff_one P).mpr hL))
    | cons a L ih =>
      intro hL
      rw [Multiset.prod_cons] at hL
      rcases Ideal.IsPrime.mem_or_mem inferInstance hL with h|h
      · exact ⟨a,Multiset.mem_cons_self _ _,h⟩
      · obtain ⟨p,hp,hpP⟩:=ih h
        exact ⟨p,Multiset.mem_cons_of_mem hp,hpP⟩
  obtain ⟨p,hp,hpP⟩:=hex F hF
  exact ⟨p,UniqueFactorizationMonoid.prime_of_normalized_factor p hp,
    UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hp,hpP⟩

theorem principal_minprime_contract {R S:Type*} [CommRing R] [IsDomain R]
    [NormalizationMonoid R] [UniqueFactorizationMonoid R] [CommRing S] [Algebra R S]
    [Algebra.HasGoingDown R S] {q:R} (hq:q≠0) {P:Ideal S}
    (hP:P∈(Ideal.span {algebraMap R S q}).minimalPrimes) :
    ∃ p:R,Prime p ∧ p∣q ∧ P.comap (algebraMap R S)=Ideal.span {p} := by
  haveI:P.IsPrime:=hP.1.1
  let r:=P.comap (algebraMap R S)
  haveI:r.IsPrime:=Ideal.comap_isPrime _ P
  have hqr:q∈r:=hP.1.2 (Ideal.subset_span (mem_singleton _))
  obtain ⟨p,hp,hpq,hpr⟩:=prime_factor_in_ideal r hq hqr
  let I:=Ideal.span ({p}:Set R)
  haveI:I.IsPrime:=(Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hIr:I≤r:=Ideal.span_le.mpr (by intro x hx; rw [mem_singleton_iff.mp hx]; exact hpr)
  haveI:P.LiesOver r:=⟨rfl⟩
  obtain ⟨Q,hQP,hQp,hQc⟩:=Ideal.exists_ideal_le_liesOver_of_le (p:=I) (q:=r) P hIr
  have hqI:q∈I:=Ideal.mem_span_singleton.mpr hpq
  have hqQ:algebraMap R S q∈Q:=by
    change q∈Q.under R
    rw [←Q.over_def I]
    exact hqI
  have hPQ:P≤Q:=hP.2 ⟨hQp,Ideal.span_le.mpr (by intro x hx; rw [mem_singleton_iff.mp hx]; exact hqQ)⟩ hQP
  have hQE:Q=P:=le_antisymm hQP hPQ
  refine ⟨p,hp,hpq,?_⟩
  rw [←hQE]
  exact (Q.over_def I).symm

theorem finite_normalization_minprime_dim {n k:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (g:CoordRing (k+1)→ₐ[ℂ] (CoordRing n⧸vanishingIdeal V))
    (hgi:Function.Injective g) (hgin:g.IsIntegral) {q:CoordRing (k+1)} (hq:q≠0)
    {P:Ideal (CoordRing n⧸vanishingIdeal V)} (hP:P∈(Ideal.span {g q}).minimalPrimes) :
    ringKrullDim ((CoordRing n⧸vanishingIdeal V)⧸P)=(k:WithBot ℕ∞) := by
  let R:=CoordRing (k+1)
  let S:=CoordRing n⧸vanishingIdeal V
  letI : (vanishingIdeal V).IsPrime:=hV.2
  letI : IsDomain S:=Ideal.Quotient.isDomain _
  letI : Algebra R S:=g.toRingHom.toAlgebra
  letI : IsScalarTower ℂ R S:=IsScalarTower.of_algebraMap_eq (R:=ℂ) (S:=R) (A:=S) (fun a=>(g.commutes a).symm)
  letI : NoZeroSMulDivisors R S:=(NoZeroSMulDivisors.iff_algebraMap_injective (R:=R) (A:=S)).mpr hgi
  letI : Algebra.IsIntegral R S:=⟨hgin⟩
  letI : Algebra.FiniteType R S:=Algebra.FiniteType.of_restrictScalars_finiteType ℂ R S
  letI : Module.Finite R S:=Algebra.IsIntegral.finite
  letI : Algebra.HasGoingDown R S:=actual_goingDown_integrallyClosed R S
  letI : NormalizationMonoid R:=UniqueFactorizationMonoid.normalizationMonoid
  haveI : P.IsPrime:=hP.1.1
  obtain ⟨p,hp,hpq,hcomp⟩:=principal_minprime_contract (R:=R) (S:=S) hq hP
  let f:=Ideal.quotientMap P (algebraMap R S) le_rfl
  have hfi:Function.Injective f:=algebraMap_quotient_injective
  have hfint:f.IsIntegral:=hgin.quotient
  have he:=actual_integral_injective_dimension f hfint hfi
  change ringKrullDim (S⧸P)=ringKrullDim (R⧸P.comap (algebraMap R S)) at he
  rw [he,hcomp]
  exact prime_hypersurface_dim hp

end
end R163.Actual
