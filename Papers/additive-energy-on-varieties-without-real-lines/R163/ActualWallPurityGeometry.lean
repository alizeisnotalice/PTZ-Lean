import R163.ActualPureWall

/-! The actual set-theoretic wall of the chosen finite linear normalization
is the finite union of its genuine pure codimension-one prime components.
This is stronger than a dimension inequality, not a degree-sum theorem. -/
namespace R163.Actual
open Set Ideal MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000

theorem normalization_aeval_eq {n k:ℕ} {V:Set (ComplexCoords n)}
    (g:CoordRing k→ₐ[ℂ](CoordRing n⧸vanishingIdeal V)) (M:Fin k→RealCoords n)
    (hg:∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i)))
    (Q:CoordRing k) : g Q=Ideal.Quotient.mk _ (realLinearPullback M Q) := by
  have H:g=(Ideal.Quotient.mkₐ ℂ (vanishingIdeal V)).comp (MvPolynomial.aeval (fun i=>realLinearForm (M i))) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,MvPolynomial.aeval_X]
    exact hg i
  exact congrArg (fun f:CoordRing k→ₐ[ℂ](CoordRing n⧸vanishingIdeal V)=>f Q) H

theorem prime_quotient_comap_dimension {n:ℕ} (I:Ideal (CoordRing n)) (P:Ideal (CoordRing n⧸I))
    (hP:P.IsPrime) :
    ringKrullDim (CoordRing n⧸P.comap (Ideal.Quotient.mk I))=
      ringKrullDim ((CoordRing n⧸I)⧸P) := by
  let f:CoordRing n→+*((CoordRing n⧸I)⧸P):=(Ideal.Quotient.mk P).comp (Ideal.Quotient.mk I)
  have hf:Function.Surjective f:=Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
  have he:RingHom.ker f=P.comap (Ideal.Quotient.mk I) := by
    ext x
    change Ideal.Quotient.mk P (Ideal.Quotient.mk I x)=0 ↔ Ideal.Quotient.mk I x∈P
    exact Ideal.Quotient.eq_zero_iff_mem
  rw [←he]
  exact ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hf)

theorem wall_zeroLocus_comap {n k:ℕ} {V:Set (ComplexCoords n)} (hV:IsAlgebraic V)
    (g:CoordRing k→ₐ[ℂ](CoordRing n⧸vanishingIdeal V)) (M:Fin k→RealCoords n)
    (hg:∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i))) (q:MvPolynomial (Fin k) ℝ) :
    actualWall V (complexMatrixProjection M) q=
      zeroLocus ((Ideal.span {g (MvPolynomial.map Complex.ofRealHom q)}).comap (Ideal.Quotient.mk (vanishingIdeal V))) := by
  let I:=vanishingIdeal V
  let F:=realLinearPullback M (MvPolynomial.map Complex.ofRealHom q)
  let J:=Ideal.span ({g (MvPolynomial.map Complex.ofRealHom q)}:Set (CoordRing n⧸I))
  have hgq:g (MvPolynomial.map Complex.ofRealHom q)=Ideal.Quotient.mk I F:=normalization_aeval_eq g M hg _
  have hJ:J=(Ideal.span ({F}:Set (CoordRing n))).map (Ideal.Quotient.mk I) := by
    unfold J
    rw [Ideal.map_span,Set.image_singleton,hgq]
  have hpre:J.comap (Ideal.Quotient.mk I)=Ideal.span {F}⊔I := by
    rw [hJ,Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,←RingHom.ker_eq_comap_bot,Ideal.mk_ker]
  change actualWall V (complexMatrixProjection M) q=zeroLocus (J.comap (Ideal.Quotient.mk I))
  rw [hpre]
  ext x
  change x∈V ∧ MvPolynomial.eval (complexMatrixProjection M x) (MvPolynomial.map Complex.ofRealHom q)=0 ↔
    x∈zeroLocus (Ideal.span {F}⊔I)
  rw [←realLinearPullback_eval]
  change x∈V ∧ MvPolynomial.eval x F=0 ↔ _
  constructor
  · rintro ⟨hx,hFx⟩
    have h1:Ideal.span {F}≤vanishingIdeal ({x}:Set (ComplexCoords n)):=Ideal.span_le.mpr (by
      intro p hp
      rw [mem_singleton_iff.mp hp]
      change F∈vanishingIdeal {x}
      rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
      exact hFx)
    have h2:I≤vanishingIdeal ({x}:Set (ComplexCoords n)):=vanishingIdeal_anti_mono (singleton_subset_iff.mpr hx)
    exact zeroLocus_anti_mono (sup_le h1 h2) (zeroLocus_vanishingIdeal_le {x} (mem_singleton x))
  · intro hx
    have hVx : x∈zeroLocus I := zeroLocus_anti_mono le_sup_right hx
    have hFx : x∈zeroLocus (Ideal.span ({F}:Set (CoordRing n))) := zeroLocus_anti_mono le_sup_left hx
    exact ⟨hV.symm ▸ hVx,hFx F (Ideal.subset_span (mem_singleton F))⟩

theorem actual_wall_pure_cover {n k:ℕ} {V:Set (ComplexCoords n)} (hV:IsIrreducibleAlgebraic V)
    (g:CoordRing (k+1)→ₐ[ℂ](CoordRing n⧸vanishingIdeal V)) (M:Fin (k+1)→RealCoords n)
    (hgi:Function.Injective g) (hgin:g.IsIntegral)
    (hg:∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i)))
    (q:MvPolynomial (Fin (k+1)) ℝ) (hq:q≠0) :
    ∃ (m:ℕ) (W:Fin m→Set (ComplexCoords n)),
      actualWall V (complexMatrixProjection M) q=⋃ i,W i ∧
      ∀ i,IsIrreducibleAlgebraic (W i) ∧ complexDimension (W i)=(k:WithBot ℕ∞) ∧
        ∀ j:Fin m,i≠j→¬W i⊆W j := by
  let I:=vanishingIdeal V
  let S:=CoordRing n⧸I
  let Q:=MvPolynomial.map Complex.ofRealHom q
  have hQ:Q≠0 := fun h=>hq (MvPolynomial.map_injective _ Complex.ofReal_injective (by simpa [Q] using h))
  let J:=Ideal.span ({g Q}:Set S)
  let f:=Ideal.Quotient.mk I
  let hfin:=Ideal.finite_minimalPrimes_of_isNoetherianRing S J
  let T:=hfin.toFinset
  let P:=fun i:Fin T.card=>(T.equivFin.symm i).val
  let W:=fun i:Fin T.card=>zeroLocus ((P i).comap f)
  have hP:∀ i,P i∈J.minimalPrimes:=fun i=>hfin.mem_toFinset.mp (T.equivFin.symm i).2
  have hW:actualWall V (complexMatrixProjection M) q=zeroLocus (J.comap f):=wall_zeroLocus_comap hV.1 g M hg q
  refine ⟨T.card,W,?_,?_⟩
  · rw [hW]
    ext x
    constructor
    · intro hx
      let K:=vanishingIdeal ({x}:Set (ComplexCoords n))
      haveI : K.IsMaximal:=vanishingIdeal_singleton_isMaximal
      have hJK:J.comap f≤K:=fun p hp=>by
        rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
        exact hx p hp
      have hIK : I≤K := by
        apply le_trans _ hJK
        intro a ha
        change f a∈J
        rw [show f a=0 from Ideal.Quotient.eq_zero_iff_mem.mpr ha]
        exact J.zero_mem
      let K':=K.map f
      haveI : K'.IsPrime:=Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [Ideal.mk_ker];exact hIK)
      have hK' : K'.comap f=K:=by
        unfold K'
        rw [Ideal.comap_map_of_surjective f Ideal.Quotient.mk_surjective,←RingHom.ker_eq_comap_bot,Ideal.mk_ker,sup_eq_left.mpr hIK]
      have hJK':J≤K' := by
        intro z hz
        obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective z
        exact Ideal.mem_map_of_mem f (hJK hz)
      obtain ⟨P',hP',hPK⟩:=Ideal.exists_minimalPrimes_le hJK'
      let i:=T.equivFin ⟨P',hfin.mem_toFinset.mpr hP'⟩
      have he:P i=P':=by simp [P,i]
      apply mem_iUnion.mpr
      refine ⟨i,?_⟩
      change x∈zeroLocus ((P i).comap f)
      rw [he]
      apply zeroLocus_anti_mono (Ideal.comap_mono hPK)
      rw [hK']
      exact zeroLocus_vanishingIdeal_le {x} (mem_singleton x)
    · intro hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      exact zeroLocus_anti_mono (Ideal.comap_mono ((hP i).1.2)) hi
  · intro i
    haveI:(P i).IsPrime:=(hP i).1.1
    haveI:((P i).comap f).IsPrime:=Ideal.comap_isPrime f _
    have hi : vanishingIdeal (W i)=(P i).comap f := MvPolynomial.IsPrime.vanishingIdeal_zeroLocus _
    refine ⟨⟨actual_zeroLocus_algebraic _,hi.symm ▸ inferInstance⟩,?_,?_⟩
    · change ringKrullDim (CoordRing n⧸vanishingIdeal (W i))=_
      rw [hi,prime_quotient_comap_dimension I (P i) (hP i).1.1]
      exact finite_normalization_minprime_dim hV g hgi hgin hQ (hP i)
    · intro j hij he
      have hsub:=vanishingIdeal_anti_mono he
      haveI:(P j).IsPrime:=(hP j).1.1
      rw [hi,MvPolynomial.IsPrime.vanishingIdeal_zeroLocus _] at hsub
      have hcomp:P j≤P i:=by
        intro z hz
        obtain ⟨a,rfl⟩:=Ideal.Quotient.mk_surjective z
        exact hsub hz
      have heq:P i=P j:=le_antisymm ((hP i).2 (hP j).1 hcomp) hcomp
      apply hij
      apply T.equivFin.symm.injective
      exact Subtype.ext heq

end
end R163.Actual
