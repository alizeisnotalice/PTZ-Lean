import R163.ActualProjectiveCenter
import R163.ActualWallPurityGeometry
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem

/-! Actual irreducible components of an arbitrary proper principal cut
have pure codimension one, rather than merely a dimension upper bound. -/
namespace R163.Actual
open Set Ideal MvPolynomial
open scoped BigOperators Topology
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 250000

theorem finite_normalization_arbitrary_minprime_dim {n k:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V)
    (g:CoordRing (k+1)→ₐ[ℂ] (CoordRing n⧸vanishingIdeal V))
    (hgi:Function.Injective g) (hgin:g.IsIntegral)
    {F:CoordRing n⧸vanishingIdeal V} (hF:F≠0)
    {P:Ideal (CoordRing n⧸vanishingIdeal V)} (hP:P∈(Ideal.span {F}).minimalPrimes) :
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
  have hP0:P≠⊥:=by
    intro he
    have hFmem:=hP.1.2 (Ideal.subset_span (mem_singleton F))
    rw [he,Ideal.mem_bot] at hFmem
    exact hF hFmem
  let q:=P.comap (algebraMap R S)
  haveI:q.IsPrime:=Ideal.comap_isPrime _ _
  have hq0:q≠⊥:=by
    have hlt:(⊥:Ideal S)<P:=bot_lt_iff_ne_bot.mpr hP0
    have hcomp:=integral_comap_strictMono (algebraMap R S) hgin
      (show (⟨⊥,Ideal.bot_prime⟩:PrimeSpectrum S)<⟨P,hP.1.1⟩ from hlt)
    change (⊥:Ideal S).comap (algebraMap R S)<q at hcomp
    rw [←RingHom.ker_eq_comap_bot,(RingHom.injective_iff_ker_eq_bot (algebraMap R S)).mp hgi] at hcomp
    exact bot_lt_iff_ne_bot.mp hcomp
  obtain ⟨p,hpq,hp⟩:= (show q.IsPrime from inferInstance).exists_mem_prime_of_ne_bot hq0
  let L:=Ideal.span ({p}:Set R)
  haveI:L.IsPrime:=(Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hL0:L≠⊥:=by
    intro he
    have hmem:p∈L:=Ideal.subset_span (mem_singleton _)
    rw [he,Ideal.mem_bot] at hmem
    exact hp.ne_zero hmem
  have hLq:L≤q:=Ideal.span_le.mpr (singleton_subset_iff.mpr hpq)
  have heq:q=L:=by
    by_cases hne:q=L
    · exact hne
    exfalso
    have hlt:L<q:=lt_of_le_of_ne hLq (Ne.symm hne)
    haveI:P.LiesOver q:=⟨rfl⟩
    obtain ⟨P',hP'lt,hP'prime,hP'over⟩:=Ideal.exists_ideal_lt_liesOver_of_lt (R:=R) (S:=S) (p:=L) (q:=q) P hlt
    haveI:P'.IsPrime:=hP'prime
    haveI:P'.LiesOver L:=hP'over
    have hP'0:P'≠⊥:=by
      intro he
      have H: P'.comap (algebraMap R S)=L:=(P'.over_def L).symm
      rw [he,←RingHom.ker_eq_comap_bot,(RingHom.injective_iff_ker_eq_bot (algebraMap R S)).mp hgi] at H
      exact hL0 H.symm
    have h1:P.height≤1:=Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP
    have h2:P'.height<1:=(Ideal.height_le_iff.mp h1) _ hP'prime hP'lt
    letI:(⊥:Ideal S).IsPrime:=Ideal.bot_prime
    have H:=Ideal.primeHeight_add_one_le_of_lt (I:=(⊥:Ideal S)) (J:=P') (bot_lt_iff_ne_bot.mpr hP'0)
    rw [←Ideal.height_eq_primeHeight,←Ideal.height_eq_primeHeight] at H
    exact (not_le_of_gt h2) ((show (1:ℕ∞)≤(⊥:Ideal S).height+1 from by exact le_add_of_nonneg_left (zero_le _)).trans H)
  let f:=Ideal.quotientMap P (algebraMap R S) le_rfl
  have hfi:Function.Injective f:=algebraMap_quotient_injective
  have hfint:f.IsIntegral:=hgin.quotient
  have he:=actual_integral_injective_dimension f hfint hfi
  change ringKrullDim (S⧸P)=ringKrullDim (R⧸q) at he
  rw [he,heq]
  exact prime_hypersurface_dim hp

theorem actual_arbitrary_cut_pure_cover {n k:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=((k+1:ℕ):WithBot ℕ∞))
    (F:CoordRing n) (hF:F∉vanishingIdeal V) :
    ∃ (m:ℕ) (W:Fin m→Set (ComplexCoords n)),
      V∩{x|MvPolynomial.eval x F=0}=⋃ i,W i ∧
      ∀ i,IsIrreducibleAlgebraic (W i) ∧ complexDimension (W i)=(k:WithBot ℕ∞) ∧
        ∀ j:Fin m,i≠j→¬W i⊆W j := by
  let I:=vanishingIdeal V
  let S:=CoordRing n⧸I
  obtain ⟨M,hMU,g,hgi,hgin,hg⟩:=actual_normalization_dense n (k+1) hV hd univ isOpen_univ ⟨0,mem_univ _⟩
  let J:=Ideal.span ({Ideal.Quotient.mk I F}:Set S)
  let f:=Ideal.Quotient.mk I
  have hFQ:Ideal.Quotient.mk I F≠0:=fun h=>hF (Ideal.Quotient.eq_zero_iff_mem.mp h)
  let hfin:=Ideal.finite_minimalPrimes_of_isNoetherianRing S J
  let T:=hfin.toFinset
  let P:=fun i:Fin T.card=>(T.equivFin.symm i).val
  let W:=fun i:Fin T.card=>zeroLocus ((P i).comap f)
  have hP:∀ i,P i∈J.minimalPrimes:=fun i=>hfin.mem_toFinset.mp (T.equivFin.symm i).2
  have hW:V∩{x|MvPolynomial.eval x F=0}=zeroLocus (J.comap f):=by
    rw [show J=(span ({F}:Set (CoordRing n))).map f by simp [J,f,Ideal.map_span],Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ←RingHom.ker_eq_comap_bot,Ideal.mk_ker]
    ext x
    constructor
    · rintro ⟨hx,hFx⟩
      have h1:span {F}≤vanishingIdeal ({x}:Set (ComplexCoords n)):=Ideal.span_le.mpr (by
        intro p hp
        rw [mem_singleton_iff.mp hp]
        change F∈vanishingIdeal ({x}:Set (ComplexCoords n))
        rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
        exact hFx)
      have h2:I≤vanishingIdeal ({x}:Set (ComplexCoords n)):=vanishingIdeal_anti_mono (singleton_subset_iff.mpr hx)
      exact zeroLocus_anti_mono (sup_le h1 h2) (zeroLocus_vanishingIdeal_le {x} (mem_singleton x))
    · intro hx
      have hVx:x∈zeroLocus I:=zeroLocus_anti_mono le_sup_right hx
      have hFx:x∈zeroLocus (span ({F}:Set (CoordRing n))):=zeroLocus_anti_mono le_sup_left hx
      exact ⟨hV.1.symm ▸ hVx,hFx F (Ideal.subset_span (mem_singleton F))⟩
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
      exact finite_normalization_arbitrary_minprime_dim hV g hgi hgin hFQ (hP i)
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


theorem actual_cut_point_dimension_lower {n d:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(d:WithBot ℕ∞))
    (F:CoordRing n) {x:ComplexCoords n} (hx:x∈V) (hFx:MvPolynomial.eval x F=0):
    ∃ (W:Set (ComplexCoords n)) (e:ℕ), IsIrreducibleAlgebraic W ∧
      x∈W ∧ W⊆V∩{z|MvPolynomial.eval z F=0} ∧ complexDimension W=(e:WithBot ℕ∞) ∧ d-1≤e := by
  by_cases hF:F∈vanishingIdeal V
  · exact ⟨V,d,hV,hx,fun y hy=>⟨hy,hF y hy⟩,hd,Nat.sub_le _ _⟩
  · cases d with
    | zero =>
      let J:=vanishingIdeal V ⊔ Ideal.span {F}
      have he:V∩{z|MvPolynomial.eval z F=0}=zeroLocus J:=by
        ext z
        constructor
        · rintro ⟨hz,hFz⟩
          have h1:Ideal.span {F}≤vanishingIdeal ({z}:Set (ComplexCoords n)):=Ideal.span_le.mpr (by
            intro a ha
            rw [mem_singleton_iff.mp ha]
            change F∈vanishingIdeal ({z}:Set (ComplexCoords n))
            rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
            exact hFz)
          exact zeroLocus_anti_mono (sup_le (vanishingIdeal_anti_mono (singleton_subset_iff.mpr hz)) h1)
            (zeroLocus_vanishingIdeal_le {z} (mem_singleton z))
        · intro hz
          exact ⟨hV.1.symm ▸ zeroLocus_anti_mono le_sup_left hz,zeroLocus_anti_mono le_sup_right hz F (Ideal.subset_span (mem_singleton F))⟩
      have hAlg:IsAlgebraic (V∩{z|MvPolynomial.eval z F=0}):=he ▸ actual_zeroLocus_algebraic J
      obtain ⟨m,W,e,he,hWe⟩:=actual_finite_irred_cover hAlg
      obtain ⟨i,hi⟩:=mem_iUnion.mp (he ▸ (show x∈V∩{z|MvPolynomial.eval z F=0} from ⟨hx,hFx⟩))
      refine ⟨W i,e i,(hWe i).1,hi,?_,(hWe i).2.1,Nat.zero_le _⟩
      intro z hz
      rw [he]
      exact mem_iUnion.mpr ⟨i,hz⟩
    | succ d =>
      obtain ⟨m,W,hW,hWi⟩:=actual_arbitrary_cut_pure_cover hV hd F hF
      obtain ⟨i,hi⟩:=mem_iUnion.mp (hW ▸ (show x∈V∩{z|MvPolynomial.eval z F=0} from ⟨hx,hFx⟩))
      refine ⟨W i,d,(hWi i).1,hi,?_,(hWi i).2.1,by omega⟩
      intro z hz
      rw [hW]
      exact mem_iUnion.mpr ⟨i,hz⟩

theorem actual_finite_cuts_point_dimension_lower {n d:ℕ} {V:Set (ComplexCoords n)}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(d:WithBot ℕ∞))
    (L:List (CoordRing n)) {x:ComplexCoords n} (hx:x∈V)
    (hL:∀ F∈L,MvPolynomial.eval x F=0):
    ∃ (W:Set (ComplexCoords n)) (e:ℕ), IsIrreducibleAlgebraic W ∧
      x∈W ∧ W⊆V ∧ (∀ z∈W,∀ F∈L,MvPolynomial.eval z F=0) ∧
      complexDimension W=(e:WithBot ℕ∞) ∧ d-L.length≤e := by
  induction L generalizing V d with
  | nil => exact ⟨V,d,hV,hx,le_rfl,by simp,hd,by simp⟩
  | cons F L ih =>
    obtain ⟨U,e,hU,hxU,hUV,he,hde⟩:=actual_cut_point_dimension_lower hV hd F hx (hL F (by simp))
    obtain ⟨W,f,hW,hxW,hWU,hWL,hf,hef⟩:=ih hU he hxU
      (fun Q hQ=>hL Q (List.mem_cons_of_mem _ hQ))
    refine ⟨W,f,hW,hxW,hWU.trans (hUV.trans inter_subset_left),?_,hf,?_⟩
    · intro z hz Q hQ
      rcases List.mem_cons.mp hQ with rfl|hQ
      · exact (hUV (hWU hz)).2
      · exact hWL z hz Q hQ
    · simp only [List.length_cons]
      omega

end
end R163.Actual
