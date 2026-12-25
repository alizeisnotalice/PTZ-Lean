import R163.ActualProjectiveFiniteSets

/-! Exact B₁B₂ bound for any two nonzero bivariate polynomials with
finite common complex zero set, without a primality premise. This is
a reusable additional step toward nonproper higher-dimensional affine
Bézout, not a proof of that entire theorem. -/
namespace R163.Actual
open Set Ideal MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

theorem plane_prime_zeros_infinite {p:CoordRing 2} (hp:Prime p):
    ({x:ComplexCoords 2 | MvPolynomial.eval x p=0}:Set (ComplexCoords 2)).Infinite := by
  let V:Set (ComplexCoords 2):={x|MvPolynomial.eval x p=0}
  have hV:V=zeroLocus (Ideal.span {p}):=by
    rw [zeroLocus_span]
    ext x;simp [V]
  have hI:(Ideal.span {p}).IsPrime:=(Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hvan:vanishingIdeal V=Ideal.span {p}:=by
    rw [hV]
    letI:(Ideal.span {p}).IsPrime:=hI
    exact MvPolynomial.IsPrime.vanishingIdeal_zeroLocus _
  have hVir:IsIrreducibleAlgebraic V:=⟨hV.symm ▸ actual_zeroLocus_algebraic _,hvan.symm ▸ hI⟩
  have hd:complexDimension V=(1:WithBot ℕ∞):=by
    change ringKrullDim (CoordRing 2⧸vanishingIdeal V)=_
    rw [hvan]
    exact prime_hypersurface_dim hp
  have hd':complexDimension V=((1:ℕ):WithBot ℕ∞):=by simpa using hd
  obtain ⟨g,M,hgi,hgin,hg⟩:=actual_exact_linear_normalization hVir hd'
  have hsurj:=linearNormalization_surjective hVir.1 g M hg hgin hgi
  haveI:Infinite (ComplexCoords 1):=Infinite.of_injective (fun a:ℂ=>fun _:Fin 1=>a) (fun a b h=>congrFun h 0)
  intro hfin
  have H: (univ:Set (ComplexCoords 1)).Finite:=hsurj ▸ hfin.image _
  exact Set.infinite_univ H

theorem finite_plane_common_zeros_factor_not_dvd {p q r:CoordRing 2}
    (hr:Prime r) (hrp:r∣p)
    (hf:({x:ComplexCoords 2|MvPolynomial.eval x p=0∧MvPolynomial.eval x q=0}:Set (ComplexCoords 2)).Finite):
    ¬r∣q := by
  intro hrq
  have hs:{x:ComplexCoords 2|MvPolynomial.eval x r=0}⊆{x:ComplexCoords 2|MvPolynomial.eval x p=0∧MvPolynomial.eval x q=0}:=by
    intro x hx
    obtain ⟨u,hu⟩:=hrp
    obtain ⟨v,hv⟩:=hrq
    have hh:MvPolynomial.eval x r=0:=hx
    simp [hu,hv,hh]
  exact plane_prime_zeros_infinite hr (hf.subset hs)

theorem totalDegree_multiset_prod {L:Multiset (CoordRing 2)}
    (hn:∀ p∈L,p≠0):L.prod.totalDegree=(L.map MvPolynomial.totalDegree).sum:=by
  induction L using Multiset.induction_on with
  | empty=>simp
  | cons a L ih=>
    have ha:a≠0:=hn a (Multiset.mem_cons_self _ _)
    have hL:∀ p∈L,p≠0:=fun p hp=>hn p (Multiset.mem_cons_of_mem hp)
    rw [Multiset.prod_cons,totalDegree_mul_of_isDomain ha (Multiset.prod_ne_zero (fun h=>hL 0 h rfl)),
      Multiset.map_cons,Multiset.sum_cons,ih hL]

/-- Full sharp product degree bound for any finite common zero set of
two nonzero actual complex bivariate polynomials. -/
theorem actual_plane_bezout_finite {p q:CoordRing 2} (hp:p≠0) (hq:q≠0)
    (hf:({x:ComplexCoords 2|MvPolynomial.eval x p=0∧MvPolynomial.eval x q=0}:Set (ComplexCoords 2)).Finite):
    ({x:ComplexCoords 2|MvPolynomial.eval x p=0∧MvPolynomial.eval x q=0}:Set (ComplexCoords 2)).ncard≤p.totalDegree*q.totalDegree := by
  classical
  let S:Set (ComplexCoords 2):={x|MvPolynomial.eval x p=0∧MvPolynomial.eval x q=0}
  let F:=hf.toFinset
  letI:NormalizationMonoid (CoordRing 2):=UniqueFactorizationMonoid.normalizationMonoid
  let L:=UniqueFactorizationMonoid.normalizedFactors p
  let R:=L.toFinset
  have hprime:∀ r∈R,Prime r:=fun r hr=>UniqueFactorizationMonoid.prime_of_normalized_factor r (Multiset.mem_toFinset.mp hr)
  have hdvd:∀ r∈R,r∣p:=fun r hr=>UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hr)
  let T (r:CoordRing 2):Finset (ComplexCoords 2):=F.filter (fun x=>MvPolynomial.eval x r=0)
  have hcover:F⊆R.biUnion T:=by
    intro x hx
    have hs:x∈S:=hf.mem_toFinset.mp hx
    have hpx:MvPolynomial.eval x p=0:=hs.1
    obtain ⟨u,he⟩:=UniqueFactorizationMonoid.prod_normalizedFactors hp
    have hL:MvPolynomial.eval x L.prod=0:=by
      -- Associated normalized factor product and p have the same zero locus.
      have H:=congrArg (MvPolynomial.eval x) he
      simp only [map_mul,hpx] at H
      exact (mul_eq_zero.mp H).resolve_right ((u.isUnit.map (MvPolynomial.eval x)).ne_zero)
    rw [map_multiset_prod,Multiset.prod_eq_zero_iff,Multiset.mem_map] at hL
    obtain ⟨r,hr,hzero⟩:=hL
    have hrR:r∈R:=Multiset.mem_toFinset.mpr hr
    exact Finset.mem_biUnion.mpr ⟨r,hrR,Finset.mem_filter.mpr ⟨hx,hzero⟩⟩
  have hT:∀ r∈R,(T r).card≤r.totalDegree*q.totalDegree:=by
    intro r hr
    apply actual_plane_bezout (hprime r hr) hq (finite_plane_common_zeros_factor_not_dvd (hprime r hr) (hdvd r hr) hf) (T r)
    intro x hx
    have H:=Finset.mem_filter.mp hx
    exact ⟨H.2,(hf.mem_toFinset.mp H.1).2⟩
  have hsum:(∑ r∈R,r.totalDegree)≤p.totalDegree:=by
    have hL:∀ r∈L,r≠0:=fun r hr=>(UniqueFactorizationMonoid.prime_of_normalized_factor r hr).ne_zero
    have hprod:=totalDegree_multiset_prod hL
    have hassoc:=UniqueFactorizationMonoid.prod_normalizedFactors hp
    obtain ⟨u,he⟩:=hassoc
    have hLne:L.prod≠0:=Multiset.prod_ne_zero (fun h=>hL 0 h rfl)
    have hd:L.prod.totalDegree≤p.totalDegree:=by
      rw [←he,totalDegree_mul_of_isDomain hLne u.ne_zero]
      exact Nat.le_add_right _ _
    apply le_trans _ hd
    rw [hprod]
    change ((L.dedup).map MvPolynomial.totalDegree).sum≤(L.map MvPolynomial.totalDegree).sum
    obtain ⟨S',hS'⟩:=Multiset.le_iff_exists_add.mp (Multiset.dedup_le L)
    have HH:=congrArg (fun M:Multiset (CoordRing 2)=>(M.map MvPolynomial.totalDegree).sum) hS'
    change (L.map MvPolynomial.totalDegree).sum=((L.dedup+S').map MvPolynomial.totalDegree).sum at HH
    rw [Multiset.map_add,Multiset.sum_add] at HH
    rw [HH]
    exact Nat.le_add_right _ _

  rw [Set.ncard_eq_toFinset_card S hf]
  calc
    F.card≤(R.biUnion T).card:=Finset.card_le_card hcover
    _≤∑ r∈R,(T r).card:=Finset.card_biUnion_le
    _≤∑ r∈R,r.totalDegree*q.totalDegree:=Finset.sum_le_sum hT
    _=(∑ r∈R,r.totalDegree)*q.totalDegree:=by rw [Finset.sum_mul]
    _≤_:=Nat.mul_le_mul_right _ hsum

end
end R163.Actual
