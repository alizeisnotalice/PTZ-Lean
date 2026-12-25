import R163.ActualProjection
import Mathlib.RingTheory.UniqueFactorizationDomain.Ideal

namespace R163.Actual
open Set MvPolynomial Ideal RingHom Polynomial
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

/-- Any nonzero proper ideal in n+1 complex coordinates has quotient
dimension at most n, by actual linear monic elimination. -/
theorem quotient_nonzero_dimension_le {n : ℕ} {I : Ideal (CoordRing (n+1))} (hI : I≠⊥) :
    ringKrullDim (CoordRing (n+1)⧸I)≤(n:WithBot ℕ∞) := by
  obtain ⟨p,hp,hpn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨c,hc,htop⟩ := exists_real_linear_direction hpn
  have H := actual_ringKrullDim_le_of_integral (linearElimStep I c (hc 0)).toRingHom
    (linearElimStep_integral hp hc htop)
  rw [actual_polynomial_krullDim] at H
  exact H

/-- Strict quotient of a genuine prime ideal adds at least one to the
Krull dimension, without assumptions on heights or generic points. -/
theorem strict_prime_quotient_drop {n : ℕ} {I J : Ideal (CoordRing n)}
    (hI : I.IsPrime) (hIJ : I<J) :
    ringKrullDim (CoordRing n⧸J)+1≤ringKrullDim (CoordRing n⧸I) := by
  obtain ⟨p,hpJ,hpI⟩ := (SetLike.lt_iff_le_and_exists.mp hIJ).2
  letI : I.IsPrime := hI
  letI : IsDomain (CoordRing n⧸I) := Ideal.Quotient.isDomain I
  let q := Ideal.Quotient.factor hIJ.le
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨Ideal.Quotient.mk I a,rfl⟩
  have hpn : Ideal.Quotient.mk I p≠0 := fun h=>hpI (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hpq : q (Ideal.Quotient.mk I p)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr hpJ
  exact ringKrullDim_succ_le_of_surjective q hq (mem_nonZeroDivisors_of_ne_zero hpn) hpq

/-- The actual affine codimension-one prime is principal with irreducible
generator. It follows without an unproved height/dimension formula. -/
theorem codim_one_prime_principal {n : ℕ} {I : Ideal (CoordRing (n+1))}
    (hI : I.IsPrime) (hd : ringKrullDim (CoordRing (n+1)⧸I)=(n:WithBot ℕ∞)) :
    ∃ p : CoordRing (n+1), Prime p ∧ I=Ideal.span {p} := by
  have hnez : I≠⊥ := by
    intro h
    have he := ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot (CoordRing (n+1)))
    rw [actual_polynomial_krullDim] at he
    rw [h,he] at hd
    have hbad : n+1=n := by exact_mod_cast hd
    omega
  obtain ⟨p,hp,hpp⟩ := hI.exists_mem_prime_of_ne_bot hnez
  let J : Ideal (CoordRing (n+1)) := Ideal.span {p}
  have hJ : J.IsPrime := (Ideal.span_singleton_prime hpp.ne_zero).2 hpp
  have hJI : J≤I := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp)
  refine ⟨p,hpp,?_⟩
  change I=J
  by_contra hne
  have hnJ : J≠⊥ := by
    intro he
    have hp' : p∈J := Ideal.subset_span (mem_singleton p)
    rw [he,Ideal.mem_bot] at hp'
    exact hpp.ne_zero hp'
  have hdrop := strict_prime_quotient_drop hJ (lt_of_le_of_ne hJI (Ne.symm hne))
  have H := hdrop.trans (quotient_nonzero_dimension_le hnJ)
  rw [hd,←Nat.cast_succ] at H
  have H' : n+1≤n := by exact_mod_cast H
  omega
theorem integral_linear_image_eq_kernelZeroLocus {n s : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsAlgebraic V)
    (g : CoordRing s→ₐ[ℂ] (CoordRing n ⧸ vanishingIdeal V)) (M : Fin s→RealCoords n)
    (hg : ∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i)))
    (hi : g.IsIntegral) :
    (complexMatrixProjection M) '' V=zeroLocus (RingHom.ker g.toRingHom) := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩ p hp
    have h := normalization_eval g M hg hx
    rw [←h,RingHom.comp_apply]
    have hz : g p=0 := hp
    change evaluationOnVariety V x hx (g p)=0
    rw [hz,map_zero]
  intro z hz
  let I := vanishingIdeal V
  let f := g.toRingHom
  letI := f.toAlgebra
  letI : Algebra.IsIntegral (CoordRing s) (CoordRing n ⧸ I) := ⟨hi⟩
  let m := vanishingIdeal ({z}:Set (ComplexCoords s))
  letI : m.IsMaximal := vanishingIdeal_singleton_isMaximal
  have hk : RingHom.ker f ≤ m := by
    intro p hp
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
    exact hz p hp
  obtain ⟨Q,hQ,hQc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral m (show RingHom.ker (algebraMap (CoordRing s) (CoordRing n⧸I)) ≤ m from hk)
  letI : Q.IsMaximal := hQ
  let Q' := Ideal.comap (Ideal.Quotient.mk I) Q
  have hQ' : Q'.IsMaximal := Ideal.comap_isMaximal_of_surjective _ Ideal.Quotient.mk_surjective
  obtain ⟨x,hx⟩ := (MvPolynomial.isMaximal_iff_eq_vanishingIdeal_singleton Q').1 hQ'
  have hxV : x∈V := by
    rw [hV]
    intro p hp
    have hpQ : p∈Q' := by change Ideal.Quotient.mk I p∈Q; rw [Ideal.Quotient.eq_zero_iff_mem.mpr hp]; exact Q.zero_mem
    rw [hx,MvPolynomial.mem_vanishingIdeal_singleton_iff] at hpQ
    exact hpQ
  refine ⟨x,hxV,?_⟩
  funext i
  have hmem : MvPolynomial.X i-MvPolynomial.C (z i)∈m := by
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
    simp
  have hmem' : f (MvPolynomial.X i-MvPolynomial.C (z i))∈Q := by
    change MvPolynomial.X i-MvPolynomial.C (z i)∈Ideal.comap f Q
    change Ideal.comap f Q=m at hQc
    rwa [hQc]
  have hconst : g (MvPolynomial.C (z i))=Ideal.Quotient.mk I (MvPolynomial.C (z i)) := by
    rw [MvPolynomial.algHom_C]
    rfl
  have hmem'' : realLinearForm (M i)-MvPolynomial.C (z i)∈Q' := by
    change Ideal.Quotient.mk I _∈Q
    change g (MvPolynomial.X i-MvPolynomial.C (z i))∈Q at hmem'
    rw [map_sub,hg,hconst,←map_sub] at hmem'
    exact hmem'
  rw [hx,MvPolynomial.mem_vanishingIdeal_singleton_iff,map_sub,realLinearForm_eval,MvPolynomial.eval_C,sub_eq_zero] at hmem''
  exact hmem''


/-- Extend the finite real-linear normalization by one real linear row.
Its image is an affine irreducible hypersurface (including the case of
a linear equation). Integrality of the original map is preserved. -/
theorem integral_extension_image_hypersurface {n k : ℕ} {V : Set (ComplexCoords n)}
    (hV : IsIrreducibleAlgebraic V) (hd : complexDimension V=(k:WithBot ℕ∞))
    (g : CoordRing k→ₐ[ℂ] (CoordRing n⧸vanishingIdeal V)) (M : Fin k→RealCoords n)
    (hg : ∀ i,g (MvPolynomial.X i)=Ideal.Quotient.mk _ (realLinearForm (M i)))
    (hi : g.IsIntegral) (a : RealCoords n) :
    ∃ p : CoordRing (k+1),Prime p∧(complexMatrixProjection (Fin.cons a M)) '' V={z | MvPolynomial.eval z p=0} := by
  let I := vanishingIdeal V
  letI : I.IsPrime := hV.2
  letI : IsDomain (CoordRing n⧸I) := Ideal.Quotient.isDomain I
  let W : Fin (k+1) → RealCoords n := Fin.cons a M
  let f : CoordRing (k+1)→ₐ[ℂ] (CoordRing n⧸I) := MvPolynomial.aeval (fun i=>Ideal.Quotient.mk I (realLinearForm (W i)))
  have hf (i : Fin (k+1)) : f (MvPolynomial.X i)=Ideal.Quotient.mk I (realLinearForm (W i)) := by simp [f]
  have hcomp : f.comp (MvPolynomial.rename (@Fin.succ k))=g := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,MvPolynomial.rename_X,hf,hg]
    rfl
  have hfi : f.IsIntegral := by
    have H : (f.comp (MvPolynomial.rename (@Fin.succ k))).IsIntegral := by rw [hcomp]; exact hi
    exact H.tower_top (MvPolynomial.rename (R:=ℂ) (@Fin.succ k)).toRingHom f.toRingHom
  let J := RingHom.ker f
  have hJ : J.IsPrime := by
    change (RingHom.ker f.toRingHom).IsPrime
    rw [RingHom.ker_eq_comap_bot]
    letI : (⊥ : Ideal (CoordRing n⧸I)).IsPrime := Ideal.bot_prime
    exact Ideal.comap_isPrime f.toRingHom ⊥
  let φ := Ideal.kerLiftAlg f
  have hφcomp : φ.comp (Ideal.Quotient.mkₐ ℂ J)=f := by
    apply AlgHom.ext
    intro x
    rfl
  have hφint : φ.IsIntegral := by
    have H : (φ.comp (Ideal.Quotient.mkₐ ℂ J)).IsIntegral := by rw [hφcomp]; exact hfi
    exact H.tower_top (Ideal.Quotient.mkₐ ℂ J).toRingHom φ.toRingHom
  have hd' := (actual_integral_injective_dimension φ.toRingHom hφint (Ideal.kerLiftAlg_injective f)).symm.trans hd
  obtain ⟨p,hp,hpJ⟩ := codim_one_prime_principal hJ hd'
  refine ⟨p,hp,?_⟩
  rw [integral_linear_image_eq_kernelZeroLocus hV.1 f W hf hfi,show RingHom.ker f.toRingHom=J from rfl,hpJ]
  ext x
  change x∈zeroLocus (Ideal.span {p})↔MvPolynomial.eval x p=0
  rw [zeroLocus_span]
  simp


end
end R163.Actual
