import R163.ActualLinearNormalization
import Mathlib.RingTheory.KrullDimension.Field

/-! Exact polynomial Krull dimension from the linear monic elimination.
The bundled pin only supplies the polynomial dimension lower bound.
The upper bound is proved by integral incomparability and real linear
elimination of a nonzero element of the second prime in each chain. -/
namespace R163.Actual
open Set MvPolynomial Ideal RingHom Order
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 4000000

theorem integral_comap_strictMono {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.IsIntegral) :
    StrictMono (PrimeSpectrum.comap f) := by
  letI := f.toAlgebra
  letI : Algebra.IsIntegral R S := ⟨hf⟩
  intro P Q hpq
  have h : P.asIdeal<Q.asIdeal := hpq
  obtain ⟨x,hxQ,hxP⟩ := SetLike.lt_iff_le_and_exists.mp h |>.2
  letI : P.asIdeal.IsPrime := P.isPrime
  exact Ideal.comap_lt_comap_of_integral_mem_sdiff h.le ⟨hxQ,hxP⟩ (hf x)

theorem actual_ringKrullDim_le_of_integral {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.IsIntegral) :
    ringKrullDim S≤ringKrullDim R :=
  Order.krullDim_le_of_strictMono _ (integral_comap_strictMono f hf)

theorem actual_ringKrullDim_ge_of_integral_injective {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.IsIntegral) (hi : Function.Injective f) : ringKrullDim R≤ringKrullDim S := by
  letI := f.toAlgebra
  letI : Algebra.IsIntegral R S := ⟨hf⟩
  have hlift : ∀ p : LTSeries (PrimeSpectrum R), ∃ q : LTSeries (PrimeSpectrum S),
      q.length=p.length∧PrimeSpectrum.comap f q.last=p.last := by
    intro p
    induction p using RelSeries.inductionOn' with
    | singleton P =>
      letI : P.asIdeal.IsPrime := P.isPrime
      have hker : Ideal.comap f (⊥ : Ideal S) ≤ P.asIdeal := by
        rw [←RingHom.ker_eq_comap_bot,(RingHom.injective_iff_ker_eq_bot f).1 hi]
        exact bot_le
      obtain ⟨Q,hQ,hQp,hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P.asIdeal (⊥ : Ideal S) hker
      refine ⟨RelSeries.singleton _ ⟨Q,hQp⟩,rfl,?_⟩
      exact PrimeSpectrum.ext_iff.mpr hQc
    | snoc p P hP ih =>
      obtain ⟨q,hq,hql⟩ := ih
      letI : P.asIdeal.IsPrime := P.isPrime
      letI : q.last.asIdeal.IsPrime := q.last.isPrime
      have he : Ideal.comap f q.last.asIdeal=p.last.asIdeal := congrArg PrimeSpectrum.asIdeal hql
      obtain ⟨Q,hQ,hQp,hQc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime
        P.asIdeal q.last.asIdeal (by change Ideal.comap f q.last.asIdeal≤P.asIdeal; rw [he]; exact hP.le)
      let Q' : PrimeSpectrum S := ⟨Q,hQp⟩
      have hlt : q.last<Q' := by
        apply lt_of_le_of_ne hQ
        intro h
        have h' := congrArg (Ideal.comap f) h
        rw [he,show Ideal.comap f Q=P.asIdeal from hQc] at h'
        exact hP.ne (PrimeSpectrum.ext_iff.mpr h')
      refine ⟨q.snoc Q' hlt,?_,?_⟩
      · simp [hq]
      · rw [RelSeries.last_snoc,RelSeries.last_snoc]
        exact PrimeSpectrum.ext_iff.mpr hQc
  unfold ringKrullDim Order.krullDim
  apply iSup_le
  intro p
  obtain ⟨q,hq,hql⟩ := hlift p
  rw [←hq]
  exact le_sSup ⟨q,rfl⟩

theorem actual_integral_injective_dimension {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.IsIntegral) (hi : Function.Injective f) :
    ringKrullDim S=ringKrullDim R :=
  le_antisymm (actual_ringKrullDim_le_of_integral f hf)
    (actual_ringKrullDim_ge_of_integral_injective f hf hi)

/-- Lift an increasing prime chain in the interval over an ideal to the
quotient spectrum, preserving its exact length. -/
theorem quotient_chain_lift {R : Type*} [CommRing R] (I : Ideal R)
    (p : LTSeries (PrimeSpectrum R)) (hp : I≤p.head.asIdeal) :
    ∃ q : LTSeries (PrimeSpectrum (R⧸I)),q.length=p.length := by
  let f := Ideal.Quotient.mk I
  have hall (i : Fin (p.length+1)) : I≤(p i).asIdeal := hp.trans (show p.head≤p i from p.monotone (Fin.zero_le i))
  let lift (i : Fin (p.length+1)) : PrimeSpectrum (R⧸I) :=
    letI := (p i).isPrime
    ⟨(p i).asIdeal.map f,Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective
      (by rw [Ideal.mk_ker]; exact hall i)⟩
  have hmap (i : Fin (p.length+1)) : Ideal.comap f (lift i).asIdeal=(p i).asIdeal := by
    change Ideal.comap f ((p i).asIdeal.map f)=(p i).asIdeal
    rw [Ideal.comap_map_of_surjective f Ideal.Quotient.mk_surjective,←RingHom.ker_eq_comap_bot]
    change (p i).asIdeal⊔RingHom.ker (Ideal.Quotient.mk I)=(p i).asIdeal
    rw [Ideal.mk_ker,sup_eq_left.mpr (hall i)]
  refine ⟨⟨p.length,lift,?_⟩,rfl⟩
  intro i
  apply lt_of_le_of_ne
  · exact Ideal.map_mono (show (p i.castSucc).asIdeal≤(p i.succ).asIdeal from (p.step i).le)
  · intro h
    have h' := congrArg (fun z : PrimeSpectrum (R⧸I)=>Ideal.comap f z.asIdeal) h
    change Ideal.comap f (lift i.castSucc).asIdeal=Ideal.comap f (lift i.succ).asIdeal at h'
    rw [hmap,hmap] at h'
    exact (p.step i).ne (PrimeSpectrum.ext_iff.mpr h')

theorem actual_polynomial_krullDim (n : ℕ) : ringKrullDim (CoordRing n)=(n:WithBot ℕ∞) := by
  induction n with
  | zero =>
    rw [ringKrullDim_mvPolynomial_of_isEmpty,ringKrullDim_eq_zero_of_field,Nat.cast_zero]
  | succ n ih =>
    apply le_antisymm
    · apply WithBot.lt_add_one_iff.mp
      rw [←Nat.cast_succ]
      rw [show ringKrullDim (CoordRing (n+1))=Order.krullDim (PrimeSpectrum (CoordRing (n+1))) from rfl,
        Order.krullDim_lt_coe_iff]
      intro p
      by_cases hzero : p.length=0
      · omega
      let t := p.tail hzero
      let P := t.head.asIdeal
      have hP : P≠⊥ := by
        have ht : p.head<t.head := by
          have hstep := p.step ⟨0,Nat.pos_of_ne_zero hzero⟩
          convert hstep using 1
        intro hz
        exact not_lt_of_ge (show t.head≤p.head from by change P≤p.head.asIdeal; rw [hz]; exact bot_le) ht
      obtain ⟨a,ha,hane⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
      obtain ⟨c,hc,htop⟩ := exists_real_linear_direction hane
      have hdim := actual_ringKrullDim_le_of_integral (linearElimStep P c (hc 0)).toRingHom
        (linearElimStep_integral ha hc htop)
      rw [ih] at hdim
      obtain ⟨q,hq⟩ := quotient_chain_lift P t le_rfl
      have H := (q.length_le_krullDim.trans hdim)
      rw [hq] at H
      have H' : t.length≤n := by exact_mod_cast H
      change p.length-1≤n at H'
      omega
    · have H := ringKrullDim_add_natCard_le_ringKrullDim_mvPolynomial (R:=ℂ) (Fin (n+1))
      rw [ringKrullDim_eq_zero_of_field,Nat.card_eq_fintype_card,Fintype.card_fin,zero_add] at H
      exact H

end
end R163.Actual
