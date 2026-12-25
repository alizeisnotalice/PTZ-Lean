import R163.ActualFiniteSystemBound
import Mathlib.RingTheory.Invariant.Basic
import Mathlib.RingTheory.Ideal.GoingDown
import Mathlib.FieldTheory.Galois.GaloisClosure
import Mathlib.FieldTheory.AlgebraicClosure

/-! Going down via a finite invariant overring, then by embedding in a
finite Galois normal closure of the finite algebra's generators. -/
namespace R163.Actual
open Set Ideal Algebra
open scoped Pointwise
noncomputable section
set_option maxHeartbeats 1500000

theorem actual_goingDown_of_invariant (A S B G:Type*) [CommRing A] [CommRing S]
    [CommRing B] [IsDomain B] [Algebra A S] [Algebra S B] [Algebra A B] [IsScalarTower A S B]
    [Algebra.IsIntegral A B] [Algebra.IsIntegral S B] [Group G] [Finite G]
    [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G]
    (hAB:Function.Injective (algebraMap A B)) (hSB:Function.Injective (algebraMap S B)) :
    Algebra.HasGoingDown A S := by
  constructor
  intro p hp Q hQ hpQ
  haveI : p.IsPrime:=hp
  haveI : Q.IsPrime:=hQ
  let q:=Q.comap (algebraMap A S)
  haveI : q.IsPrime:=Ideal.comap_isPrime _ Q
  obtain ⟨R,hR,hRQ⟩:=Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain Q
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hSB]; exact bot_le)
  haveI : R.IsPrime:=hR
  obtain ⟨P,hP,hPp⟩:=Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S:=B) p
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hAB]; exact bot_le)
  haveI:P.IsPrime:=hP
  have hRp:R.comap (algebraMap A B)=q := by
    rw [IsScalarTower.algebraMap_eq A S B,←Ideal.comap_comap,hRQ]
  obtain ⟨T,hPT,hT,hTq⟩:=Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime q P (by rw [hPp]; exact hpQ.le)
  haveI:T.IsPrime:=hT
  obtain ⟨g,hg⟩:=Algebra.IsInvariant.exists_smul_of_under_eq A B G T R
    (by simp only [Ideal.under_def,hTq,hRp])
  let J:=g • P
  haveI:J.IsPrime:=Ideal.IsPrime.smul g
  have hJR : J≤R := by
    rw [hg]
    unfold J
    rw [Ideal.pointwise_smul_eq_comap,Ideal.pointwise_smul_eq_comap]
    exact Ideal.comap_mono hPT
  let I:=J.comap (algebraMap S B)
  haveI:I.IsPrime:=Ideal.comap_isPrime _ J
  refine ⟨I,?_,inferInstance,?_⟩
  · change J.comap (algebraMap S B)≤Q
    rw [←hRQ]
    exact Ideal.comap_mono hJR
  · constructor
    symm
    change I.comap (algebraMap A S)=p
    unfold I J
    rw [Ideal.comap_comap,←IsScalarTower.algebraMap_eq A S B]
    change (g • P).under A=p
    rw [Ideal.under_smul,Ideal.under_def,hPp]

/-- Actual going-down for an integral domain finite over a normal
characteristic-zero domain. No going-down theorem is a premise. -/
theorem actual_goingDown_integrallyClosed (A S:Type*) [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CharZero A] [CommRing S] [IsDomain S] [Algebra A S]
    [NoZeroSMulDivisors A S] [Module.Finite A S] [Algebra.IsIntegral A S] :
    Algebra.HasGoingDown A S := by
  let K:=FractionRing A
  let M:=AlgebraicClosure K
  letI : NoZeroSMulDivisors A M := (NoZeroSMulDivisors.iff_algebraMap_injective).mpr
    ((FaithfulSMul.algebraMap_injective K M).comp (IsFractionRing.injective A K))
  let φ:S→ₐ[A] M := IsAlgClosed.lift
  have hφ : Function.Injective φ := by
    apply (RingHom.injective_iff_ker_eq_bot φ.toRingHom).mpr
    apply Ideal.eq_bot_of_comap_eq_bot (R:=A)
    ext x
    change φ (algebraMap A S x)=0 ↔ x=0
    rw [φ.commutes,←map_zero (algebraMap A M)]
    exact (FaithfulSMul.algebraMap_injective A M).eq_iff
  obtain ⟨T,hTf,hT⟩:=Submodule.fg_def.mp (Module.Finite.fg_top (R:=A) (M:=S))
  let E:=IntermediateField.adjoin K (φ '' T)
  haveI : Finite (φ '' T) := (hTf.image φ).to_subtype
  haveI : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin
    (fun x hx=>Algebra.IsIntegral.isIntegral x)
  have hE:∀ x:S,φ x∈E := by
    intro x
    have hx:x∈Submodule.span A T := by rw [hT]; trivial
    exact Submodule.span_induction (p:=fun x _=>φ x∈E)
      (fun x hx=>IntermediateField.subset_adjoin K _ ⟨x,hx,rfl⟩)
      (by change φ 0∈E; rw [map_zero]; exact E.zero_mem)
      (fun x y hx hy h1 h2=>by change φ (x+y)∈E; rw [map_add]; exact E.add_mem h1 h2)
      (fun r x hx h1=>by
        change φ (r • x)∈E
        rw [Algebra.smul_def,map_mul,AlgHom.commutes]
        exact E.mul_mem (by rw [IsScalarTower.algebraMap_apply A K M];exact E.algebraMap_mem _) h1) hx
  let N:=IntermediateField.normalClosure K E M
  let L:=N
  letI : FiniteDimensional K L := normalClosure.is_finiteDimensional K E M
  letI : IsGalois K L := IsGalois.normalClosure K E M
  let ψ:S→ₐ[A] L := φ.codRestrict (N.toSubalgebra.restrictScalars A)
    (fun x=>E.le_normalClosure (hE x))
  let B:=integralClosure A L
  let θ:S→ₐ[A] B:=ψ.codRestrict B (fun x=>IsIntegral.map ψ (Algebra.IsIntegral.isIntegral x))
  have hθ:Function.Injective θ := fun x y h=>hφ (congrArg (fun b:B=>((b.val:L):M)) h)
  letI : Algebra S B:=θ.toRingHom.toAlgebra
  letI : IsScalarTower A S B:=IsScalarTower.of_algebraMap_eq (fun x=>(θ.commutes x).symm)
  letI : Algebra.IsIntegral A B := IsIntegralClosure.isIntegral_algebra A L
  letI : Algebra.IsIntegral S B := ⟨fun b=> (Algebra.IsIntegral.isIntegral (R:=A) b).tower_top⟩
  letI : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension A K L B
  let G:=L ≃ₐ[K] L
  letI : MulSemiringAction G B := IsIntegralClosure.MulSemiringAction A K L B
  haveI : SMulCommClass G A B := ⟨fun g r x=>by
    change (galRestrict A K L B g) (r • x)=r • ((galRestrict A K L B g) x)
    simp only [Algebra.smul_def,map_mul,AlgEquiv.commutes]⟩
  letI : Algebra.IsInvariant A B G := Algebra.isInvariant_of_isGalois A K L B
  have hAB:Function.Injective (algebraMap A B) := by
    intro x y h
    apply IsFractionRing.injective A K
    apply (algebraMap K L).injective
    exact congrArg (fun b:B=>b.val) h
  exact actual_goingDown_of_invariant A S B G hAB hθ

end
end R163.Actual
