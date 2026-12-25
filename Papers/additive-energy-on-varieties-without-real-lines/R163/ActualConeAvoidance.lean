import R163.ActualGoingDown

/-! The cone of lines through any prescribed exterior point of a
d-dimensional irreducible affine locus is contained in a polynomial zero
set whenever the ambient dimension is >d+1. This allows monic linear
elimination without losing a prescribed exterior point. -/
namespace R163.Actual
open Set MvPolynomial Ideal Algebra
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 250000

theorem actual_cone_polynomial {n d:ℕ} {V:Set (ComplexCoords n)} (hV:IsIrreducibleAlgebraic V)
    (hd:complexDimension V=(d:WithBot ℕ∞)) (hn:d+1<n) (x:ComplexCoords n) :
    ∃ p:CoordRing n,p≠0 ∧ ∀ z∈V,∀ t:ℂ,
      MvPolynomial.eval (fun i=>t*(z i-x i)) p=0 := by
  let I:=vanishingIdeal V
  let A:=CoordRing n⧸I
  letI:I.IsPrime:=hV.2
  letI:IsDomain A:=Ideal.Quotient.isDomain I
  let B:=MvPolynomial Unit A
  let u:Fin n→B:=fun i=>MvPolynomial.C (Ideal.Quotient.mk I (MvPolynomial.X i-MvPolynomial.C (x i)))*MvPolynomial.X ()
  let f:CoordRing n→ₐ[ℂ] B:=MvPolynomial.aeval u
  have htrdeg : Algebra.trdeg ℂ B=(d+1:Cardinal) := by
    rw [←trdeg_add_eq ℂ A (A:=B),show Algebra.trdeg ℂ A=(d:Cardinal) from actual_irred_trdeg hV hd]
    rw [MvPolynomial.trdeg_of_isDomain,Cardinal.mk_unit,Cardinal.lift_one]
  have hfi:¬Function.Injective f := by
    intro hi
    have hu:=algebraicIndependent_iff_injective_aeval.mpr (show Function.Injective (MvPolynomial.aeval u) from hi)
    have H:=hu.cardinalMk_le_trdeg
    rw [Cardinal.mk_fin,htrdeg,←Nat.cast_one,←Nat.cast_add] at H
    have H':n≤d+1:=by exact_mod_cast H
    omega
  obtain ⟨p,hp,hz⟩ : ∃ p:CoordRing n,p≠0 ∧ f p=0 := by
    by_contra h
    apply hfi
    apply (RingHom.injective_iff_ker_eq_bot f.toRingHom).mpr
    apply eq_bot_iff.mpr
    intro a ha
    by_contra hne
    exact h ⟨a,(fun he=>hne (he ▸ Ideal.zero_mem _)),ha⟩
  refine ⟨p,hp,?_⟩
  intro z hzV t
  let e:=evaluationOnVariety V z hzV
  let ev:B→+*ℂ:=MvPolynomial.eval₂Hom e (fun _=>t)
  have he : ev.comp f.toRingHom=MvPolynomial.eval (fun i=>t*(z i-x i)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,MvPolynomial.eval_C]
      change ev (f (MvPolynomial.C a))=a
      rw [show f (MvPolynomial.C a)=algebraMap ℂ B a from MvPolynomial.aeval_C u a]
      rw [IsScalarTower.algebraMap_apply ℂ A B]
      change ev (MvPolynomial.C (algebraMap ℂ A a))=a
      rw [show ev (MvPolynomial.C (algebraMap ℂ A a))=e (algebraMap ℂ A a) from MvPolynomial.eval₂Hom_C _ _ _]
      change e (Ideal.Quotient.mk I (MvPolynomial.C a))=a
      rw [evaluationOnVariety_mk,MvPolynomial.eval_C]
    · intro i
      change ev (f (MvPolynomial.X i))=_
      rw [show f (MvPolynomial.X i)=u i from MvPolynomial.aeval_X u i]
      unfold u
      rw [map_mul]
      change (MvPolynomial.eval₂Hom e (fun _=>t)) (MvPolynomial.C (Ideal.Quotient.mk I (MvPolynomial.X i-MvPolynomial.C (x i))))*
        (MvPolynomial.eval₂Hom e (fun _=>t)) (MvPolynomial.X ())=MvPolynomial.eval _ (MvPolynomial.X i)
      rw [MvPolynomial.eval₂Hom_C,MvPolynomial.eval₂Hom_X',MvPolynomial.eval_X]
      change e (Ideal.Quotient.mk I (MvPolynomial.X i-MvPolynomial.C (x i)))*t=t*(z i-x i)
      rw [evaluationOnVariety_mk,map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,mul_comm]
  rw [←he,RingHom.comp_apply]
  change ev (f p)=0
  rw [hz,map_zero]

theorem actual_avoiding_monic_direction {n d:ℕ} {V:Set (ComplexCoords (n+1))}
    (hV:IsIrreducibleAlgebraic V) (hd:complexDimension V=(d:WithBot ℕ∞))
    (hn:d+1<n+1) {x:ComplexCoords (n+1)} (hx:x∉V) {F:CoordRing (n+1)} (hF:F≠0) :
    ∃ c:RealCoords (n+1),(∀ i,c i≠0) ∧
      MvPolynomial.eval (realEmbed c) (homogeneousComponent F.totalDegree F)≠0 ∧
      hypersurfaceFiberLine c x∉(hypersurfaceFiberLine c) '' V := by
  obtain ⟨p,hp,hcone⟩:=actual_cone_polynomial hV hd hn x
  let P:CoordRing (n+1):=p*homogeneousComponent F.totalDegree F*(∏ i : Fin (n+1), MvPolynomial.X i)
  have hP:P≠0:=mul_ne_zero (mul_ne_zero hp (topHomogeneous_ne_zero hF)) (Finset.prod_ne_zero_iff.mpr (fun i _=>MvPolynomial.X_ne_zero i))
  obtain ⟨c,hc⟩ : ∃ c:RealCoords (n+1), MvPolynomial.eval (realEmbed c) P≠0 := by
    by_contra! h
    exact hP (complexPoly_eq_zero_of_real_eval P h)
  unfold P at hc
  simp only [map_mul,map_prod,MvPolynomial.eval_X] at hc
  have hpa:=left_ne_zero_of_mul (left_ne_zero_of_mul hc)
  have htop:=right_ne_zero_of_mul (left_ne_zero_of_mul hc)
  have hcne:∀ i,c i≠0 := by
    intro i hi
    exact (right_ne_zero_of_mul hc) (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [realEmbed,hi]))
  refine ⟨c,hcne,htop,?_⟩
  rintro ⟨z,hz,he⟩
  let t:ℂ:=z 0/(c 0:ℂ)-x 0/(c 0:ℂ)
  have hline : ∀ i,z i-x i=t*(c i:ℂ) := by
    have hcn:(c 0:ℂ)≠0:=by exact_mod_cast hcne 0
    intro i
    cases i using Fin.cases with
    | zero => dsimp [t]; field_simp <;> ring
    | succ j =>
      have H:=congrFun he j
      change z j.succ-(c j.succ:ℂ)/(c 0:ℂ)*z 0=x j.succ-(c j.succ:ℂ)/(c 0:ℂ)*x 0 at H
      dsimp [t]
      linear_combination H
  have ht:t≠0 := by
    intro ht
    apply hx
    have hzx : z=x:=by funext i; exact sub_eq_zero.mp (by rw [hline,ht,zero_mul])
    rwa [←hzx]
  have heC : (fun i=>t⁻¹*(z i-x i))=realEmbed c := by
    funext i
    rw [hline,←mul_assoc,inv_mul_cancel₀ ht,one_mul]
    rfl
  exact hpa (heC ▸ hcone z hz t⁻¹)

end
end R163.Actual
