import R163.ActualQuadraticIrreducibility

/-! Actual projective-degree invariance under affine translations. The
homogeneous lift fixes the hyperplane at infinity pointwise and preserves
the normalized representative convention. The induced section-parameter
map is an invertible linear shear. -/
namespace R163.Actual
open Set MvPolynomial Ideal
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 4000000

def projectiveTranslate {n:ℕ} (t:ComplexCoords n) (z:ComplexCoords (n+1)):ComplexCoords (n+1):=
  Fin.cons (z 0) (fun i=>z i.succ+t i*z 0)

theorem projectiveTranslate_neg {n:ℕ} (t:ComplexCoords n) (z:ComplexCoords (n+1)):
    projectiveTranslate (-t) (projectiveTranslate t z)=z:=by
  funext i
  cases i using Fin.cases <;> simp [projectiveTranslate,Pi.neg_apply]
  <;> ring

theorem projectiveTranslate_injective {n:ℕ} (t:ComplexCoords n):
    Function.Injective (projectiveTranslate t):=by
  intro x y h
  have H:=congrArg (projectiveTranslate (-t)) h
  rwa [projectiveTranslate_neg,projectiveTranslate_neg] at H

theorem projectiveTranslate_normalized {n:ℕ} (t:ComplexCoords n) {z:ComplexCoords (n+1)}
    (hz:ProjectiveNormalized z):ProjectiveNormalized (projectiveTranslate t z) := by
  obtain ⟨i,hi,hiz⟩:=hz
  by_cases h:i=0
  · subst i
    exact ⟨0,hi,fun j hj=>False.elim ((not_lt_of_ge (Fin.zero_le j)) hj)⟩
  · have h0:z 0=0:=hiz 0 (Fin.pos_iff_ne_zero.mpr h)
    have he:projectiveTranslate t z=z:=by
      funext j
      cases j using Fin.cases <;> simp [projectiveTranslate,h0]
    rw [he]
    exact ⟨i,hi,hiz⟩

def projectiveTranslatePullback {n:ℕ} (t:ComplexCoords n):CoordRing (n+1)→ₐ[ℂ]CoordRing (n+1):=
  MvPolynomial.aeval (Fin.cons (MvPolynomial.X 0) (fun i=>MvPolynomial.X i.succ+MvPolynomial.C (t i)*MvPolynomial.X 0))

theorem projectiveTranslatePullback_eval {n:ℕ} (t:ComplexCoords n) (z:ComplexCoords (n+1))
    (H:CoordRing (n+1)):
    MvPolynomial.eval z (projectiveTranslatePullback t H)=MvPolynomial.eval (projectiveTranslate t z) H:=by
  have he:(MvPolynomial.aeval z).comp (projectiveTranslatePullback t)=MvPolynomial.aeval (projectiveTranslate t z):=by
    apply MvPolynomial.algHom_ext
    intro i
    cases i using Fin.cases <;> simp [projectiveTranslatePullback,projectiveTranslate]
  exact congrArg (fun f:CoordRing (n+1)→ₐ[ℂ]ℂ=>f H) he

theorem projectiveTranslatePullback_homogeneous {n m:ℕ} (t:ComplexCoords n) {H:CoordRing (n+1)}
    (hH:H.IsHomogeneous m): (projectiveTranslatePullback t H).IsHomogeneous m:=by
  change (MvPolynomial.eval₂ MvPolynomial.C _ H).IsHomogeneous m
  let g:Fin (n+1) → CoordRing (n+1):=Fin.cons (MvPolynomial.X 0) (fun i=>MvPolynomial.X i.succ+MvPolynomial.C (t i)*MvPolynomial.X 0)
  have hg:∀ i,(g i).IsHomogeneous 1:=by
    intro i
    cases i using Fin.cases with
    | zero=>exact MvPolynomial.isHomogeneous_X ℂ 0
    | succ j=>
      change (MvPolynomial.X j.succ+MvPolynomial.C (t j)*MvPolynomial.X 0).IsHomogeneous 1
      exact (MvPolynomial.isHomogeneous_X ℂ j.succ).add
        ((MvPolynomial.isHomogeneous_C (Fin (n+1)) (t j)).mul (MvPolynomial.isHomogeneous_X ℂ 0))
  have h:=hH.eval₂ MvPolynomial.C g (fun a=>MvPolynomial.isHomogeneous_C (Fin (n+1)) a) hg
  simpa only [one_mul] using h

theorem projectiveTranslate_affine {n:ℕ} (t x:ComplexCoords n):
    projectiveTranslate t (Fin.cons (1:ℂ) x)=Fin.cons 1 (x+t):=by
  funext j
  cases j using Fin.cases <;> simp [projectiveTranslate,Pi.add_apply]

theorem projective_closure_translation_subset {n:ℕ} (t:ComplexCoords n) (V:Set (ComplexCoords n)):
    projectiveTranslate t '' actualProjectiveClosure V ⊆ actualProjectiveClosure (translated V t):=by
  rintro z ⟨x,hx,rfl⟩
  refine ⟨projectiveTranslate_normalized t hx.1,?_⟩
  intro m H hH hz
  rw [←projectiveTranslatePullback_eval]
  apply hx.2 m _ (projectiveTranslatePullback_homogeneous t hH)
  intro u hu
  rw [projectiveTranslatePullback_eval,projectiveTranslate_affine]
  apply hz
  change u+t-t∈V
  simpa using hu

theorem translated_neg_cancel {n:ℕ} (V:Set (ComplexCoords n)) (t:ComplexCoords n):
    translated (translated V t) (-t)=V:=by
  ext x
  simp [translated,sub_eq_add_neg,add_assoc]

theorem projective_closure_translation {n:ℕ} (t:ComplexCoords n) (V:Set (ComplexCoords n)):
    projectiveTranslate t '' actualProjectiveClosure V = actualProjectiveClosure (translated V t):=by
  apply le_antisymm (projective_closure_translation_subset t V)
  intro x hx
  have H:=projective_closure_translation_subset (-t) (translated V t)
    (show projectiveTranslate (-t) x∈_ from ⟨x,hx,rfl⟩)
  rw [translated_neg_cancel] at H
  refine ⟨projectiveTranslate (-t) x,H,?_⟩
  simpa using projectiveTranslate_neg (-t) x

def translatedSectionRows {n d:ℕ} (t:ComplexCoords n) (C:Fin d → ComplexCoords (n+1)):
    Fin d → ComplexCoords (n+1):=
  fun i=>Fin.cons (C i 0+∑ j:Fin n,C i j.succ*t j) (Fin.tail (C i))

theorem translatedSectionRows_neg {n d:ℕ} (t:ComplexCoords n) (C:Fin d → ComplexCoords (n+1)):
    translatedSectionRows (-t) (translatedSectionRows t C)=C:=by
  funext i j
  cases j using Fin.cases with
  | zero=>simp [translatedSectionRows,Fin.tail,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]
  | succ j=>rfl

theorem translatedSectionRows_eval {n d:ℕ} (t:ComplexCoords n) (C:Fin d → ComplexCoords (n+1))
    (z:ComplexCoords (n+1)) (i:Fin d):
    (∑ j:Fin (n+1),C i j*projectiveTranslate t z j)=
      ∑ j:Fin (n+1),translatedSectionRows t C i j*z j := by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [projectiveTranslate,translatedSectionRows,Fin.cons_zero,Fin.cons_succ,Fin.tail,mul_add,add_mul,Finset.sum_add_distrib,Finset.sum_mul]
  have he:(∑ x:Fin n,C i x.succ*(t x*z 0))=∑ x:Fin n,C i x.succ*t x*z 0:=
    Finset.sum_congr rfl (fun j _=>by ring)
  rw [he];ring

theorem projective_section_translation {n d:ℕ} (t:ComplexCoords n) (V:Set (ComplexCoords n))
    (C:Fin d → ComplexCoords (n+1)):
    projectiveTranslate t '' projectiveSection V (translatedSectionRows t C)=projectiveSection (translated V t) C:=by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨projective_closure_translation t V ▸ (show projectiveTranslate t x∈projectiveTranslate t '' actualProjectiveClosure V from ⟨x,hx.1,rfl⟩),?_⟩
    intro i
    rw [translatedSectionRows_eval]
    exact hx.2 i
  · intro hz
    have hx:=hz.1
    rw [←projective_closure_translation t V] at hx
    obtain ⟨x,hx,hxz⟩:=hx
    refine ⟨x,⟨hx,?_⟩,hxz⟩
    intro i
    rw [←translatedSectionRows_eval,hxz]
    exact hz.2 i

def translationParamPoly {n d:ℕ} (t:ComplexCoords n) (u:Fin (d*(n+1))):CoordRing (d*(n+1)):=
  let i:Fin d:=(finProdFinEquiv.symm u).1
  let j:Fin (n+1):=(finProdFinEquiv.symm u).2
  Fin.cases
    (MvPolynomial.X (finProdFinEquiv (i,0))+∑ k:Fin n,MvPolynomial.X (finProdFinEquiv (i,k.succ))*MvPolynomial.C (t k))
    (fun k=>MvPolynomial.X (finProdFinEquiv (i,k.succ))) j

theorem translationParamPoly_eval {n d:ℕ} (t:ComplexCoords n) (C:Fin d → ComplexCoords (n+1)) (u:Fin (d*(n+1))):
    MvPolynomial.eval (sectionParameters C) (translationParamPoly t u)=sectionParameters (translatedSectionRows t C) u := by
  obtain ⟨⟨i,j⟩,rfl⟩:=finProdFinEquiv.surjective u
  simp only [translationParamPoly,sectionParameters,Equiv.symm_apply_apply]
  cases j using Fin.cases <;> simp [translatedSectionRows,Fin.tail,sectionParameters]

def projectiveTranslationGate {n d:ℕ} (t:ComplexCoords n) (H:CoordRing (d*(n+1))):
    CoordRing (d*(n+1)):=MvPolynomial.aeval (translationParamPoly t) H

theorem projectiveTranslationGate_eval {n d:ℕ} (t:ComplexCoords n) (H:CoordRing (d*(n+1))) (C:Fin d → ComplexCoords (n+1)):
    MvPolynomial.eval (sectionParameters C) (projectiveTranslationGate t H)=
      MvPolynomial.eval (sectionParameters (translatedSectionRows t C)) H:=by
  have he:(MvPolynomial.aeval (sectionParameters C)).comp (MvPolynomial.aeval (translationParamPoly t))=
      MvPolynomial.aeval (sectionParameters (translatedSectionRows t C)):=by
    apply MvPolynomial.algHom_ext
    intro u
    simp only [AlgHom.comp_apply,MvPolynomial.aeval_X]
    exact translationParamPoly_eval t C u
  exact congrArg (fun f:CoordRing (d*(n+1))→ₐ[ℂ]ℂ=>f H) he

theorem actual_projective_degree_translation {n d B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveDegreeLE V d B) (t:ComplexCoords n):ProjectiveDegreeLE (translated V t) d B := by
  obtain ⟨H,hH,hgen⟩:=hV
  refine ⟨projectiveTranslationGate t H,?_,?_⟩
  · intro hzero
    apply hH
    apply MvPolynomial.funext
    intro x
    let C:Fin d → ComplexCoords (n+1):=fun i j=>x (finProdFinEquiv (i,j))
    have hx:sectionParameters C=x:=by
      funext u
      obtain ⟨⟨i,j⟩,rfl⟩:=finProdFinEquiv.surjective u
      simp [C,sectionParameters]
    rw [←hx,map_zero]
    have H0:=projectiveTranslationGate_eval t H (translatedSectionRows (-t) C)
    rw [hzero,map_zero] at H0
    have H1 : translatedSectionRows t (translatedSectionRows (-t) C)=C:=by
      simpa using translatedSectionRows_neg (-t) C
    rwa [H1,eq_comm] at H0
  · intro C hC
    rw [projectiveTranslationGate_eval] at hC
    obtain ⟨hS,hSc⟩:=hgen _ hC
    rw [←projective_section_translation]
    exact ⟨hS.image _,by rw [Set.ncard_image_of_injective _ (projectiveTranslate_injective t)];exact hSc⟩

end
end R163.Actual
