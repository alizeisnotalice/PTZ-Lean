import R163.ActualQuadraticExactDegree

/-! Point degree exactly one, yielding projective total-degree budget
for arbitrary finite actual loci. In particular the dimension-one
case of the original affine translation Bézout lemma is now exact in
the original total projective degree convention. -/
namespace R163.Actual
open Set Ideal MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

theorem point_projective_closure {n:ℕ} (x:ComplexCoords n):
    actualProjectiveClosure ({x}:Set (ComplexCoords n))={Fin.cons (1:ℂ) x} := by
  ext z
  constructor
  · intro hz
    obtain ⟨hnorm,hvan⟩:=hz
    have hcoord:∀ i:Fin n,z i.succ=x i*z 0:=by
      intro i
      let p:CoordRing (n+1):=MvPolynomial.X i.succ-MvPolynomial.C (x i)*MvPolynomial.X 0
      have hp:p.IsHomogeneous 1:=(MvPolynomial.isHomogeneous_X ℂ i.succ).sub
        ((MvPolynomial.isHomogeneous_C (Fin (n+1)) (x i)).mul (MvPolynomial.isHomogeneous_X ℂ 0))
      have hzero:∀ y∈({x}:Set (ComplexCoords n)),MvPolynomial.eval (Fin.cons 1 y) p=0:=by
        intro y hy
        have h:y=x:=hy
        subst y
        simp [p]
      have H:=hvan 1 p hp hzero
      simpa [p,sub_eq_zero] using H
    have hz0:z 0≠0:=by
      intro h0
      apply normalized_projective_nonzero hnorm
      funext i
      cases i using Fin.cases with
      | zero=>exact h0
      | succ i=>simp [hcoord,h0]
    obtain ⟨i,hi,hiz⟩:=hnorm
    have hi0:i=0:=by
      by_contra h
      exact hz0 (hiz 0 (Fin.pos_iff_ne_zero.mpr h))
    subst i
    apply mem_singleton_iff.mpr
    funext i
    cases i using Fin.cases with
    | zero=>exact hi
    | succ i=>simp [hcoord,hi]
  · intro hz
    have h:z=Fin.cons (1:ℂ) x:=hz
    rw [h]
    exact affine_embedding_projectiveClosure (V:={x}) (mem_singleton x)

theorem point_projective_degree_le_one {n:ℕ} (x:ComplexCoords n):
    ProjectiveDegreeLE ({x}:Set (ComplexCoords n)) 0 1 := by
  refine ⟨1,one_ne_zero,?_⟩
  intro C hC
  have h:projectiveSection ({x}:Set (ComplexCoords n)) C={Fin.cons (1:ℂ) x}:=by
    unfold projectiveSection
    rw [point_projective_closure]
    ext z
    simp
  rw [h]
  exact ⟨finite_singleton _,by simp⟩

theorem actual_point_isAlgebraic {n:ℕ} (x:ComplexCoords n):IsAlgebraic ({x}:Set (ComplexCoords n)) := by
  change {x}=zeroLocus (vanishingIdeal {x})
  apply le_antisymm (zeroLocus_vanishingIdeal_le _)
  intro y hy
  apply mem_singleton_iff.mpr
  funext i
  have hp:MvPolynomial.X i-MvPolynomial.C (x i)∈vanishingIdeal {x}:=by
    rw [MvPolynomial.mem_vanishingIdeal_singleton_iff]
    simp
  have H:=hy _ hp
  simpa [sub_eq_zero] using H

theorem actual_point_projective_irred_budget {n:ℕ} (x:ComplexCoords n):
    ProjectiveIrredBudget 0 1 ({x}:Set (ComplexCoords n)) := by
  haveI:(vanishingIdeal ({x}:Set (ComplexCoords n))).IsMaximal:=MvPolynomial.vanishingIdeal_singleton_isMaximal
  letI:Field (CoordRing n⧸vanishingIdeal ({x}:Set (ComplexCoords n))):=Ideal.Quotient.field _
  refine ⟨⟨actual_point_isAlgebraic x,Ideal.IsMaximal.isPrime inferInstance⟩,?_,le_rfl,point_projective_degree_le_one x⟩
  exact ringKrullDim_eq_zero_of_field _

theorem actual_finite_projective_budget {n:ℕ} {S:Set (ComplexCoords n)} (hS:S.Finite):
    ProjectiveVarietyBudget 0 S.ncard S := by
  classical
  let F:=hS.toFinset
  let x:Fin F.card → ComplexCoords n:=fun i=>(F.equivFin.symm i).val
  refine ⟨F.card,fun i=>{x i},fun _=>0,fun _=>1,?_,fun i=>⟨le_rfl,actual_point_projective_irred_budget (x i)⟩,?_⟩
  · ext z
    constructor
    · intro hz
      exact mem_iUnion.mpr ⟨F.equivFin ⟨z,hS.mem_toFinset.mpr hz⟩,by simp [x]⟩
    · intro hz
      obtain ⟨i,hi⟩:=mem_iUnion.mp hz
      have he:z=x i:=hi
      rw [he]
      exact hS.mem_toFinset.mp (F.equivFin.symm i).2
  · simpa [F,Set.ncard_eq_toFinset_card S hS]

theorem actual_projective_curve_translation_total_degree {n B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget 1 B V) (hp:(realPart V).Nonempty)
    (hl:¬ContainsRealLine (realPart V)) {t:RealCoords n} (ht:t≠0):
    ProjectiveVarietyBudget 0 (B^2) (V∩translated V (realEmbed t)) := by
  obtain ⟨hfin,hB⟩:=actual_projective_curve_translation_bound hV hp hl ht
  obtain ⟨m,P,d,b,hP,hpart,hdeg⟩:=actual_finite_projective_budget hfin
  exact ⟨m,P,d,b,hP,hpart,hdeg.trans hB⟩

end
end R163.Actual
