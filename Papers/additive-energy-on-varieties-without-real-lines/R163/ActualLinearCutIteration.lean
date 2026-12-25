import R163.ActualGenericSectionCount

/-! Arbitrary repeated affine hyperplane intersections preserve total
actual projective degree even when excess-dimensional components persist. -/
namespace R163.Actual
open Set Ideal MvPolynomial
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

theorem actual_irred_linear_cut_budget {n d B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveIrredBudget d B V) (a:ComplexCoords (n+1)):
    ProjectiveVarietyBudget d B (V∩{x|MvPolynomial.eval x (affineRowPoly a)=0}) := by
  by_cases ha:affineRowPoly a∈vanishingIdeal V
  · have he:V∩{x|MvPolynomial.eval x (affineRowPoly a)=0}=V:=
      inter_eq_left.mpr (fun x hx=>ha x hx)
    rw [he]
    refine ⟨1,fun _=>V,fun _=>d,fun _=>B,?_,fun _=>⟨le_rfl,hV⟩,?_⟩
    · ext x; simp
    · simp
  · cases d with
    | zero=>
      have hfin:V.Finite:=actual_zero_dim_finite hV.1.1 (le_of_eq hV.2.1)
      obtain ⟨c,hc⟩:=irred_finite_polynomial_image_constant hV.1 (affineRowPoly a) (hfin.image _)
      have hc0:c≠0:=by intro h;exact ha (fun x hx=>hc x hx ▸ h)
      have he:V∩{x|MvPolynomial.eval x (affineRowPoly a)=0}=∅:=by
        apply eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hx,hz⟩
        exact hc0 ((hc x hx).symm.trans hz)
      rw [he]
      exact ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,by simp,(fun i=>Fin.elim0 i),by simp⟩
    | succ d=>
      obtain ⟨m,W,e,b,he,hWe,hB⟩:=actual_linear_cut_degree_sum hV a ha
      exact ⟨m,W,e,b,he,fun i=>⟨(hWe i).1.trans (Nat.le_succ _),(hWe i).2⟩,hB⟩

theorem actual_projective_variety_linear_cut {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveVarietyBudget k B V) (a:ComplexCoords (n+1)):
    ProjectiveVarietyBudget k B (V∩{x|MvPolynomial.eval x (affineRowPoly a)=0}) := by
  classical
  obtain ⟨m,W,d,b,hW,hWi,hb⟩:=hV
  choose r P e c hP hPi hcb using fun i=>actual_irred_linear_cut_budget (hWi i).2 a
  let I:=Σ i:Fin m,Fin (r i)
  let E:=Fintype.equivFin I
  let Q:=fun j:Fin (Fintype.card I)=>P (E.symm j).1 (E.symm j).2
  let f:=fun j:Fin (Fintype.card I)=>e (E.symm j).1 (E.symm j).2
  let g:=fun j:Fin (Fintype.card I)=>c (E.symm j).1 (E.symm j).2
  refine ⟨Fintype.card I,Q,f,g,?_,?_ ,?_⟩
  · ext x
    constructor
    · rintro ⟨hx,hx0⟩
      rw [hW] at hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      have hxP:x∈W i∩{x|MvPolynomial.eval x (affineRowPoly a)=0}:=⟨hi,hx0⟩
      rw [hP i] at hxP
      obtain ⟨j,hj⟩:=mem_iUnion.mp hxP
      exact mem_iUnion.mpr ⟨E ⟨i,j⟩,by
        change x∈P (E.symm (E ⟨i,j⟩)).1 (E.symm (E ⟨i,j⟩)).2
        rw [Equiv.symm_apply_apply]
        exact hj⟩
    · intro hx
      obtain ⟨j,hj⟩:=mem_iUnion.mp hx
      let i:=(E.symm j).1
      have hxP:x∈W i∩{x|MvPolynomial.eval x (affineRowPoly a)=0}:=by
        rw [hP i]
        exact mem_iUnion.mpr ⟨(E.symm j).2,hj⟩
      exact ⟨hW.symm ▸ mem_iUnion.mpr ⟨i,hxP.1⟩,hxP.2⟩
  · intro j
    exact ⟨(hPi _ _).1.trans (hWi _).1,(hPi _ _).2⟩
  · have hsum:(∑ j,g j)=∑ i:Fin m,∑ j:Fin (r i),c i j:=by
      calc
        _=∑ u:I,c u.1 u.2:=Fintype.sum_equiv E.symm _ _ (fun _=>rfl)
        _=_:=Fintype.sum_sigma _
    rw [hsum]
    exact (Finset.sum_le_sum (fun i _=>hcb i)).trans hb

theorem actual_projective_variety_linear_cuts {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveVarietyBudget k B V) (L:List (ComplexCoords (n+1))):
    ProjectiveVarietyBudget k B {x∈V|∀ a∈L,MvPolynomial.eval x (affineRowPoly a)=0} := by
  induction L generalizing V with
  | nil=>simpa using hV
  | cons a L ih=>
    have H:=ih (actual_projective_variety_linear_cut hV a)
    have he:{x∈V|∀ p∈a::L,MvPolynomial.eval x (affineRowPoly p)=0}=
        {x∈V∩{x|MvPolynomial.eval x (affineRowPoly a)=0}|∀ p∈L,MvPolynomial.eval x (affineRowPoly p)=0}:=by
      ext x
      simp [List.mem_cons, and_assoc]
    rw [he]
    exact H

end
end R163.Actual
