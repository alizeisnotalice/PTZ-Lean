import R163.ActualPolynomialGenericFibers
import R163.ActualQuadraticApplications

/-! Mixed-degree Bezout for arbitrary polynomial cuts, and a finite
nonzero-gate count even with excess components on the gate's zero set. -/
namespace R163.Actual
open Set MvPolynomial Polynomial Ideal
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 3000000

theorem actual_projective_univ_degree (n:ℕ):
    ProjectiveIrredBudget n 1 (univ:Set (ComplexCoords n)) := by
  have hU:=affine_univ_budget n
  refine ⟨hU.1,hU.2.1,le_rfl,?_⟩
  obtain ⟨B,G,hB,hG,hcount⟩:=actual_generic_projective_count_positive hU.1 hU.2.1
  obtain ⟨E,hE,hEn⟩:=actual_generic_no_infinity hU.1 hU.2.1
  refine ⟨G*E,mul_ne_zero hG hE,fun C hC=>?_⟩
  rw [map_mul] at hC
  have hf:=(hcount C (left_ne_zero_of_mul hC)).1
  have he:=projective_section_affine_eq_of_no_infty hU.1.1 C (hEn C (right_ne_zero_of_mul hC))
  have hF:(affineComplexSection (univ:Set (ComplexCoords n)) C).Finite:=
    ((he ▸ hf)).of_finite_image (affine_projective_embedding_inj n).injOn
  refine ⟨hf,?_⟩
  rw [he,Set.ncard_image_of_injective _ (affine_projective_embedding_inj n)]
  apply (Set.ncard_le_one hF).mpr
  intro x hx y hy
  by_contra hxy
  let f(t:ℂ):ComplexCoords n:=x+t • (y-x)
  have hfi:Function.Injective f:=by
    intro a b hab
    have H:a • (y-x)=b • (y-x):=add_left_cancel hab
    exact smul_left_injective ℂ (by simpa [sub_eq_zero,eq_comm] using hxy) H
  have hs:f '' (univ:Set ℂ)⊆affineComplexSection (univ:Set (ComplexCoords n)) C:=by
    rintro _ ⟨t,_,rfl⟩
    refine ⟨mem_univ _,fun i=>?_⟩
    have h1:=hx.2 i
    have h2:=hy.2 i
    simp only [f,Pi.add_apply,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,mul_add,mul_sub,Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    have hh:(∑ j:Fin n,C i j.succ*(t*(y j)))=t*∑ j:Fin n,C i j.succ*y j:=by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring
    have hh':(∑ j:Fin n,C i j.succ*(t*(x j)))=t*∑ j:Fin n,C i j.succ*x j:=by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j _;ring
    rw [hh,hh']
    linear_combination (1-t)*h1+t*h2
  exact ((Set.infinite_univ.image hfi.injOn).mono hs) hF

theorem actual_irred_arbitrary_poly_cut {n d B:ℕ} {V:Set (ComplexCoords (n+1))}
    (hV:ProjectiveIrredBudget d B V) (P:CoordRing (n+1)):
    ProjectiveVarietyBudget d (B*max 1 P.totalDegree) (V∩{x|MvPolynomial.eval x P=0}) := by
  by_cases hP:P∈vanishingIdeal V
  · have he:V∩{x|MvPolynomial.eval x P=0}=V:=inter_eq_left.mpr (fun x hx=>hP x hx)
    rw [he]
    exact ⟨1,fun _=>V,fun _=>d,fun _=>B,by ext x;simp,fun _=>⟨le_rfl,hV⟩,
      by simpa using Nat.mul_le_mul_left B (le_max_left 1 P.totalDegree)⟩
  · cases d with
    | zero=>
      have hfin:V.Finite:=actual_zero_dim_finite hV.1.1 (le_of_eq hV.2.1)
      obtain ⟨c,hc⟩:=irred_finite_polynomial_image_constant hV.1 P (hfin.image _)
      have hc0:c≠0:=by intro h;exact hP (fun x hx=>hc x hx ▸ h)
      have he:V∩{x|MvPolynomial.eval x P=0}=∅:=by
        apply eq_empty_iff_forall_notMem.mpr
        rintro x ⟨hx,hz⟩
        exact hc0 ((hc x hx).symm.trans hz)
      rw [he]
      exact ⟨0,Fin.elim0,Fin.elim0,Fin.elim0,by simp,(fun i=>Fin.elim0 i),by simp⟩
    | succ d=>
      obtain ⟨m,W,e,b,hW,hWi,hb⟩:=actual_polynomial_cut_degree_full hV P hP
      exact ⟨m,W,e,b,hW,fun i=>⟨(hWi i).1.trans (Nat.le_succ _),(hWi i).2⟩,
        hb.trans (Nat.mul_le_mul_left B (le_max_right 1 _))⟩

theorem actual_projective_variety_poly_cut {n k B:ℕ} {V:Set (ComplexCoords (n+1))}
    (hV:ProjectiveVarietyBudget k B V) (P:CoordRing (n+1)):
    ProjectiveVarietyBudget k (B*max 1 P.totalDegree) (V∩{x|MvPolynomial.eval x P=0}) := by
  classical
  obtain ⟨m,W,d,b,hW,hWi,hb⟩:=hV
  choose r Q e c hQ hQi hcb using fun i=>actual_irred_arbitrary_poly_cut (hWi i).2 P
  let I:=Σ i:Fin m,Fin (r i)
  let E:=Fintype.equivFin I
  let S:=fun j:Fin (Fintype.card I)=>Q (E.symm j).1 (E.symm j).2
  let f:=fun j:Fin (Fintype.card I)=>e (E.symm j).1 (E.symm j).2
  let g:=fun j:Fin (Fintype.card I)=>c (E.symm j).1 (E.symm j).2
  refine ⟨Fintype.card I,S,f,g,?_,?_ ,?_⟩
  · ext x
    constructor
    · rintro ⟨hx,hx0⟩
      rw [hW] at hx
      obtain ⟨i,hi⟩:=mem_iUnion.mp hx
      have hxQ:x∈W i∩{x|MvPolynomial.eval x P=0}:=⟨hi,hx0⟩
      rw [hQ i] at hxQ
      obtain ⟨j,hj⟩:=mem_iUnion.mp hxQ
      exact mem_iUnion.mpr ⟨E ⟨i,j⟩,by
        change x∈Q (E.symm (E ⟨i,j⟩)).1 (E.symm (E ⟨i,j⟩)).2
        rw [Equiv.symm_apply_apply]
        exact hj⟩
    · intro hx
      obtain ⟨j,hj⟩:=mem_iUnion.mp hx
      let i:=(E.symm j).1
      have hxQ:x∈W i∩{x|MvPolynomial.eval x P=0}:=by
        rw [hQ i]
        exact mem_iUnion.mpr ⟨(E.symm j).2,hj⟩
      exact ⟨hW.symm ▸ mem_iUnion.mpr ⟨i,hxQ.1⟩,hxQ.2⟩
  · intro j
    exact ⟨(hQi _ _).1.trans (hWi _).1,(hQi _ _).2⟩
  · have hsum:(∑ j,g j)=∑ i:Fin m,∑ j:Fin (r i),c i j:=by
      calc
        _=∑ u:I,c u.1 u.2:=Fintype.sum_equiv E.symm _ _ (fun _=>rfl)
        _=_:=Fintype.sum_sigma _
    rw [hsum]
    calc
      _≤∑ i:Fin m,b i*max 1 P.totalDegree:=Finset.sum_le_sum (fun i _=>hcb i)
      _=(∑ i:Fin m,b i)*max 1 P.totalDegree:=by rw [Finset.sum_mul]
      _≤B*max 1 P.totalDegree:=Nat.mul_le_mul_right _ hb

theorem actual_projective_variety_poly_cuts {n k B:ℕ} {V:Set (ComplexCoords (n+1))}
    (hV:ProjectiveVarietyBudget k B V) (L:List (CoordRing (n+1))):
    ProjectiveVarietyBudget k (B*(L.map (fun P=>max 1 P.totalDegree)).prod)
      {x∈V|∀ P∈L,MvPolynomial.eval x P=0}:=by
  induction L generalizing V B with
  | nil=>simpa using hV
  | cons P L ih=>
    have H:=ih (actual_projective_variety_poly_cut hV P)
    have he:{x∈V|∀ p∈P::L,MvPolynomial.eval x p=0}=
        {x∈V∩{x|MvPolynomial.eval x P=0}|∀ p∈L,MvPolynomial.eval x p=0}:=by
      ext x
      simp [List.mem_cons, and_assoc]
    rw [he,List.map_cons,List.prod_cons,←mul_assoc]
    exact H

theorem actual_finite_nonzero_gate_irred {n:ℕ} {W:Set (ComplexCoords n)}
    (hW:IsIrreducibleAlgebraic W) (G:CoordRing n)
    (hfinite:(W∩{x|MvPolynomial.eval x G≠0}).Finite):
    (W∩{x|MvPolynomial.eval x G≠0}).Subsingleton:=by
  intro x hx y hy
  funext i
  let T:=hfinite.toFinset
  let P:=∏ z∈T,(MvPolynomial.X i-MvPolynomial.C (z i))
  have hP:P*G∈vanishingIdeal W:=by
    intro z hz
    rw [map_mul]
    by_cases hg:MvPolynomial.eval z G=0
    · rw [hg,mul_zero]
    · have hm:z∈T:=hfinite.mem_toFinset.mpr ⟨hz,hg⟩
      have H:MvPolynomial.eval z P=0:=by
        rw [show P=∏ z∈T,(MvPolynomial.X i-MvPolynomial.C (z i)) from rfl,map_prod]
        exact Finset.prod_eq_zero hm (by simp)
      rw [H,zero_mul]
  haveI:(vanishingIdeal W).IsPrime:=hW.2
  have hG:G∉vanishingIdeal W:=fun H=>hx.2 (H x hx.1)
  have hP':P∈vanishingIdeal W:=(hW.2.mem_or_mem hP).resolve_right hG
  obtain ⟨z,hz,hzI⟩:=Ideal.IsPrime.prod_mem_iff.mp hP'
  have ha:=hzI x hx.1
  have hb:=hzI y hy.1
  simp only [map_sub,MvPolynomial.eval_X,MvPolynomial.eval_C,sub_eq_zero] at ha hb
  exact ha.trans hb.symm

theorem actual_finite_nonzero_gate_degree_le {n k B:ℕ} {V:Set (ComplexCoords n)}
    (hV:ProjectiveVarietyBudget k B V) (G:CoordRing n)
    (hfinite:(V∩{x|MvPolynomial.eval x G≠0}).Finite):
    (V∩{x|MvPolynomial.eval x G≠0}).ncard≤B:=by
  obtain ⟨m,W,d,b,hW,hWi,hb⟩:=hV
  let U:=fun i:Fin m=>W i∩{x|MvPolynomial.eval x G≠0}
  have hU:∀ i,U i⊆V∩{x|MvPolynomial.eval x G≠0}:=by
    intro i x hx
    exact ⟨hW.symm ▸ mem_iUnion.mpr ⟨i,hx.1⟩,hx.2⟩
  have hUf:∀ i,(U i).Finite:=fun i=>hfinite.subset (hU i)
  have hUc:∀ i,(U i).ncard≤b i:=fun i=>
    ((Set.ncard_le_one (hUf i)).mpr (actual_finite_nonzero_gate_irred (hWi i).2.1 G (hUf i))).trans (hWi i).2.2.2.1
  have he:V∩{x|MvPolynomial.eval x G≠0}=⋃ i,U i:=by
    rw [hW]
    ext x
    simp [U,exists_and_right]
  let F:=Finset.univ.biUnion (fun i:Fin m=>(hUf i).toFinset)
  have hF:hfinite.toFinset=F:=by
    ext x
    simp only [F,Set.Finite.mem_toFinset,Finset.mem_biUnion,Finset.mem_univ,true_and]
    change x∈V∩{x|MvPolynomial.eval x G≠0} ↔ ∃ i:Fin m,x∈U i
    rw [he,Set.mem_iUnion]
  rw [Set.ncard_eq_toFinset_card _ hfinite,hF]
  apply (Finset.card_biUnion_le).trans
  exact (Finset.sum_le_sum (fun i _=>by rw [←Set.ncard_eq_toFinset_card _ (hUf i)];exact hUc i)).trans hb

end
end R163.Actual
