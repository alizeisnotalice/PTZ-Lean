import Directional.ActualOrthogonalStep
import Mathlib.Analysis.InnerProductSpace.Dual
namespace Directional
open Set Finset
open scoped BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000
variable {d m:ℕ}

def orthStepCost (m:ℕ):ℕ:=3+(2*m+6)+m*m*m+1+m.factorial+m+1
lemma orthStepCost_mono :Monotone orthStepCost:=by
  intro i j hij
  unfold orthStepCost
  gcongr
lemma orthStepCost_pos (m:ℕ):0 < orthStepCost m:=by unfold orthStepCost;omega

theorem actual_orthogonal_step (f:Fin m→EVec d)(hf:LinearIndependent ℝ f)(hm:2 ≤ m)
    (S:Set (EVec d))(hspan:S⊆Submodule.span ℝ (Set.range f))(b:ℕ)
    (hzero:∀ i,OrthComplexity d b (coordinateZero (fun j=>vectorForm (f j)) i S))
    (hslice:∀i j:Fin m,i < j→∀l:ℤ,OrthComplexity d b (ratioSlice (vectorForm (f i)) (vectorForm (f j)) l S)):
    OrthComplexity d (b+orthStepCost m) S:=by
  classical
  have hOld:∀i j,i≠j→∀l:ℤ,OrthComplexity d (b+3) (ratioSlice (vectorForm (f i)) (vectorForm (f j)) l S):=by
    intro i j hij l
    rcases lt_or_gt_of_ne hij with h|h
    · exact orth_widen (hslice i j h l) (by omega)
    · exact orth_ratioSlice_reverse _ _ S (hslice j i h) l
  let Z:=⋃ i:Fin m,coordinateZero (fun j=>vectorForm (f j)) i S
  have hZ:OrthComplexity d (b+m) Z:=by
    have H:=orth_fintype_cover (fun i=>coordinateZero (fun j=>vectorForm (f j)) i S) hzero (S:=Z) Subset.rfl
    simpa using H
  let P:Equiv.Perm (Fin m)→Set (EVec d):=fun σ=>pivotRemainder f σ S
  have hP:∀σ,OrthComplexity d ((b+3)+(2*m+6)+m*m*m+1) (P σ):=
    fun σ=>orth_pivot_region f hf hm S hspan σ (b+3) hOld
  have hPU:=orth_fintype_cover P hP (S:=⋃ σ,P σ) Subset.rfl
  have hPU':OrthComplexity d ((b+3)+(2*m+6)+m*m*m+1+m.factorial) (⋃σ,P σ):=by
    simpa [Fintype.card_perm] using hPU
  have hCov:S⊆Z∪⋃σ,P σ:=by
    intro u hu
    by_cases h0:∃i,⟪f i,u⟫_ℝ=0
    · obtain ⟨i,hi⟩:=h0
      exact Or.inl (mem_iUnion.mpr ⟨i,hu,hi⟩)
    · obtain ⟨σ,hσ⟩:=actual_pivot_exists f hf u
      exact Or.inr (mem_iUnion.mpr ⟨σ,hu,hσ,fun i hi=>h0 ⟨σ i,hi⟩⟩)
  let B:ℕ:=b+orthStepCost m-1
  have hB:B+1=b+orthStepCost m:=by dsimp [B];have H:=orthStepCost_pos m;omega
  rw [←hB]
  exact orth_hereditary (OrthComplexity.union
    (orth_widen hZ (by dsimp [B,orthStepCost];omega))
    (orth_widen hPU' (by dsimp [B,orthStepCost];omega))) hCov

/-- The actual Riesz vectors of an arbitrary coordinate chart on an
injectively embedded Euclidean subspace. Their Gram basis is taken
inside that containing subspace, not in a new nonorthogonal metric. -/
theorem actual_chart_vectors {d m:ℕ}(A:EVec m→ₗ[ℝ] EVec d)(hA:Function.Injective A)
    (U:EVec m≃ₗ[ℝ]EVec m):
    ∃ f:Fin m→EVec d,LinearIndependent ℝ f ∧
      Submodule.span ℝ (Set.range f)=LinearMap.range A ∧
      ∀i u,⟪f i,A u⟫_ℝ=coordForm i (U u):=by
  classical
  let W:=LinearMap.range A
  let T:EVec m≃ₗ[ℝ]W:=LinearEquiv.ofInjective A hA
  let g:Fin m→(W→ₗ[ℝ]ℝ):=fun i=>((coordForm i).comp U.toLinearMap).comp T.symm.toLinearMap
  let v:Fin m→W:=fun i=>(InnerProductSpace.toDual ℝ W).symm (g i).toContinuousLinearMap
  let f:Fin m→EVec d:=fun i=>(v i:EVec d)
  have hEval:∀ i w:_,⟪v i,w⟫_ℝ=g i w:=fun i w=>InnerProductSpace.toDual_symm_apply
  have hEvalA:∀ i u,⟪f i,A u⟫_ℝ=coordForm i (U u):=by
    intro i u
    change ⟪(v i:EVec d),(T u:EVec d)⟫_ℝ=_
    rw [←Submodule.coe_inner,hEval]
    change coordForm i (U (T.symm (T u)))=_
    rw [LinearEquiv.symm_apply_apply]
  have hv:LinearIndependent ℝ v:=by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha j
    let z:W:=T (U.symm (EuclideanSpace.single j 1))
    have hz:∀i,⟪v i,z⟫_ℝ=if i=j then 1 else 0:=by
      intro i
      rw [hEval]
      change coordForm i (U (T.symm (T (U.symm (EuclideanSpace.single j 1)))))=_
      rw [LinearEquiv.symm_apply_apply,LinearEquiv.apply_symm_apply]
      simp [coordForm]
    have H:=congrArg (fun w:W=>⟪w,z⟫_ℝ) ha
    change ⟪∑i,a i•v i,z⟫_ℝ=⟪(0:W),z⟫_ℝ at H
    rw [sum_inner,inner_zero_left] at H
    simp_rw [real_inner_smul_left,hz,mul_ite,mul_one,mul_zero] at H
    simpa using H
  have hRank:Module.finrank ℝ W=m:=by
    rw [←LinearEquiv.finrank_eq T,finrank_euclideanSpace_fin]
  have hSpanV:Submodule.span ℝ (Set.range v)=⊤:=hv.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin,hRank])
  have hSpanF:Submodule.span ℝ (Set.range f)=W:=by
    have H:=congrArg (Submodule.map W.subtype) hSpanV
    rw [Submodule.map_span,Submodule.map_top,Submodule.range_subtype] at H
    change Submodule.span ℝ ((fun a:W=>(a:EVec d)) '' Set.range v)=W at H
    rw [←Set.range_comp] at H
    exact H
  exact ⟨f,hv.map' W.subtype (LinearMap.ker_eq_bot.mpr Subtype.coe_injective),hSpanF,hEvalA⟩

/-- Uniform orthogonal complexity for the literal ordinary complexity
proof tree, including true nonorthogonal coordinate maps into subspaces. -/
theorem actual_complexity_orthogonal_embedded {m b:ℕ}{S:Set (EVec m)}(h:Complexity m b S):
    ∀ (d:ℕ)(A:EVec m→ₗ[ℝ]EVec d),Function.Injective A→
      OrthComplexity d (b*orthStepCost d) (A '' S):=by
  induction h with
  |@axis m b S v hv=>
    intro d A hA
    exact OrthComplexity.axis _ (A v) (by rintro _ ⟨u,hu,rfl⟩;obtain ⟨a,rfl⟩:=hv u hu;exact ⟨a,map_smul A a v⟩)
  |@widen m b S h ih=>
    intro d A hA
    exact orth_widen (ih d A hA) (Nat.mul_le_mul_right _ (Nat.le_succ _))
  |@union m b S T hs ht ihs iht=>
    intro d A hA
    rw [image_union]
    apply orth_widen (OrthComplexity.union (ihs d A hA) (iht d A hA))
    rw [Nat.succ_mul]
    have H:=orthStepCost_pos d
    omega
  |@linearImage m k b B hB S hS ih=>
    intro d A hA
    rw [image_image]
    exact ih d (A.comp B) (hA.comp hB)
  |@slice m b hm U S hz hs ihz ihs=>
    intro d A hA
    obtain ⟨f,hf,hSpan,hEval⟩:=actual_chart_vectors A hA U
    have hSpanA:A '' S⊆Submodule.span ℝ (Set.range f):=by
      rw [hSpan]
      rintro _ ⟨u,hu,rfl⟩;exact ⟨u,rfl⟩
    have hZero:∀i,OrthComplexity d (b*orthStepCost d) (coordinateZero (fun j=>vectorForm (f j)) i (A '' S)):=by
      intro i
      have he:A '' coordinateZero (fun j=>(coordForm j).comp U.toLinearMap) i S=
          coordinateZero (fun j=>vectorForm (f j)) i (A '' S):=by
        ext x;constructor
        · rintro ⟨u,hu,rfl⟩
          exact ⟨⟨u,hu.1,rfl⟩,by rw [vectorForm_apply,hEval];exact hu.2⟩
        · rintro ⟨⟨u,hu,rfl⟩,h0⟩
          exact ⟨u,⟨hu,by rw [vectorForm_apply,hEval] at h0;exact h0⟩,rfl⟩
      rw [←he]
      exact ihz i d A hA
    have hSlice:∀i j:Fin m,i < j→∀l:ℤ,OrthComplexity d (b*orthStepCost d)
        (ratioSlice (vectorForm (f i)) (vectorForm (f j)) l (A '' S)):=by
      intro i j hij l
      have he:A '' ratioSlice ((coordForm i).comp U.toLinearMap) ((coordForm j).comp U.toLinearMap) l S=
          ratioSlice (vectorForm (f i)) (vectorForm (f j)) l (A '' S):=by
        ext x;constructor
        · rintro ⟨u,hu,rfl⟩
          refine ⟨⟨u,hu.1,rfl⟩,?_⟩
          simp only [vectorForm_apply,hEval,LinearMap.comp_apply] at *
          exact hu.2
        · rintro ⟨⟨u,hu,rfl⟩,h0⟩
          refine ⟨u,⟨hu,?_⟩,rfl⟩
          simp only [vectorForm_apply,hEval,LinearMap.comp_apply] at *
          exact h0
      rw [←he]
      exact ihs i j hij l d A hA
    have hM:m ≤ d:=by simpa only [finrank_euclideanSpace_fin] using LinearMap.finrank_le_finrank_of_injective hA
    apply orth_widen (actual_orthogonal_step f hf hm (A '' S) hSpanA _ hZero hSlice)
    rw [Nat.succ_mul]
    exact Nat.add_le_add_left (orthStepCost_mono hM) _
theorem actual_complexity_orthogonal {d b:ℕ}{S:Set (EVec d)}(h:Complexity d b S):
    OrthComplexity d (b*orthStepCost d) S:=by
  simpa using actual_complexity_orthogonal_embedded h d LinearMap.id Function.injective_id
end
end Directional
