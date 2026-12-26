import Directional.ActualSectionGeometry
import Directional.ActualFixedRank
import Directional.ActualLiteralGapReverse
namespace Directional
open Set Finset Metric
open scoped ENNReal BigOperators InnerProductSpace Topology
noncomputable section
set_option maxHeartbeats 2600000
variable {D:ℕ}

/-- Uniform cover of every actual relatively compact section of the
positive cone, with all unit normals, unit tangent coordinate directions,
and all basepoints on the unit-distance section. -/
def UniformSectionCover (S:Set (EVec D))(lam:ℝ)(q K:ℕ):Prop:=
  ∀ ν e X₀:EVec D,‖ν‖=1→‖e‖=1→⟪ν,e⟫_ℝ=0→X₀∈unitSection ν→
    ∀ U:Set (EVec D),U⊆positiveCone S∩unitSection ν→IsCompact (closure U)→
      LiteralGapCover lam q K (sectionObservation e X₀ U)

theorem scalarWeight_literalCover_equiv {η:ℝ}(hη:0 < η)(hη1:η < 1/2)(F:Type*)(U:F→Set ℝ)
    (hU:∀i,BoundedReal (U i)):
    (∃ m:ℕ,∀i,scalarWeight η (U i) ≤ (m:ℕ∞))↔
      ∃ (lam:ℝ)(q K:ℕ),0 < lam ∧ lam < 1 ∧ ∀i,LiteralGapCover lam q K (U i):=by
  constructor
  · rintro ⟨m,hm⟩
    obtain ⟨K,hK,hh⟩:=scalar_annOrder_of_weight hη hη1 m
    refine ⟨1/2,m,gapBound m K,by norm_num,by norm_num,?_⟩
    intro i
    exact gapCover_literal (annOrder_complete_gap m K (hh _ ((hm i).trans (by exact_mod_cast Nat.le_succ m))) (hU i))
  · rintro ⟨lam,q,K,h0,h1,h⟩
    obtain ⟨M,hM⟩:=literalGapCover_annOrder h0 h1 q K
    obtain ⟨m,hm⟩:=actual_annOrder_scalar_bound hη hη1 q M
    exact ⟨m,fun i=>hm _ (hM _ (h i))⟩

theorem actual_fixed_finite_section_cover {η:ℝ}(hη:0 < η)(hη1:η < 1/2)(S:Set (EVec D))
    (hF:fixedWeight η S≠⊤):
    ∃ q K:ℕ,UniformSectionCover S (1/2) q K:=by
  obtain ⟨m,hm⟩:=ENat.ne_top_iff_exists.mp hF
  obtain ⟨K,hK,h⟩:=scalar_annOrder_of_weight hη hη1 m
  refine ⟨m,gapBound m K,?_⟩
  intro ν e X₀ hν he hO hX U hU hC
  let L:Form (EVec D):=(innerSL ℝ e).toLinearMap-⟪e,X₀⟫_ℝ•(innerSL ℝ ν).toLinearMap
  let H:Form (EVec D):=(innerSL ℝ ν).toLinearMap
  have hSub:sectionObservation e X₀ U⊆quotientValues S L H:=actual_section_coordinate S ν e X₀ U hU
  have hQ0:scalarWeight η (quotientValues S L H) ≤ fixedWeight η S:=by
    unfold fixedWeight
    exact le_iSup_of_le L (le_iSup (fun G : Form (EVec D) => scalarWeight η (quotientValues S L G)) H)
  have hQ:scalarWeight η (quotientValues S L H) ≤ (m:ℕ∞):=hQ0.trans hm.ge
  have hW:scalarWeight η (sectionObservation e X₀ U) ≤ ((m+1:ℕ):ℕ∞):=
    (scalarWeight_mono hSub).trans (hQ.trans (by exact_mod_cast Nat.le_succ m))
  exact gapCover_literal (annOrder_complete_gap m K (h _ hW) (sectionObservation_bounded e X₀ U hC))

def signedQuotient (S:Set (EVec D))(L H:Form (EVec D))(pos:Bool):Set ℝ:=
  {x|∃u∈S,(if pos then 0 < H u else H u < 0) ∧ x=L u/H u}

/-- Each finite witness in either sign class is realized on a genuine
finite subset of the appropriate unit-distance section. -/
theorem actual_signed_quotient_finite_section (S:Set (EVec D))(L H:Form (EVec D))
    (ν e:EVec D)(A B:ℝ)(hν:‖ν‖=1)(he:‖e‖=1)(hO:⟪ν,e⟫_ℝ=0)
    (hHnorm:0<‖formNormal H‖)
    (hH:∀u,H u=‖formNormal H‖*⟪ν,u⟫_ℝ)
    (hL:∀u,H u≠0→L u/H u=A+B*(⟪e,u⟫_ℝ/⟪ν,u⟫_ℝ))
    (pos:Bool)(T:Finset ℝ)(hT:(↑T:Set ℝ)⊆signedQuotient S L H pos):
    ∃ ν' U,‖ν'‖=1 ∧ ⟪ν',e⟫_ℝ=0 ∧ ν'∈unitSection ν' ∧
      U⊆positiveCone S∩unitSection ν' ∧ IsCompact (closure U) ∧
      (↑T:Set ℝ)⊆(fun x=> (if pos then B else -B)*x+A) '' sectionObservation e ν' U:=by
  classical
  have hU:∀ q:T,∃u∈S,(if pos then 0 < H u else H u < 0)∧q.val=L u/H u:=fun q=>hT q.property
  choose u hu hSign hEq using hU
  let ν':EVec D:=if pos then ν else -ν
  have hν':‖ν'‖=1:=by cases pos <;> simp [ν',hν]
  have hO':⟪ν',e⟫_ℝ=0:=by cases pos <;> simp [ν',hO]
  have hEν:⟪e,ν'⟫_ℝ=0:=by rw [real_inner_comm];exact hO'
  have hνS:ν'∈unitSection ν':=by unfold unitSection;rw [mem_setOf_eq,real_inner_self_eq_norm_sq,hν'];norm_num
  have hDen:∀ q:T,0<⟪ν',u q⟫_ℝ:=by
    intro q
    have hh:=hSign q
    rw [hH] at hh
    cases pos
    · change 0<⟪-ν,u q⟫_ℝ
      rw [inner_neg_left]
      have ht:‖formNormal H‖*⟪ν,u q⟫_ℝ < 0:=hh
      exact neg_pos.mpr (neg_of_mul_neg_right ht hHnorm.le)
    · change 0<⟪ν,u q⟫_ℝ
      have ht:0<‖formNormal H‖*⟪ν,u q⟫_ℝ:=hh
      exact pos_of_mul_pos_right ht hHnorm.le
  let v:T→EVec D:=fun q=>(⟪ν',u q⟫_ℝ)⁻¹•u q
  let U:=Set.range v
  have hUs:U⊆positiveCone S∩unitSection ν':=by
    rintro _ ⟨q,rfl⟩
    refine ⟨⟨u q,hu q,_,inv_pos.mpr (hDen q),rfl⟩,?_⟩
    change ⟪ν',(⟪ν',u q⟫_ℝ)⁻¹•u q⟫_ℝ=1
    rw [real_inner_smul_right,inv_mul_cancel₀ (hDen q).ne']
  have hUf:U.Finite:=Set.finite_range v
  have hUc:IsCompact (closure U):=by rw [hUf.isClosed.closure_eq];exact hUf.isCompact
  refine ⟨ν',U,hν',hO',hνS,hUs,hUc,?_⟩
  intro x hx
  let q:T:=⟨x,hx⟩
  refine ⟨⟪e,v q-ν'⟫_ℝ,⟨v q,⟨q,rfl⟩,rfl⟩,?_⟩
  have hne:H (u q)≠0:=by
    have h:=hSign q
    cases pos
    · exact ne_of_lt h
    · exact ne_of_gt h
  have hQ:=hEq q
  have hRel:=hL (u q) hne
  change (if pos then B else -B)*⟪e,v q-ν'⟫_ℝ+A=x
  rw [inner_sub_right,hEν,sub_zero]
  change (if pos then B else -B)*⟪e,(⟪ν',u q⟫_ℝ)⁻¹•u q⟫_ℝ+A=x
  rw [real_inner_smul_right]
  change x=L (u q)/H (u q) at hQ
  rw [hQ,hRel]
  cases pos
  · change -B*((⟪-ν,u q⟫_ℝ)⁻¹*⟪e,u q⟫_ℝ)+A=A+B*(⟪e,u q⟫_ℝ/⟪ν,u q⟫_ℝ)
    rw [inner_neg_left,inv_neg,div_eq_mul_inv]
    ring
  · change B*((⟪ν,u q⟫_ℝ)⁻¹*⟪e,u q⟫_ℝ)+A=A+B*(⟪e,u q⟫_ℝ/⟪ν,u q⟫_ℝ)
    rw [div_eq_mul_inv];ring

theorem actual_section_cover_fixed_finite {η lam:ℝ}(hη:0 < η)(hη1:η < 1/2)
    (h0:0 < lam)(h1:lam < 1)(S:Set (EVec D))(q K:ℕ)(hS:UniformSectionCover S lam q K):
    fixedWeight η S≠⊤:=by
  obtain ⟨M,hM⟩:=literalGapCover_annOrder h0 h1 q K
  obtain ⟨m,hm⟩:=actual_annOrder_scalar_bound hη hη1 q M
  have hAll:fixedWeight η S ≤ ((2*m+1:ℕ):ℕ∞):=by
    refine iSup_le (fun L=>iSup_le (fun H=>?_))
    change scalarWeight η (quotientValues S L H) ≤ ((2*m+1:ℕ):ℕ∞)
    by_cases hH:H=0
    · have he:quotientValues S L H=∅:=by simp [quotientValues,hH]
      rw [he,scalarWeight_empty]
      exact zero_le _
    rcases actual_form_orth_decomposition H L hH with ⟨a,ha⟩|⟨ν,e,A,B,hν,he,hO,hB,hHf,hLf⟩
    · have hSub:quotientValues S L H⊆{a}:=by
        rintro x ⟨u,hu,hn,rfl⟩;exact ha u hn
      exact ((scalarWeight_mono hSub).trans (scalarWeight_singleton hη1)).trans (by exact_mod_cast (show 1 ≤ 2*m+1 by omega))
    · have hNorm:0<‖formNormal H‖:=norm_pos_iff.mpr (formNormal_ne_zero hH)
      have hSigned:∀ pos:Bool,scalarWeight η (signedQuotient S L H pos) ≤ (m:ℕ∞):=by
        intro pos
        apply scalarWeight_le_iff.mpr
        intro ht
        obtain ⟨T,hT,hTree⟩:=scalarTree_finite_witness ht
        obtain ⟨ν',U,hν',hO',hX,hU,hUc,hSub⟩:=
          actual_signed_quotient_finite_section S L H ν e A B hν he hO hNorm hHf hLf pos T hT
        have hCover:=hS ν' e ν' hν' he hO' hX U hU hUc
        have hW:=hm _ (hM _ hCover)
        have hWt:scalarWeight η (↑T:Set ℝ) ≤ (m:ℕ∞):=
          (scalarWeight_mono hSub).trans ((scalarWeight_affine_le _ A η _).trans hW)
        exact (scalarWeight_le_iff.mp hWt) hTree
      have hUnion:quotientValues S L H=signedQuotient S L H true∪signedQuotient S L H false:=by
        ext x
        constructor
        · rintro ⟨u,hu,hn,rfl⟩
          rcases lt_or_gt_of_ne hn with h|h
          · exact Or.inr ⟨u,hu,h,rfl⟩
          · exact Or.inl ⟨u,hu,h,rfl⟩
        · rintro (⟨u,hu,h,rfl⟩|⟨u,hu,h,rfl⟩)
          · exact ⟨u,hu,ne_of_gt h,rfl⟩
          · exact ⟨u,hu,ne_of_lt h,rfl⟩
      rw [hUnion]
      have hW:scalarWeight η (signedQuotient S L H true∪signedQuotient S L H false) ≤ (m:ℕ∞)+(m:ℕ∞):=
        (scalarWeight_union η _ _).trans (add_le_add (hSigned true) (hSigned false))
      exact hW.trans (by rw [←ENat.coe_add];exact_mod_cast (show m+m ≤ 2*m+1 by omega))
  exact fun ht=>by rw [ht] at hAll;exact (not_le_of_gt (ENat.coe_lt_top _)) hAll

/-- Fixed observations exactly characterize the literal section test,
with all geometric quantifiers (not just a particular chart). -/
theorem actual_section_cover_iff_fixed {η:ℝ}(hη:0 < η)(hη1:η < 1/2)(S:Set (EVec D)):
    (∃lam q K,0 < lam ∧ lam < 1 ∧ UniformSectionCover S lam q K)↔fixedWeight η S≠⊤:=by
  constructor
  · rintro ⟨lam,q,K,h0,h1,h⟩
    exact actual_section_cover_fixed_finite hη hη1 h0 h1 S q K h
  · intro h
    obtain ⟨q,K,hq⟩:=actual_fixed_finite_section_cover hη hη1 S h
    exact ⟨1/2,q,K,by norm_num,by norm_num,hq⟩

theorem actual_section_failure_hasKakeya {η:ℝ}(hD:2 ≤ D)(hη:0 < η)(hη1:η < 1/2)(S:Set (EVec D))
    (hS:¬∃lam q K,0 < lam ∧ lam < 1 ∧ UniformSectionCover S lam q K):HasKakeyaType MeasureTheory.volume S:=by
  have hF:fixedWeight η S=⊤:=by
    by_contra hn
    exact hS ((actual_section_cover_iff_fixed hη hη1 S).mpr hn)
  have hR:adaptiveWeight η S=⊤:=top_unique (hF ▸ fixedWeight_le_adaptive η S)
  exact actual_infinite_rank_hasKakeya hD S hη hη1 hR

theorem actual_section_characterization_two {η:ℝ}(hη:0 < η)(hη1:η < 1/2)(S:Set (EVec 2)):
    (∃lam q K,0 < lam ∧ lam < 1 ∧ UniformSectionCover S lam q K)↔HasFiniteRank η S:=by
  rw [actual_section_cover_iff_fixed hη hη1,actual_fixedWeight_eq_adaptive_two]
  rfl
end
end Directional
