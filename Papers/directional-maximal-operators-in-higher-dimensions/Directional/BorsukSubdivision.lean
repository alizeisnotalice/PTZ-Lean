import Directional.BorsukTower
namespace Directional.Borsuk
open Finset Finsupp
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2400000
variable {A B:Type*}[DecidableEq A][DecidableEq B]

/-- Barycentric subdivision on the augmented chain of one simplex. -/
def subdivSimplex (s:Finset A):Chain (Finset A):=
  if hn:s.Nonempty then cone s (∑ a:s,subdivSimplex (s.erase a.val))
  else simplex ∅
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem a.property

def subdivide : Chain A→ₗ[F₂]Chain (Finset A):=extendChain subdivSimplex
@[simp] lemma subdivide_simplex (s:Finset A):subdivide (simplex s)=subdivSimplex s:=
  extendChain_simplex _ _
lemma subdivSimplex_empty :subdivSimplex (∅:Finset A)=simplex ∅:=by
  rw [subdivSimplex];simp
lemma subdivSimplex_nonempty (s:Finset A)(hs:s.Nonempty):
    subdivSimplex s=cone s (∑ a∈s,subdivSimplex (s.erase a)):=by
  rw [subdivSimplex,dif_pos hs]
  congr 1
  rw [←Finset.sum_attach s];rfl

theorem subdivide_boundary_simplex (s:Finset A):
    boundary (subdivSimplex s)=subdivide (boundary (simplex s)):=by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  by_cases hs:s.Nonempty
  · let c:Chain A:=boundary (simplex s)
    have hEq:subdivSimplex s=cone s (subdivide c):=by
      rw [subdivSimplex_nonempty s hs]
      unfold c
      simp only [boundary_simplex,map_sum,subdivide_simplex]
    have hc:boundary (subdivide c)=0:=by
      unfold c
      rw [boundary_simplex,map_sum,map_sum]
      have hF:∀ a∈s,boundary (subdivide (simplex (s.erase a)))=
          subdivide (boundary (simplex (s.erase a))):=
        fun a ha=>by rw [subdivide_simplex];exact ih _ (Finset.erase_ssubset ha)
      rw [Finset.sum_congr rfl hF,←map_sum,←map_sum,←boundary_simplex,boundary_sq,map_zero]
    rw [hEq]
    have H:=boundary_cone s (subdivide c)
    rw [hc,map_zero,add_zero] at H
    exact H
  · have h0:s=∅:=Finset.not_nonempty_iff_eq_empty.mp hs
    simp [h0,subdivSimplex_empty]
theorem subdivide_boundary (c:Chain A):boundary (subdivide c)=subdivide (boundary c):=by
  have h:(boundary.comp subdivide:Chain A→ₗ[F₂]Chain (Finset A))=subdivide.comp boundary:=
    chainMap_ext (fun s=>by simpa only [LinearMap.comp_apply,subdivide_simplex] using subdivide_boundary_simplex s)
  exact LinearMap.congr_fun h c

/-- Every vertex flag is a nested chain of nonempty subsets of its original
simplex; the chain degree is preserved by subdivision. -/
def FlagIn (s:Finset A)(T:Finset (Finset A)):Prop:=
  T.card=s.card ∧ (∀ t∈T,t.Nonempty ∧ t⊆s) ∧ (∀ a∈T,∀ b∈T,a⊆b ∨ b⊆a)

theorem subdivSimplex_support (s:Finset A):Supported (FlagIn s) (subdivSimplex s):=by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  by_cases hs:s.Nonempty
  · rw [subdivSimplex_nonempty s hs]
    have hS:Supported (fun T=>T.card+1=s.card ∧
          (∀ t∈T,t.Nonempty ∧ t⊂s) ∧ (∀ a∈T,∀ b∈T,a⊆b∨b⊆a))
        (∑ a∈s,subdivSimplex (s.erase a)):=by
      refine supported_sum s _ (fun a ha=>supported_mono (ih _ (Finset.erase_ssubset ha)) ?_)
      intro T hT
      have hCard:T.card=(s.erase a).card:=hT.1
      refine ⟨by rw [hCard,Finset.card_erase_of_mem ha];have hh:=Finset.card_pos.mpr hs;omega,?_,hT.2.2⟩
      intro t ht
      exact ⟨(hT.2.1 t ht).1,Finset.ssubset_of_subset_of_ssubset (hT.2.1 t ht).2 (Finset.erase_ssubset ha)⟩
    refine supported_cone hS _ s ?_
    intro T hT hnot
    refine ⟨by rw [Finset.card_insert_of_notMem hnot,hT.1],?_,?_⟩
    · intro t ht
      rcases Finset.mem_insert.mp ht with rfl|ht
      · exact ⟨hs,Subset.rfl⟩
      · exact ⟨(hT.2.1 t ht).1,(hT.2.1 t ht).2.subset⟩
    · intro a ha b hb
      rcases Finset.mem_insert.mp ha with hea|haT
      · rcases Finset.mem_insert.mp hb with heb|hbT
        · rw [hea,heb];exact Or.inl Subset.rfl
        · rw [hea];exact Or.inr (hT.2.1 b hbT).2.subset
      · rcases Finset.mem_insert.mp hb with heb|hbT
        · rw [heb];exact Or.inl (hT.2.1 a haT).2.subset
        · exact hT.2.2 a haT b hbT
  · have h0:s=∅:=Finset.not_nonempty_iff_eq_empty.mp hs
    subst s
    rw [subdivSimplex_empty]
    exact supported_simplex (by simp [FlagIn])

/-- The induced equivalence on the vertices of a barycentric subdivision. -/
def faceEquiv (e:A≃B):Finset A≃Finset B where
  toFun s:=s.map e.toEmbedding
  invFun s:=s.map e.symm.toEmbedding
  left_inv s:=by simp [Finset.map_map]
  right_inv s:=by simp [Finset.map_map]
@[simp] lemma faceEquiv_apply (e:A≃B)(s:Finset A):faceEquiv e s=s.map e.toEmbedding:=rfl
lemma faceEquiv_involution (e:A≃A)(he:∀ a,e (e a)=a):
    ∀ s,faceEquiv e (faceEquiv e s)=s:=map_involution e he

theorem subdiv_relabel_simplex (e:A≃B)(s:Finset A):
    relabel (faceEquiv e) (subdivSimplex s)=subdivSimplex (s.map e.toEmbedding):=by
  classical
  induction s using Finset.strongInductionOn
  rename_i s ih
  by_cases hs:s.Nonempty
  · rw [subdivSimplex_nonempty s hs,subdivSimplex_nonempty _ (hs.map),relabel_cone,map_sum]
    congr 1
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro a ha
    rw [ih _ (Finset.erase_ssubset ha)]
    congr 1;simp
  · have h0:s=∅:=Finset.not_nonempty_iff_eq_empty.mp hs
    simp [h0,subdivSimplex_empty]
theorem subdiv_relabel (e:A≃B)(c:Chain A):
    relabel (faceEquiv e) (subdivide c)=subdivide (relabel e c):=by
  have h:(relabel (faceEquiv e)).comp subdivide=subdivide.comp (relabel e):=
    chainMap_ext (fun s=>by simpa only [LinearMap.comp_apply,subdivide_simplex,relabel_simplex] using subdiv_relabel_simplex e s)
  exact LinearMap.congr_fun h c
end
end Directional.Borsuk
