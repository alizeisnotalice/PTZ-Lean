import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Pairwise
namespace PlanarFourier.OST
open Finset
open scoped Classical
noncomputable section

/-! Shared exact finite greedy selection for density and energy. The
deleted tiles are always a subset of the original finite collection;
each selected good core is nonempty, and no later core survives an
earlier deletion. Priority maximality applies to the actual residual,
not an externally supplied certificate of successful selection. -/
structure ForestStep (Tile Top:Type*) where
  top : Top
  core : Finset Tile
  removed : Finset Tile

variable {Tile Top Score:Type*} [DecidableEq Tile] [DecidableEq Top] [LinearOrder Score]

def forestRemoved (L:List (ForestStep Tile Top)) : Finset Tile :=
  L.foldr (fun a S=>a.removed∪S) ∅

lemma mem_forestRemoved (L:List (ForestStep Tile Top)) (t:Tile) :
    t∈forestRemoved L ↔ ∃ a∈L,t∈a.removed := by
  induction L with
  | nil => simp [forestRemoved]
  | cons a L ih => simp only [forestRemoved,List.foldr_cons,mem_union,List.mem_cons]
                   change t∈a.removed∨t∈forestRemoved L ↔ _
                   rw [ih]
                   constructor
                   · rintro (h|⟨b,hb,ht⟩)
                     · exact ⟨a,Or.inl rfl,h⟩
                     · exact ⟨b,Or.inr hb,ht⟩
                   · rintro ⟨b,(rfl|hb),ht⟩
                     · exact Or.inl ht
                     · exact Or.inr ⟨b,hb,ht⟩

/-- Retained-data greedy variant: for every selected step, its
deletion *equals* all members of the original residual lying in the
specified top deletion region. This allows an exact cross-step
geometric contradiction when a later tile would have been deleted. -/
theorem actual_greedy_region
    (U:Finset Top) (priority:Top→Score) (good:Finset Tile→Top→Prop)
    (coreRegion deleteRegion:Top→Tile→Prop)
    (hmono:∀ {A B:Finset Tile},A⊆B→∀ t,good A t→good B t)
    (hcore:∀ S t,good S t→(S.filter (coreRegion t)).Nonempty)
    (hcr:∀ t p,coreRegion t p→deleteRegion t p)
    (S:Finset Tile) :
    ∃ L:List (ForestStep Tile Top),
      (∀ a∈L,a.top∈U ∧ a.core.Nonempty ∧ a.core⊆a.removed ∧ a.removed⊆S ∧
        ∃ R⊆S,good R a.top ∧ a.core=R.filter (coreRegion a.top) ∧ a.removed=R.filter (deleteRegion a.top)) ∧
      L.Pairwise (fun a b=>priority b.top≤priority a.top ∧ Disjoint a.removed b.removed ∧
        ∀ p∈b.removed,¬deleteRegion a.top p) ∧
      (∀ t∈U,¬good (S\forestRemoved L) t) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    let W:=U.filter (good S)
    by_cases hW:W.Nonempty
    · obtain ⟨t,ht,hmax⟩:=W.exists_max_image priority hW
      have htU:= (mem_filter.mp ht).1
      have htG:= (mem_filter.mp ht).2
      let a:ForestStep Tile Top:=⟨t,S.filter (coreRegion t),S.filter (deleteRegion t)⟩
      let R:=S\a.removed
      have hcr' : a.core⊆a.removed:=by
        intro p hp
        exact mem_filter.mpr ⟨(mem_filter.mp hp).1,hcr _ _ (mem_filter.mp hp).2⟩
      have hstrict:R⊂S:=by
        apply ssubset_iff_subset_ne.mpr
        refine ⟨sdiff_subset,?_⟩
        obtain ⟨p,hp⟩:=hcore S t htG
        have hpD: p∈a.removed:=hcr' hp
        have hpS: p∈S:=(mem_filter.mp hpD).1
        intro heq
        have hpR:p∈R:=heq.symm ▸ hpS
        exact (mem_sdiff.mp hpR).2 hpD
      obtain ⟨L,hL,hP,hStop⟩:=ih R hstrict
      refine ⟨a::L,?_,?_,?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl|hb
        · exact ⟨htU,hcore S t htG,hcr',filter_subset _ _,S,Subset.rfl,htG,rfl,rfl⟩
        · obtain ⟨hbU,hbn,hbc,hbr,R',hRR,hg,hc,hd⟩:=hL b hb
          exact ⟨hbU,hbn,hbc,hbr.trans sdiff_subset,R',hRR.trans sdiff_subset,hg,hc,hd⟩
      · apply List.pairwise_cons.mpr
        refine ⟨?_,hP⟩
        intro b hb
        obtain ⟨hbU,hbn,hbc,hbr,R',hRR,hg,hc,hd⟩:=hL b hb
        refine ⟨hmax b.top (mem_filter.mpr ⟨hbU,hmono (hRR.trans sdiff_subset) _ hg⟩),?_,?_⟩
        · apply Finset.disjoint_left.mpr
          intro p hpA hpB
          exact (mem_sdiff.mp (hbr hpB)).2 hpA
        · intro p hp htP
          have hpR:=mem_sdiff.mp (hbr hp)
          exact hpR.2 (mem_filter.mpr ⟨hpR.1,htP⟩)
      · intro t' ht'
        have he : S\forestRemoved (a::L)=R\forestRemoved L := by
          ext p
          simp [forestRemoved,R,and_assoc,not_or]
        rw [he]
        exact hStop t' ht'
    · refine ⟨[],by simp,by simp,?_⟩
      intro t ht
      simp only [forestRemoved,List.foldr_nil,sdiff_empty]
      intro hg
      exact hW ⟨t,mem_filter.mpr ⟨ht,hg⟩⟩

end
end PlanarFourier.OST
