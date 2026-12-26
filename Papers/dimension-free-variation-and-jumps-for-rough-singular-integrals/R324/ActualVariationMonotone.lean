import R324.ActualVariationAlgebra
import R324.ActualBlockErrorJump
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2600000
variable {N M:ℕ}{E:Type*}[NormedAddCommGroup E]
lemma finiteVariationPower_monotone_reindex (a:Time N→E)(e:Time M→Time N)(he:Monotone e){q:ℝ}(hq:0<q):
    finiteVariationPower (fun i=>a (e i)) q≤finiteVariationPower a q:=by
  unfold finiteVariationPower
  apply Finset.sup_le
  intro S hS
  have hD:DisjointFamily S:=(Finset.mem_filter.mp hS).2
  let T:=S.filter (fun p=>e p.1 < e p.2)
  have hSub:T⊆S:=Finset.filter_subset _ _
  have hT:DisjointFamily T:=disjointFamily_subset hD hSub
  let F:Interval M→ℝ≥0∞:=fun p=>ENNReal.ofReal (‖a (e p.2)-a (e p.1)‖^q)
  change (∑p∈S,F p)≤finiteVariationPower a q
  have hEq:(∑p∈S,F p)=(∑p∈T,F p):=by
    symm
    apply Finset.sum_subset hSub
    intro p hp hn
    have h:e p.1=e p.2:=le_antisymm (he (hD.1 p hp).le) (le_of_not_gt (fun h=>hn (Finset.mem_filter.mpr ⟨hp,h⟩)))
    simp [F,h,Real.zero_rpow hq.ne']
  rw [hEq]
  let g:Interval M→Interval N:=fun p=>(e p.1,e p.2)
  have hg:Set.InjOn g (↑T:Set (Interval M)):=by
    intro p hp u hu eq
    by_cases h:p=u
    · exact h
    exfalso
    rcases hT.2 p hp u hu h with h1|h1
    · have hh:=he h1
      have heq:e p.1=e u.1:=congrArg Prod.fst eq
      rw [←heq] at hh
      exact (not_le_of_gt (Finset.mem_filter.mp hp).2) hh
    · have hh:=he h1
      have heq:e p.1=e u.1:=congrArg Prod.fst eq
      rw [heq] at hh
      exact (not_le_of_gt (Finset.mem_filter.mp hu).2) hh
  have hU:DisjointFamily (T.image g):=by
    refine ⟨?_,?_⟩
    · intro p hp
      obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp hu).2
    · intro p hp u hu h
      obtain ⟨p',hp',rfl⟩:=Finset.mem_image.mp hp
      obtain ⟨u',hu',rfl⟩:=Finset.mem_image.mp hu
      rcases hT.2 p' hp' u' hu' (fun h'=>h (congrArg g h')) with h1|h1
      · exact Or.inl (he h1)
      · exact Or.inr (he h1)
  have hb:=finiteVariationPower_ge (a:=a) (r:=q) hU
  rw [Finset.sum_image hg] at hb
  exact hb

lemma finiteVariationPower_congr_differences (a b:Time N→E)(q:ℝ)
    (h:∀i j,i<j→‖a j-a i‖=‖b j-b i‖):
    finiteVariationPower a q=finiteVariationPower b q:=by
  unfold finiteVariationPower
  apply Finset.sup_congr rfl
  intro S hS
  apply Finset.sum_congr rfl
  intro p hp
  rw [h p.1 p.2 ((Finset.mem_filter.mp hS).2.1 p hp)]
end
end R324
