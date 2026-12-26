import R324.ActualJumpPerturbation
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1700000
variable {N M:ℕ}{E:Type*}[NormedAddCommGroup E]

lemma finiteJumpCount_subsequence (a:Time N→E)(e:Time M→Time N)(he:StrictMono e)(lam:ℝ):
    finiteJumpCount (fun i=>a (e i)) lam≤finiteJumpCount a lam:=by
  unfold finiteJumpCount
  apply Finset.sup_le
  intro S hS
  have hJ:FiniteJumpFamily (fun i=>a (e i)) lam S:=(Finset.mem_filter.mp hS).2
  let g:Interval M→Interval N:=fun p=>(e p.1,e p.2)
  have hg:Function.Injective g:=by
    intro p q hpq
    exact Prod.ext (he.injective (congrArg Prod.fst hpq)) (he.injective (congrArg Prod.snd hpq))
  let T:=S.image g
  have hT:FiniteJumpFamily a lam T:=by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro p hp
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
      exact he (hJ.1.1 q hq)
    · intro p hp q hq hpq
      obtain ⟨p',hp',rfl⟩:=Finset.mem_image.mp hp
      obtain ⟨q',hq',rfl⟩:=Finset.mem_image.mp hq
      have hn:p'≠q':=fun h=>hpq (congrArg g h)
      rcases hJ.1.2 p' hp' q' hq' hn with h|h
      · exact Or.inl (he.monotone h)
      · exact Or.inr (he.monotone h)
    · intro p hp
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
      exact hJ.2 q hq
  rw [←Finset.card_image_of_injective S hg]
  exact finiteJumpCount_ge hT

lemma finiteJumpCount_reverse_subsequence (a:Time N→E)(e:Time M→Time N)(he:StrictAnti e)(lam:ℝ):
    finiteJumpCount (fun i=>a (e i)) lam≤finiteJumpCount a lam:=by
  unfold finiteJumpCount
  apply Finset.sup_le
  intro S hS
  have hJ:FiniteJumpFamily (fun i=>a (e i)) lam S:=(Finset.mem_filter.mp hS).2
  let g:Interval M→Interval N:=fun p=>(e p.2,e p.1)
  have hg:Function.Injective g:=by
    intro p q hpq
    exact Prod.ext (he.injective (congrArg Prod.snd hpq)) (he.injective (congrArg Prod.fst hpq))
  let T:=S.image g
  have hT:FiniteJumpFamily a lam T:=by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro p hp
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
      exact he (hJ.1.1 q hq)
    · intro p hp q hq hpq
      obtain ⟨p',hp',rfl⟩:=Finset.mem_image.mp hp
      obtain ⟨q',hq',rfl⟩:=Finset.mem_image.mp hq
      have hn:p'≠q':=fun h=>hpq (congrArg g h)
      rcases hJ.1.2 p' hp' q' hq' hn with h|h
      · exact Or.inr (he.antitone h)
      · exact Or.inl (he.antitone h)
    · intro p hp
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
      change lam<‖a (e q.1)-a (e q.2)‖
      rw [norm_sub_rev]
      exact hJ.2 q hq
  rw [←Finset.card_image_of_injective S hg]
  exact finiteJumpCount_ge hT

theorem finiteJumpCount_reverse_eq (a:Time N→E)(lam:ℝ):
    finiteJumpCount (fun i=>a i.rev) lam=finiteJumpCount a lam:=by
  have he:StrictAnti (Fin.rev:Time N→Time N):=fun i j hij=>Fin.rev_lt_rev.mpr hij
  apply le_antisymm (finiteJumpCount_reverse_subsequence a Fin.rev he lam)
  have h:=finiteJumpCount_reverse_subsequence (fun i=>a i.rev) Fin.rev he lam
  simpa only [Fin.rev_rev] using h
end
end R324
