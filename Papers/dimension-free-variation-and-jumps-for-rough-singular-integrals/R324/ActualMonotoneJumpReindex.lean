import R324.ActualLlogLAnnularTailJump
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1900000
variable {N M:ℕ}{E:Type*}[NormedAddCommGroup E]

/-- Non-strict monotone reindex, repetitions cause no additional
positive-threshold jumps. Injection is only on genuine jump pairs. -/
lemma finiteJumpCount_monotone_subsequence (a:Time N→E)(e:Time M→Time N)(he:Monotone e)
    {lam:ℝ}(hlam:0<lam):
    finiteJumpCount (fun i=>a (e i)) lam≤finiteJumpCount a lam:=by
  classical
  unfold finiteJumpCount
  apply Finset.sup_le
  intro S hS
  have hJ:FiniteJumpFamily (fun i=>a (e i)) lam S:=(Finset.mem_filter.mp hS).2
  have hStrict:∀p∈S,e p.1<e p.2:=by
    intro p hp
    refine lt_of_le_of_ne (he (hJ.1.1 p hp).le) ?_
    intro h
    have hh:=hJ.2 p hp
    change lam<‖a (e p.2)-a (e p.1)‖ at hh
    rw [h,sub_self,norm_zero] at hh
    exact (not_lt_of_ge hlam.le) hh
  let g:Interval M→Interval N:=fun p=>(e p.1,e p.2)
  have hg:∀p∈S,∀q∈S,g p=g q→p=q:=by
    intro p hp q hq heq
    by_contra hn
    have h1:e p.1=e q.1:=congrArg Prod.fst heq
    have h2:e p.2=e q.2:=congrArg Prod.snd heq
    rcases hJ.1.2 p hp q hq hn with h|h
    · exact (not_le_of_gt (hStrict p hp)) (h1 ▸ he h)
    · exact (not_le_of_gt (hStrict q hq)) (h1.symm ▸ he h)
  let T:=S.image g
  have hT:FiniteJumpFamily a lam T:=by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro p hp
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
      exact hStrict q hq
    · intro p hp q hq hpq
      obtain ⟨p',hp',rfl⟩:=Finset.mem_image.mp hp
      obtain ⟨q',hq',rfl⟩:=Finset.mem_image.mp hq
      exact (hJ.1.2 p' hp' q' hq' (fun h=>hpq (congrArg g h))).imp (fun h=>he h) (fun h=>he h)
    · intro p hp
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
      exact hJ.2 q hq
  rw [←Finset.card_image_of_injOn hg]
  exact finiteJumpCount_ge hT
end
end R324
