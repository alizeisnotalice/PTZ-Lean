import R324.GreedyFinitePath
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E]

def mappedGreedyPair (a:Time N→E)(lam:ℝ)(p:Interval N):Interval N:=
  (greedyIndex a lam p.1.val,greedyIndex a lam p.2.val)

lemma mappedGreedyPair_jump (a:Time N→E)(lam t:ℝ)(ht:0≤t)
    {p:Interval N}(hp:p.1<p.2)(hj:t<‖greedyApprox a lam p.2-greedyApprox a lam p.1‖):
    (mappedGreedyPair a lam p).1<(mappedGreedyPair a lam p).2 ∧
        t<‖a (mappedGreedyPair a lam p).2-a (mappedGreedyPair a lam p).1‖:=by
  refine ⟨?_,hj⟩
  apply lt_of_le_of_ne
  · exact greedyIndex_mono a lam (Fin.le_iff_val_le_val.mp hp.le)
  · intro he
    change greedyIndex a lam p.1.val=greedyIndex a lam p.2.val at he
    unfold greedyApprox at hj
    rw [he,sub_self,norm_zero] at hj
    exact (not_lt_of_ge ht) hj

/-- True disjoint selected pairs transfer every positive-threshold jump of
the greedy approximation to exactly one original disjoint jump. -/
lemma greedy_filter_le_jumpCount (a:Time N→E)(lam t:ℝ)(ht:0≤t)
    {S:Finset (Interval N)}(hS:DisjointFamily S):
    (S.filter (fun p=>t<‖greedyApprox a lam p.2-greedyApprox a lam p.1‖)).card≤finiteJumpCount a t:=by
  let T:=S.filter (fun p=>t<‖greedyApprox a lam p.2-greedyApprox a lam p.1‖)
  let U:=T.image (mappedGreedyPair a lam)
  have hT:T⊆S:=Finset.filter_subset _ _
  have hh:∀p∈T,(mappedGreedyPair a lam p).1<(mappedGreedyPair a lam p).2 ∧
        t<‖a (mappedGreedyPair a lam p).2-a (mappedGreedyPair a lam p).1‖:=by
    intro p hp
    exact mappedGreedyPair_jump a lam t ht (hS.1 p (hT hp)) (Finset.mem_filter.mp hp).2
  have hOrd:∀p∈T,∀q∈T,p≠q→(mappedGreedyPair a lam p).2≤(mappedGreedyPair a lam q).1∨
      (mappedGreedyPair a lam q).2≤(mappedGreedyPair a lam p).1:=by
    intro p hp q hq hne
    rcases hS.2 p (hT hp) q (hT hq) hne with h|h
    · exact Or.inl (greedyIndex_mono a lam (Fin.le_iff_val_le_val.mp h))
    · exact Or.inr (greedyIndex_mono a lam (Fin.le_iff_val_le_val.mp h))
  have hU:FiniteJumpFamily a t U:=by
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro p hp
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
      exact (hh q hq).1
    · rintro p hp q hq hne
      obtain ⟨p',hp',rfl⟩:=Finset.mem_image.mp hp
      obtain ⟨q',hq',rfl⟩:=Finset.mem_image.mp hq
      exact hOrd p' hp' q' hq' (fun h=>hne (congrArg (mappedGreedyPair a lam) h))
    · rintro p hp
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hp
      exact (hh q hq).2
  have hCard:U.card=T.card:=by
    apply Finset.card_image_iff.mpr
    intro p hp q hq he
    by_contra hn
    rcases hOrd p hp q hq hn with h|h
    · rw [←he] at h
      exact (not_le_of_gt (hh p hp).1) h
    · rw [he] at h
      exact (not_le_of_gt (hh q hq).1) h
  change T.card≤_
  rw [←hCard]
  exact finiteJumpCount_ge hU

/-- Every nonzero increment of a disjoint family of greedy approximant
intervals consumes a distinct actual accepted stop. -/
lemma greedy_nonzero_filter_le (a:Time N→E)(lam:ℝ){S:Finset (Interval N)}
    (hS:DisjointFamily S):
    (S.filter (fun p=>0 < ‖greedyApprox a lam p.2-greedyApprox a lam p.1‖)).card≤finiteJumpCount a lam:=by
  let T:=S.filter (fun p=>0 < ‖greedyApprox a lam p.2-greedyApprox a lam p.1‖)
  let f:Interval N→Time N:=fun p=>greedyIndex a lam p.2.val
  have hT:T⊆S:=Finset.filter_subset _ _
  have hh:∀p∈T,(mappedGreedyPair a lam p).1<(mappedGreedyPair a lam p).2:=by
    intro p hp
    exact (mappedGreedyPair_jump a lam 0 le_rfl (hS.1 p (hT hp)) (Finset.mem_filter.mp hp).2).1
  have hsub:T.image f⊆acceptedTimes a lam:=by
    intro i hi
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hi
    apply acceptedTimes_contains_selected
    exact lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_iff_val_lt_val.mp (hh p hp))
  have hCard:(T.image f).card=T.card:=by
    apply Finset.card_image_iff.mpr
    intro p hp q hq he
    by_contra hn
    rcases hS.2 p (hT hp) q (hT hq) hn with h|h
    · have hm:=greedyIndex_mono a lam (Fin.le_iff_val_le_val.mp h)
      change f p≤(mappedGreedyPair a lam q).1 at hm
      rw [he] at hm
      exact (not_le_of_gt (hh q hq)) hm
    · have hm:=greedyIndex_mono a lam (Fin.le_iff_val_le_val.mp h)
      change f q≤(mappedGreedyPair a lam p).1 at hm
      rw [←he] at hm
      exact (not_le_of_gt (hh p hp)) hm
  change T.card≤_
  rw [←hCard]
  exact (Finset.card_le_card hsub).trans (acceptedTimes_le_jumpCount a lam)
end
end R324
