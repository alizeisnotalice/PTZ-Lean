import R324.FinitePathMeasurable
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E]

lemma greedy_nonzero_filter_le_stops (a:Time N→E)(lam:ℝ){S:Finset (Interval N)}
    (hS:DisjointFamily S):
    (S.filter (fun p=>0 < ‖greedyApprox a lam p.2-greedyApprox a lam p.1‖)).card≤(acceptedTimes a lam).card:=by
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
  exact Finset.card_le_card hsub

lemma finiteJumpCount_le_greedyStops (a:Time N→E){lam:ℝ}(hlam:0≤lam):
    finiteJumpCount a (2*lam)≤(acceptedTimes a lam).card:=by
  unfold finiteJumpCount
  apply Finset.sup_le
  intro S hS
  have hJ:FiniteJumpFamily a (2*lam) S:=(Finset.mem_filter.mp hS).2
  have hFilter:S.filter (fun p=>0 < ‖greedyApprox a lam p.2-greedyApprox a lam p.1‖)=S:=by
    apply Finset.filter_eq_self.mpr
    intro p hp
    have hh:‖a p.2-a p.1‖≤‖a p.2-greedyApprox a lam p.2‖+
        ‖greedyApprox a lam p.2-greedyApprox a lam p.1‖+‖a p.1-greedyApprox a lam p.1‖:=by
      have he:a p.2-a p.1=(a p.2-greedyApprox a lam p.2)+
        (greedyApprox a lam p.2-greedyApprox a lam p.1)+(greedyApprox a lam p.1-a p.1):=by abel
      conv_lhs=>rw [he]
      rw [←norm_sub_rev (greedyApprox a lam p.1) (a p.1)]
      exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    linarith [greedyApprox_error a hlam p.1,greedyApprox_error a hlam p.2,hJ.2 p hp]
  rw [←hFilter]
  exact greedy_nonzero_filter_le_stops a lam hJ.1

/-- Real stopped energy, including only actual accepted jumps. -/
def greedyCompletedEnergy (a:Time N→ℝ)(lam:ℝ)(k:ℕ):ℝ:=
  ∑i∈Finset.range k, if greedyIndex a lam i≠greedyIndex a lam (i+1) then
    (a (greedyIndex a lam (i+1))-a (greedyIndex a lam i))^2 else 0

lemma greedyCompletedEnergy_nonneg (a:Time N→ℝ)(lam:ℝ)(k:ℕ):0≤greedyCompletedEnergy a lam k:=
  Finset.sum_nonneg (fun i _=>by split_ifs <;> positivity)

lemma acceptedTimes_card_eq_sum (a:Time N→E)(lam:ℝ):
    (acceptedTimes a lam).card=∑i∈Finset.range N,if greedyIndex a lam i≠greedyIndex a lam (i+1) then (1:ℕ) else 0:=by
  let f:Time N→ℕ:=fun j=>j.val-1
  have hImage:(acceptedTimes a lam).image f=
      (Finset.range N).filter (fun i=>greedyIndex a lam i≠greedyIndex a lam (i+1)):=by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hi
      have H:0 < j.val∧greedyIndex a lam (j.val-1)≠greedyIndex a lam j.val:=(Finset.mem_filter.mp hj).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by unfold f;omega),?_⟩
      simpa [f,Nat.sub_add_cancel (by omega:1≤j.val)] using H.2
    · intro hi
      have hiN:=Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      let j:Time N:=⟨i+1,by omega⟩
      apply Finset.mem_image.mpr
      refine ⟨j,?_ ,by simp [f,j]⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa [j] using (Finset.mem_filter.mp hi).2⟩
  have hCard:((acceptedTimes a lam).image f).card=(acceptedTimes a lam).card:=by
    apply Finset.card_image_iff.mpr
    intro i hi j hj he
    have hI:0 < i.val:=(Finset.mem_filter.mp hi).2.1
    have hJ:0 < j.val:=(Finset.mem_filter.mp hj).2.1
    apply Fin.ext
    change i.val-1=j.val-1 at he
    omega
  rw [←hCard,hImage,Finset.card_filter]

lemma greedyStops_energy_bound (a:Time N→ℝ){lam:ℝ}(hlam:0≤lam):
    lam^2*((acceptedTimes a lam).card:ℝ)≤greedyCompletedEnergy a lam N:=by
  rw [acceptedTimes_card_eq_sum]
  push_cast
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  split_ifs with h
  · have H:lam<‖a (greedyIndex a lam (i+1))-a (greedyIndex a lam i)‖:=
      (greedyIndex_advance a lam i h).2
    rw [Real.norm_eq_abs] at H
    have hh:=sq_abs (a (greedyIndex a lam (i+1))-a (greedyIndex a lam i))
    nlinarith [sq_nonneg (|a (greedyIndex a lam (i+1))-a (greedyIndex a lam i)|-lam)]
  · simp
end
end R324
