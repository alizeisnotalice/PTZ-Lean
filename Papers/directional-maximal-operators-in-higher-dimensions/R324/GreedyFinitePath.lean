import R324.FiniteDisjointPath
namespace R324
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1700000
variable {N:ℕ}{E:Type*}[NormedAddCommGroup E]

/-- Genuine bounded finite greedy path: scan original ordered times and
retain the last accepted value, only changing at a strict lam jump. -/
def greedyIndex (a:Time N→E)(lam:ℝ):ℕ→Time N
  | 0=>0
  | k+1=>if h:k+1≤N then
      if lam<‖a ⟨k+1,by omega⟩-a (greedyIndex a lam k)‖ then ⟨k+1,by omega⟩ else greedyIndex a lam k
    else greedyIndex a lam k

lemma greedyIndex_le (a:Time N→E)(lam:ℝ)(k:ℕ):(greedyIndex a lam k).val≤k:=by
  induction k with
  | zero=>simp [greedyIndex]
  | succ k ih=>
    simp only [greedyIndex]
    split_ifs <;> simp_all <;> omega

lemma greedyIndex_step (a:Time N→E)(lam:ℝ)(k:ℕ):greedyIndex a lam k≤greedyIndex a lam (k+1):=by
  simp only [greedyIndex]
  split_ifs
  · exact Fin.le_iff_val_le_val.mpr (Nat.le_succ_of_le (greedyIndex_le a lam k))
  · exact le_rfl
  · exact le_rfl

lemma greedyIndex_mono (a:Time N→E)(lam:ℝ):Monotone (greedyIndex a lam):=
  monotone_nat_of_le_succ (greedyIndex_step a lam)

lemma greedyIndex_advance (a:Time N→E)(lam:ℝ)(k:ℕ)
    (h:greedyIndex a lam k≠greedyIndex a lam (k+1)):
    (greedyIndex a lam (k+1)).val=k+1∧lam<‖a (greedyIndex a lam (k+1))-a (greedyIndex a lam k)‖:=by
  simp only [greedyIndex] at h ⊢
  split_ifs at h ⊢ with hk hJ
  all_goals try contradiction
  exact ⟨rfl,hJ⟩

def greedyApprox (a:Time N→E)(lam:ℝ)(i:Time N):E:=a (greedyIndex a lam i.val)

lemma greedyApprox_error (a:Time N→E){lam:ℝ}(hlam:0≤lam)(i:Time N):
    ‖a i-greedyApprox a lam i‖≤lam:=by
  obtain ⟨k,hk⟩:=i
  unfold greedyApprox
  cases k with
  | zero=>simp [greedyIndex,hlam]
  | succ k=>
    simp only [greedyIndex]
    have h:k+1≤N:=by omega
    rw [dif_pos h]
    split_ifs with hj
    · simp [hlam]
    · exact le_of_not_gt hj

lemma greedyIndex_selected (a:Time N→E)(lam:ℝ)(k:ℕ):
    greedyIndex a lam ((greedyIndex a lam k).val)=greedyIndex a lam k:=by
  induction k with
  | zero=>simp [greedyIndex]
  | succ k ih=>
    by_cases he:greedyIndex a lam k=greedyIndex a lam (k+1)
    · rw [←he,ih]
    · rw [(greedyIndex_advance a lam k he).1]

lemma greedyIndex_selected_change (a:Time N→E)(lam:ℝ)(k:ℕ)(hk:0<(greedyIndex a lam k).val):
    greedyIndex a lam ((greedyIndex a lam k).val-1)≠greedyIndex a lam ((greedyIndex a lam k).val):=by
  have hS:=greedyIndex_selected a lam k
  intro hEq
  have hB:=greedyIndex_le a lam ((greedyIndex a lam k).val-1)
  rw [hEq,hS] at hB
  omega

/-- Each actual accepted time carries a preceding real jump. -/
def acceptedTimes (a:Time N→E)(lam:ℝ):Finset (Time N):=
  Finset.univ.filter fun i=>0 < i.val ∧ greedyIndex a lam (i.val-1)≠greedyIndex a lam i.val

lemma acceptedTimes_contains_selected (a:Time N→E)(lam:ℝ)(k:ℕ)
    (hk:0<(greedyIndex a lam k).val):greedyIndex a lam k∈acceptedTimes a lam:=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk,greedyIndex_selected_change a lam k hk⟩

def acceptedPair (a:Time N→E)(lam:ℝ)(i:Time N):Interval N:=
  (greedyIndex a lam (i.val-1),i)

lemma acceptedPair_is_jump (a:Time N→E)(lam:ℝ){i:Time N}(hi:i∈acceptedTimes a lam):
    (acceptedPair a lam i).1<(acceptedPair a lam i).2∧
      lam<‖a (acceptedPair a lam i).2-a (acceptedPair a lam i).1‖:=by
  have H:0 < i.val∧greedyIndex a lam (i.val-1)≠greedyIndex a lam i.val:=(Finset.mem_filter.mp hi).2
  have h:=greedyIndex_advance a lam (i.val-1) (by rw [Nat.sub_add_cancel (by omega)];exact H.2)
  rw [Nat.sub_add_cancel (by omega)] at h
  have he:greedyIndex a lam i.val=i:=Fin.ext h.1
  refine ⟨?_,?_⟩
  · change greedyIndex a lam (i.val-1) < i
    exact Fin.lt_iff_val_lt_val.mpr (lt_of_le_of_lt (greedyIndex_le a lam _) (by omega))
  · change lam<‖a i-a (greedyIndex a lam (i.val-1))‖
    have hh:=h.2
    simpa only [he] using hh

lemma acceptedPair_order (a:Time N→E)(lam:ℝ){i j:Time N}
    (hi:i∈acceptedTimes a lam)(hij:i<j):
    (acceptedPair a lam i).2≤(acceptedPair a lam j).1:=by
  have H:0 < i.val∧greedyIndex a lam (i.val-1)≠greedyIndex a lam i.val:=(Finset.mem_filter.mp hi).2
  have h:=greedyIndex_advance a lam (i.val-1) (by rw [Nat.sub_add_cancel (by omega)];exact H.2)
  rw [Nat.sub_add_cancel (by omega)] at h
  have he:greedyIndex a lam i.val=i:=Fin.ext h.1
  change i≤greedyIndex a lam (j.val-1)
  rw [←he]
  apply greedyIndex_mono
  exact Nat.le_pred_of_lt (Fin.lt_iff_val_lt_val.mp hij)

theorem acceptedTimes_le_jumpCount (a:Time N→E)(lam:ℝ):
    (acceptedTimes a lam).card≤finiteJumpCount a lam:=by
  let S:Finset (Interval N):=(acceptedTimes a lam).image (acceptedPair a lam)
  have hS:FiniteJumpFamily a lam S:=by
    refine ⟨⟨?_,?_⟩,?_⟩
    · rintro p hp
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
      exact (acceptedPair_is_jump a lam hi).1
    · rintro p hp q hq hne
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
      obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hq
      have hij:i≠j:=fun he=>hne (congrArg (acceptedPair a lam) he)
      rcases lt_or_gt_of_ne hij with h|h
      · exact Or.inl (acceptedPair_order a lam hi h)
      · exact Or.inr (acceptedPair_order a lam hj h)
    · intro p hp
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hp
      exact (acceptedPair_is_jump a lam hi).2
  have hCard:S.card=(acceptedTimes a lam).card:=
    Finset.card_image_of_injective _ (fun i j h=>congrArg Prod.snd h)
  rw [←hCard]
  exact finiteJumpCount_ge hS
end
end R324
