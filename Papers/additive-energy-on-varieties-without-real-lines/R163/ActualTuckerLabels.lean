import R163.ActualTuckerHemisphere

/-! Mod-two alternating-sign cochains for the octahedral target.
Ranks are finite, signs are Bool, and every label multiplicity is retained. -/
namespace R163.Actual.Tucker
open scoped BigOperators

def Symmetric {V:Type*} (f:Cochain V) : Prop := ∀ ⦃s t:List V⦄,s.Perm t→f s=f t

theorem coboundary_symmetric {V:Type*} (f:Cochain V) (hf:Symmetric f) :
    Symmetric (coboundary f) := by
  intro s t hp
  induction hp generalizing f with
  | nil => rfl
  | cons v h ih =>
    simp only [coboundary_cons]
    rw [hf h]
    congr 1
    exact ih _ (by intro u w h; exact hf (h.cons v))
  | swap x y s =>
    simp only [coboundary_cons]
    have he : coboundary (fun t=>f (y::x::t)) s=coboundary (fun t=>f (x::y::t)) s := by
      apply eval_congr_mem
      intro t ht
      exact hf (List.Perm.swap x y t)
    rw [he]
    abel
  | trans h1 h2 ih1 ih2 =>
    exact (ih1 f hf).trans (ih2 f hf)

def altBool (b:Bool) : List Bool→Parity
  | []=>1
  | a::s=>if a=b then altBool (!b) s else 0

theorem coboundary_zero {V:Type*} (s:List V) : coboundary (fun _=>0) s=0 := by
  simp [coboundary,eval]

theorem altBool_coboundary (b:Bool) (s:List Bool) :
    coboundary (altBool b) s=altBool b s+altBool (!b) s := by
  induction s generalizing b with
  | nil => simp [altBool,parity_twice]
  | cons a s ih =>
    cases a <;> cases b <;>
      simp only [coboundary_cons,altBool,Bool.not_true,Bool.not_false,Bool.false_eq_true,
        Bool.true_eq_false,if_true,if_false,ih,add_zero,zero_add,coboundary_zero] <;>
      first | rfl | rw [add_comm (altBool true s) (altBool false s),←add_assoc,parity_twice,zero_add] |
        rw [add_comm (altBool false s) (altBool true s),←add_assoc,parity_twice,zero_add] |
        rw [←add_assoc,parity_twice,zero_add]

abbrev Label (m:ℕ) := Fin m×Bool

def flipLabel {m:ℕ} (a:Label m) : Label m := (a.1,!a.2)
def labelCode {m:ℕ} (a:Label m) : ℕ := 2*a.1.val+(if a.2 then 1 else 0)

theorem labelCode_injective {m:ℕ} : Function.Injective (labelCode (m:=m)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  cases a <;> cases b <;> simp [labelCode] at h ⊢ <;> omega

def sortLabels {m:ℕ} (s:List (Label m)) : List (Label m) :=
  s.mergeSort (fun a b=>decide (labelCode a≤labelCode b))

theorem sortLabels_perm {m:ℕ} (s:List (Label m)) : (sortLabels s).Perm s :=
  List.mergeSort_perm _ _

theorem sortLabels_ordered {m:ℕ} (s:List (Label m)) :
    (sortLabels s).Pairwise (fun a b=>labelCode a≤labelCode b) := by
  unfold sortLabels
  have h:=List.sorted_mergeSort (le:=fun a b:Label m=>decide (labelCode a≤labelCode b))
    (by intro a b c hab hbc; simp only [decide_eq_true_eq] at *; omega)
    (by intro a b; simp only [Bool.or_eq_true,decide_eq_true_eq]; omega) s
  simpa only [decide_eq_true_eq] using h

theorem sortLabels_eq_of_ordered {m:ℕ} {s:List (Label m)}
    (h:s.Pairwise (fun a b=>labelCode a≤labelCode b)) : sortLabels s=s :=
  List.Perm.eq_of_sorted (fun _ _ _ _ h1 h2=>labelCode_injective (le_antisymm h1 h2))
    (sortLabels_ordered s) h (sortLabels_perm s)

theorem sortLabels_eq_of_perm {m:ℕ} {s t:List (Label m)} (h:s.Perm t) : sortLabels s=sortLabels t :=
  List.Perm.eq_of_sorted (fun _ _ _ _ h1 h2=>labelCode_injective (le_antisymm h1 h2))
    (sortLabels_ordered s) (sortLabels_ordered t) ((sortLabels_perm s).trans (h.trans (sortLabels_perm t).symm))

def altSorted {m:ℕ} (b:Bool) (s:List (Label m)) : Parity :=
  if (s.map Prod.fst).Nodup then altBool b (s.map Prod.snd) else 0

def alternating {m:ℕ} (b:Bool) (s:List (Label m)) : Parity := altSorted b (sortLabels s)

theorem alternating_symmetric {m:ℕ} (b:Bool) : Symmetric (alternating (m:=m) b) := by
  intro s t h; rw [alternating,alternating,sortLabels_eq_of_perm h]

theorem alternating_zero_of_rank_repeat {m:ℕ} (b:Bool) (s:List (Label m))
    (h:¬(s.map Prod.fst).Nodup) : alternating b s=0 := by
  unfold alternating altSorted
  have he:¬((sortLabels s).map Prod.fst).Nodup := fun h'=>h (((sortLabels_perm s).map Prod.fst).nodup_iff.mp h')
  rw [if_neg he]

theorem alternating_ordered {m:ℕ} (b:Bool) {s:List (Label m)}
    (h:s.Pairwise (fun a b=>labelCode a≤labelCode b)) : alternating b s=altSorted b s := by
  unfold alternating
  rw [sortLabels_eq_of_ordered h]

def NoOpposite {m:ℕ} (s:List (Label m)) : Prop :=
  ∀ a∈s,∀ b∈s,a.1=b.1→a=b

theorem rank_nodup_of_noOpposite {m:ℕ} {s:List (Label m)} (hs:NoOpposite s) (hn:s.Nodup) :
    (s.map Prod.fst).Nodup := (List.nodup_map_iff_inj_on hn).mpr hs

theorem perm_double_of_not_nodup {V:Type*} [DecidableEq V] {s:List V} (h:¬s.Nodup) :
    ∃ a t,s.Perm (a::a::t) := by
  induction s with
  | nil => simp at h
  | cons a s ih =>
    by_cases ha:a∈s
    · exact ⟨a,s.erase a,(List.perm_cons_erase ha).cons a⟩
    · have h' : ¬ s.Nodup := fun hn=>h (List.nodup_cons.mpr ⟨ha,hn⟩)
      obtain ⟨b,t,hp⟩:=ih h'
      refine ⟨b,a::t,(hp.cons a).trans ?_⟩
      exact (List.Perm.swap a b (b::t)).symm.trans ((List.Perm.swap a b t).symm.cons b)

theorem alternating_repeat_coboundary {m:ℕ} (b:Bool) (s:List (Label m))
    (h:¬s.Nodup) : coboundary (alternating b) s=0 := by
  obtain ⟨a,t,hp⟩:=perm_double_of_not_nodup h
  rw [coboundary_symmetric _ (alternating_symmetric _) hp]
  simp only [coboundary_cons]
  rw [←add_assoc,parity_twice,zero_add]
  apply (eval_congr_mem _ (fun _=>0) _ ?_).trans
  · unfold eval
    simp
  · intro u hu
    apply alternating_zero_of_rank_repeat
    simp [List.nodup_cons]

theorem coboundary_alt_rankDistinct {m:ℕ} (b:Bool) (s:List (Label m))
    (hs:s.Pairwise (fun a b=>labelCode a≤labelCode b)) (hn:(s.map Prod.fst).Nodup) :
    coboundary (alternating b) s=alternating b s+alternating (!b) s := by
  rw [alternating_ordered _ hs,alternating_ordered _ hs]
  simp only [altSorted,if_pos hn]
  have he : coboundary (alternating b) s=coboundary (fun t=>altBool b (t.map Prod.snd)) s := by
    apply eval_congr_mem
    intro t ht
    have ht':=face_sublist ht
    rw [alternating_ordered _ (List.Pairwise.sublist ht' hs)]
    unfold altSorted
    rw [if_pos ((ht'.map Prod.fst).nodup hn)]
  rw [he]
  have he' : coboundary (fun t=>altBool b (t.map Prod.snd)) s=coboundary (altBool b) (s.map Prod.snd) := by
    have hmap : ∀ (u:List (Label m)),faces (u.map Prod.snd)=(faces u).map (List.map Prod.snd) := by
      intro u
      induction u with
      | nil => rfl
      | cons v u ih =>
        simp only [List.map_cons,faces,ih,List.map_map,Function.comp_def]
    unfold coboundary
    rw [hmap,eval_map]
  rw [he',altBool_coboundary]

theorem alternating_coboundary {m:ℕ} (b:Bool) (s:List (Label m)) (hs:NoOpposite s) :
    coboundary (alternating b) s=alternating b s+alternating (!b) s := by
  by_cases hn:s.Nodup
  · let t:=sortLabels s
    have ht:=sortLabels_perm s
    have hd:=rank_nodup_of_noOpposite hs hn
    have hdt:=((ht.map Prod.fst).nodup_iff).mpr hd
    have hdδ:=coboundary_symmetric _ (alternating_symmetric (m:=m) b) ht
    rw [←hdδ,←alternating_symmetric b ht,←alternating_symmetric (!b) ht]
    exact coboundary_alt_rankDistinct b t (sortLabels_ordered s) hdt
  · have hd:¬(s.map Prod.fst).Nodup:=fun h=>hn (h.of_map _)
    rw [alternating_repeat_coboundary b s hn,alternating_zero_of_rank_repeat _ _ hd,alternating_zero_of_rank_repeat _ _ hd,add_zero]

end R163.Actual.Tucker
