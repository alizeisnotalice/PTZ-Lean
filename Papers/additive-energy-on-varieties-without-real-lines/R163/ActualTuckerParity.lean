import R163.ActualTuckerLabels

/-! Exact mod-two antipodal obstruction on arbitrarily iterated simplex
subdivisions. The finite obstruction includes repeated target labels. -/
namespace R163.Actual.Tucker
open scoped BigOperators

theorem altBool_flip (b:Bool) (s:List Bool) :
    altBool b (s.map Bool.not)=altBool (!b) s := by
  induction s generalizing b with
  | nil => rfl
  | cons a s ih => cases a <;> cases b <;> simp [altBool,ih]

theorem rank_map_flip {m:ℕ} (s:List (Label m)) :
    (s.map flipLabel).map Prod.fst=s.map Prod.fst := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [flipLabel,ih]

theorem altSorted_flip {m:ℕ} (b:Bool) (s:List (Label m)) :
    altSorted b (s.map flipLabel)=altSorted (!b) s := by
  unfold altSorted
  rw [rank_map_flip]
  have he : (s.map flipLabel).map Prod.snd=(s.map Prod.snd).map Bool.not := by
    simp [List.map_map,Function.comp_def,flipLabel]
  rw [he,altBool_flip]

theorem rankStrict_of_sorted_rankDistinct {m:ℕ} (s:List (Label m))
    (hs:s.Pairwise (fun a b=>labelCode a≤labelCode b)) (hn:(s.map Prod.fst).Nodup) :
    s.Pairwise (fun a b=>a.1.val<b.1.val) := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.map_cons,List.nodup_cons] at hn
    rw [List.pairwise_cons] at hs ⊢
    refine ⟨?_,ih hs.2 hn.2⟩
    intro b hb
    have hd : a.1≠b.1 := fun h=>hn.1 (List.mem_map.mpr ⟨b,hb,h.symm⟩)
    have hnv : a.1.val≠b.1.val := fun h=>hd (Fin.ext h)
    have hle:=hs.1 b hb
    rcases a with ⟨a,x⟩
    rcases b with ⟨b,y⟩
    cases x <;> cases y <;> simp [labelCode] at hle hnv ⊢ <;> omega

theorem sorted_flip_of_rankStrict {m:ℕ} (s:List (Label m))
    (hs:s.Pairwise (fun a b=>a.1.val<b.1.val)) :
    (s.map flipLabel).Pairwise (fun a b=>labelCode a≤labelCode b) := by
  rw [List.pairwise_map]
  apply hs.imp
  rintro ⟨a,x⟩ ⟨b,y⟩ hab
  cases x <;> cases y <;> simp [flipLabel,labelCode] at hab ⊢ <;> omega

theorem alternating_flip {m:ℕ} (b:Bool) (s:List (Label m)) :
    alternating b (s.map flipLabel)=alternating (!b) s := by
  by_cases hn:(s.map Prod.fst).Nodup
  · let t:=sortLabels s
    have hp : t.Perm s := sortLabels_perm s
    have ht : t.Pairwise (fun a b=>labelCode a≤labelCode b) := sortLabels_ordered s
    have hnt : (t.map Prod.fst).Nodup := ((hp.map Prod.fst).nodup_iff).mpr hn
    have htf := sorted_flip_of_rankStrict t (rankStrict_of_sorted_rankDistinct t ht hnt)
    rw [←alternating_symmetric b (hp.map flipLabel),←alternating_symmetric (!b) hp]
    rw [alternating_ordered _ htf,alternating_ordered _ ht,altSorted_flip]
  · have hnf:¬((s.map flipLabel).map Prod.fst).Nodup := by rwa [rank_map_flip]
    rw [alternating_zero_of_rank_repeat _ _ hnf,alternating_zero_of_rank_repeat _ _ hn]

theorem alternating_singleton {m:ℕ} (a:Label m) :
    alternating true [a]+alternating false [a]=1 := by
  rcases a with ⟨i,b⟩
  cases b <;> rw [alternating_ordered _ (by simp),alternating_ordered _ (by simp)] <;> simp [altSorted,altBool]

theorem alternating_zero_of_too_long {m:ℕ} (b:Bool) (s:List (Label m)) (h:m<s.length) :
    alternating b s=0 := by
  apply alternating_zero_of_rank_repeat
  intro hn
  have H:=hn.length_le_card
  simp at H
  omega

def labelled {V:Type*} {m:ℕ} (lab:V→Label m) (b:Bool) : Cochain V :=
  fun s=>alternating b (s.map lab)

theorem faces_map_general {V W:Type*} (g:V→W) (s:List V) :
    faces (s.map g)=(faces s).map (List.map g) := by
  induction s with
  | nil => rfl
  | cons a s ih => simp [faces,ih,List.map_map,Function.comp_def]

theorem labelled_coboundary {V:Type*} {m:ℕ} (lab:V→Label m) (b:Bool) (s:List V)
    (hs:NoOpposite (s.map lab)) :
    coboundary (labelled lab b) s=labelled lab b s+labelled lab (!b) s := by
  have H:=alternating_coboundary b (s.map lab) hs
  unfold coboundary at H ⊢
  rw [faces_map_general,eval_map] at H
  exact H

theorem labelled_mirror {V:Type*} {m:ℕ} (lab:V→Label m) (g:V→V) (b:Bool) (C:Chain V)
    (h:∀ s∈C,∀ x∈s,lab (g x)=flipLabel (lab x)) :
    eval (labelled lab b) (mirror g C)=eval (labelled lab (!b)) C := by
  rw [eval_mirror]
  apply eval_congr_mem
  intro s hs
  unfold labelled
  rw [List.map_map]
  have he : s.map (lab∘g)=(s.map lab).map flipLabel := by
    rw [List.map_map]
    apply List.map_congr_left
    exact fun x hx=>h s hs x hx
  rw [he,alternating_flip]

theorem labelled_eval_boundary {V:Type*} {m:ℕ} (lab:V→Label m) (b:Bool) (C:Chain V)
    (h:∀ s∈C,NoOpposite (s.map lab)) :
    eval (labelled lab b) (boundary C)=eval (labelled lab b) C+eval (labelled lab (!b)) C := by
  rw [eval_boundary,←eval_add]
  apply eval_congr_mem
  intro s hs
  exact labelled_coboundary lab b s (h s hs)

theorem eval_zero_of_length {V:Type*} {m:ℕ} (lab:V→Label m) (b:Bool) (C:Chain V)
    (h:∀ s∈C,m<s.length) :
    eval (labelled lab b) C=0 := by
  apply (eval_congr_mem _ (fun _=>0) _ ?_).trans
  · simp [eval]
  · intro s hs
    apply alternating_zero_of_too_long
    simpa using h s hs

theorem refineChain_singleton {V:Type*} (b:List V→V) (v:V) (h:b [v]=v) :
    refineChain b [[v]]=[[v]] := by
  simp [refineChain,subdivide_cons,faces,cone,h]

theorem iterRefine_singleton {V:Type*} (b:List V→V) (v:V) (h:b [v]=v) (N:ℕ) :
    iterRefine b N [[v]]=[[v]] := by
  induction N with
  | zero => rfl
  | succ N ih => simp only [iterRefine,ih,refineChain_singleton b v h]

/-- Actual finite combinatorial antipodal obstruction. For every refinement
depth, antipodal labels with only m ranks force a complementary pair on a
simplex of the first m+1 hemispheres. The no-opposite hypothesis directly
contradicts parity; no Tucker or Borsuk-Ulam axiom is used. -/
theorem no_antipodal_rank_label {V:Type*} {m:ℕ}
    (g:V→V) (hg:Function.Involutive g) (v:ℕ→V) (b:List V→V)
    (hb:∀ s,b (s.map g)=g (b s)) (hbase:b [v 0]=v 0) (N:ℕ)
    (lab:V→Label m)
    (hflip:∀ k ≤ m,∀ s∈iterRefine b N (hemisphere g v k),∀ x∈s,lab (g x)=flipLabel (lab x))
    (hn:∀ k ≤ m,∀ s∈iterRefine b N (hemisphere g v k),NoOpposite (s.map lab)) : False := by
  let C:=fun k=>iterRefine b N (hemisphere g v k)
  have hbase' : eval (labelled lab true) (C 0)+eval (labelled lab false) (C 0)=1 := by
    unfold C
    rw [hemisphere,iterRefine_singleton b (v 0) hbase N]
    simp only [eval_cons,eval_nil,add_zero,labelled,List.map_cons,List.map_nil]
    exact alternating_singleton (lab (v 0))
  have hall : ∀ k ≤ m,eval (labelled lab true) (C k)+eval (labelled lab false) (C k)=1 := by
    intro k hk
    induction k with
    | zero => exact hbase'
    | succ k ih =>
      have hc : boundary (C (k+1))≡₂C k++mirror g (C k):=refined_hemisphere_boundary b g hg hb v N k
      have he : eval (labelled lab true) (boundary (C (k+1)))=
          eval (labelled lab true) (C (k+1))+eval (labelled lab false) (C (k+1)) :=
        labelled_eval_boundary lab true _ (hn (k+1) hk)
      rw [←he,hc _,eval_append]
      have hf : eval (labelled lab true) (mirror g (C k))=eval (labelled lab false) (C k) :=
        labelled_mirror lab g true _ (hflip k (by omega))
      rw [hf]
      exact ih (by omega)
  have hlen : ∀ s∈C m,m<s.length := by
    intro s hs
    have hd:=iterRefine_length b N (m+1) (hemisphere g v m) (fun t ht=>hemisphere_length g v ht) s hs
    omega
  have h:=hall m le_rfl
  rw [eval_zero_of_length lab true _ hlen,eval_zero_of_length lab false _ hlen,add_zero] at h
  exact (by decide : (0:Parity)≠1) h

end R163.Actual.Tucker
