import R163.ActualTuckerSubdivision

/-! Abstract mod-two hemisphere chain with antipodal symmetry.
The proof does not postulate any topological degree. -/
namespace R163.Actual.Tucker
open scoped BigOperators

variable {V:Type*}
def mirror (g:V→V) (C:Chain V) : Chain V := C.map (List.map g)

theorem faces_map (g:V→V) (s:List V) :
    faces (s.map g)=mirror g (faces s) := by
  induction s with
  | nil => rfl
  | cons v s ih =>
    simp only [List.map_cons,faces,ih,mirror,List.map_map,Function.comp_def]

theorem eval_mirror (g:V→V) (f:Cochain V) (C:Chain V) :
    eval f (mirror g C)=eval (fun s=>f (s.map g)) C := eval_map _ _ _

theorem boundary_append (C D:Chain V) :
    boundary (C++D)=boundary C++boundary D := List.flatMap_append

theorem mirror_append (g:V→V) (C D:Chain V) :
    mirror g (C++D)=mirror g C++mirror g D := List.map_append

theorem mirror_boundary (g:V→V) (C:Chain V) :
    boundary (mirror g C)=mirror g (boundary C) := by
  unfold boundary mirror
  rw [List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro s hs
  exact faces_map g s

theorem mirror_twice (g:V→V) (hg:Function.Involutive g) (C:Chain V) :
    mirror g (mirror g C)=C := by
  unfold mirror
  rw [List.map_map]
  have he : g∘g=id := funext hg
  have he' : (List.map g ∘ List.map g)=(id:List V→List V) := by
    funext s
    simp only [Function.comp_apply,id_eq]
    rw [List.map_map,he,List.map_id]
  rw [he',List.map_id]

theorem mirror_respects (g:V→V) {C D:Chain V} (h:C≡₂D) :
    mirror g C≡₂mirror g D := by intro f; rw [eval_mirror,eval_mirror]; exact h _

def hemisphere (g:V→V) (v:ℕ→V) : ℕ→Chain V
  | 0 => [[v 0]]
  | k+1 => cone (v (k+1)) (hemisphere g v k++mirror g (hemisphere g v k))

theorem hemisphere_pair_cycle (g:V→V) (hg:Function.Involutive g) (v:ℕ→V) (k:ℕ) :
    boundary (hemisphere g v k++mirror g (hemisphere g v k))≡₂([]:Chain V) := by
  induction k with
  | zero =>
    intro f
    simp [hemisphere,mirror,boundary,faces,parity_twice]
  | succ k ih =>
    let C:=hemisphere g v k++mirror g (hemisphere g v k)
    let C':=cone (v (k+1)) C
    have hC : boundary C'≡₂C := by
      intro f
      rw [boundary_cone _ _ f,eval_append,eval_cone,ih]
      simp
    intro f
    change eval f (boundary (C'++mirror g C'))=0
    rw [boundary_append,mirror_boundary,eval_append,hC f,mirror_respects g hC f]
    change eval f C+eval f (mirror g C)=0
    unfold C
    rw [mirror_append,mirror_twice g hg]
    simp only [eval_append]
    set a:=eval f (hemisphere g v k)
    set b:=eval f (mirror g (hemisphere g v k))
    rw [add_comm b a,parity_twice]

theorem hemisphere_boundary (g:V→V) (hg:Function.Involutive g) (v:ℕ→V) (k:ℕ) :
    boundary (hemisphere g v (k+1))≡₂hemisphere g v k++mirror g (hemisphere g v k) := by
  intro f
  rw [hemisphere,boundary_cone _ _ f,eval_append,eval_cone,hemisphere_pair_cycle g hg]
  simp

theorem hemisphere_length (g:V→V) (v:ℕ→V) {k:ℕ} {s:List V} (hs:s∈hemisphere g v k) :
    s.length=k+1 := by
  induction k generalizing s with
  | zero => simp [hemisphere] at hs; simp [hs]
  | succ k ih =>
    rw [hemisphere,cone,List.mem_map] at hs
    obtain ⟨t,ht,rfl⟩:=hs
    rcases List.mem_append.mp ht with h|h
    · simp [ih h]
    · obtain ⟨u,hu,rfl⟩:=List.mem_map.mp h
      simp [ih hu]

theorem subdivide_mirror (b:List V→V) (g:V→V) (hb:∀ s,b (s.map g)=g (b s))
    (s:List V) : subdivide b (s.map g)=mirror g (subdivide b s) := by
  induction hn:s.length using Nat.strong_induction_on generalizing s with
  | h n ih =>
    cases s with
    | nil => rfl
    | cons v s =>
      change subdivide b ((v::s).map g)=mirror g (subdivide b (v::s))
      rw [List.map_cons,subdivide_cons,subdivide_cons]
      rw [←List.map_cons,faces_map g]
      unfold mirror cone
      rw [List.map_map,List.flatMap_map,List.map_flatMap]
      have he : b (List.map g (v::s))=g (b (v::s)) := hb _
      rw [he]
      rw [List.map_flatMap]
      apply List.flatMap_congr
      intro u hu
      have hlen:=face_length hu
      have hi:=ih u.length (by omega) u rfl
      rw [hi]
      unfold mirror
      rw [List.map_map]
      rfl

theorem refineChain_mirror (b:List V→V) (g:V→V) (hb:∀ s,b (s.map g)=g (b s)) (C:Chain V) :
    refineChain b (mirror g C)=mirror g (refineChain b C) := by
  unfold refineChain mirror
  rw [List.flatMap_map,List.map_flatMap]
  apply List.flatMap_congr
  intro s hs
  exact subdivide_mirror b g hb s

def iterRefine (b:List V→V) : ℕ→Chain V→Chain V
  | 0,C=>C
  | n+1,C=>refineChain b (iterRefine b n C)

theorem iterRefine_respects (b:List V→V) (n:ℕ) {C D:Chain V} (h:C≡₂D) :
    iterRefine b n C≡₂iterRefine b n D := by
  induction n with
  | zero => exact h
  | succ n ih => exact refineChain_respects b ih

theorem iterRefine_chain_map (b:List V→V) (n:ℕ) (C:Chain V) :
    boundary (iterRefine b n C)≡₂iterRefine b n (boundary C) := by
  induction n with
  | zero => exact chainEq_refl _
  | succ n ih =>
    rw [iterRefine,iterRefine]
    exact chainEq_trans (refineChain_chain_map _ _) (refineChain_respects b ih)

theorem iterRefine_append (b:List V→V) (n:ℕ) (C D:Chain V) :
    iterRefine b n (C++D)=iterRefine b n C++iterRefine b n D := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterRefine,ih,refineChain_append]

theorem iterRefine_mirror (b:List V→V) (g:V→V) (hb:∀ s,b (s.map g)=g (b s)) (n:ℕ) (C:Chain V) :
    iterRefine b n (mirror g C)=mirror g (iterRefine b n C) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [iterRefine,ih,refineChain_mirror b g hb]

theorem iterRefine_length (b:List V→V) (n k:ℕ) (C:Chain V)
    (h:∀ s∈C,s.length=k) : ∀ s∈iterRefine b n C,s.length=k := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro s hs
    obtain ⟨t,ht,hst⟩:=List.mem_flatMap.mp hs
    exact (subdivide_length b hst).trans (ih t ht)

theorem refined_hemisphere_boundary (b:List V→V) (g:V→V) (hg:Function.Involutive g)
    (hb:∀ s,b (s.map g)=g (b s)) (v:ℕ→V) (N k:ℕ) :
    boundary (iterRefine b N (hemisphere g v (k+1)))≡₂
      iterRefine b N (hemisphere g v k)++mirror g (iterRefine b N (hemisphere g v k)) := by
  apply chainEq_trans (iterRefine_chain_map b N _)
  have h:=iterRefine_respects b N (hemisphere_boundary g hg v k)
  rw [iterRefine_append,iterRefine_mirror b g hb] at h
  exact h

end R163.Actual.Tucker
