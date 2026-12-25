import R163.ActualTuckerChains

/-! Actual recursive simplex refinement with multiplicities retained modulo two.
For a center function on nonempty faces, subdivision is iterated coning.
Its chain-map identity follows from the augmented boundary square zero. -/
namespace R163.Actual.Tucker
open scoped BigOperators

variable {V:Type*}

def refine (b:List V→V) : ℕ→List V→Chain V
  | 0,s => [s]
  | k+1,s => cone (b s) ((faces s).flatMap (refine b k))

def subdivide (b:List V→V) (s:List V) : Chain V := refine b s.length s

@[simp] theorem subdivide_nil (b:List V→V) : subdivide b []=[[]] := rfl

theorem subdivide_cons (b:List V→V) (v:V) (s:List V) :
    subdivide b (v::s)=cone (b (v::s)) ((faces (v::s)).flatMap (subdivide b)) := by
  unfold subdivide
  rw [List.length_cons,refine]
  congr 1
  apply List.flatMap_congr
  intro t ht
  have h:=face_length ht
  rw [List.length_cons] at h
  rw [show t.length=s.length by omega]

theorem eval_congr_mem (f g:Cochain V) (C:Chain V) (h:∀ s∈C,f s=g s) :
    eval f C=eval g C := by
  unfold eval
  rw [List.map_congr_left h]

theorem boundary_single (s:List V) : boundary [s]=faces s := by simp [boundary]

theorem eval_faces_square (f:Cochain V) (s:List V) :
    eval f (boundary (faces s))=0 := by
  rw [←boundary_single s]
  exact boundary_square [s] f

theorem subdivide_chain_map (b:List V→V) (s:List V) :
    boundary (subdivide b s) ≡₂ (faces s).flatMap (subdivide b) := by
  induction hn:s.length using Nat.strong_induction_on generalizing s with
  | h n ih =>
    cases s with
    | nil =>
      intro f
      simp [faces,boundary]
    | cons v s =>
      let t:=v::s
      let C:Chain V:=(faces t).flatMap (subdivide b)
      have H : boundary C ≡₂ [] := by
        intro f
        change eval f (boundary ((faces t).flatMap (subdivide b)))=0
        rw [eval_boundary,eval_flatMap]
        have he : eval (fun u=>eval (coboundary f) (subdivide b u)) (faces t)=
            eval (fun u=>eval f ((faces u).flatMap (subdivide b))) (faces t) := by
          apply eval_congr_mem
          intro u hu
          have hlu:=face_length hu
          have hlt : u.length<n := by change u.length+1=t.length at hlu; change t.length=n at hn; omega
          have hi:=ih u.length hlt u rfl f
          rwa [eval_boundary] at hi
        rw [he]
        simp only [eval_flatMap]
        exact coboundary_square (fun u=>eval f (subdivide b u)) t
      intro f
      change eval f (boundary (subdivide b (v::s)))=eval f C
      rw [subdivide_cons]
      change eval f (boundary (cone (b t) C))=eval f C
      rw [boundary_cone (b t) C f,eval_append,eval_cone,H]
      simp

def refineChain (b:List V→V) (C:Chain V) : Chain V := C.flatMap (subdivide b)

theorem refineChain_chain_map (b:List V→V) (C:Chain V) :
    boundary (refineChain b C) ≡₂ refineChain b (boundary C) := by
  intro f
  unfold refineChain boundary
  change eval f (boundary (C.flatMap (subdivide b)))=eval f ((C.flatMap faces).flatMap (subdivide b))
  simp only [eval_boundary,eval_flatMap]
  apply eval_congr_mem
  intro s hs
  have h:=subdivide_chain_map b s f
  simpa only [eval_boundary,eval_flatMap] using h

theorem refineChain_respects (b:List V→V) {C D:Chain V} (h:C≡₂D) :
    refineChain b C≡₂refineChain b D := chainEq_flatMap _ h

theorem refineChain_append (b:List V→V) (C D:Chain V) :
    refineChain b (C++D)=refineChain b C++refineChain b D := List.flatMap_append

theorem subdivide_length (b:List V→V) {s t:List V} (ht:t∈subdivide b s) :
    t.length=s.length := by
  induction hn:s.length using Nat.strong_induction_on generalizing s t with
  | h n ih =>
    cases s with
    | nil => simp at ht hn; simp [ht,←hn]
    | cons v s =>
      rw [subdivide_cons,cone,List.mem_map] at ht
      obtain ⟨u,hu,rfl⟩:=ht
      obtain ⟨a,ha,hau⟩:=List.mem_flatMap.mp hu
      have hf:=face_length ha
      have ha' : a.length<n := by omega
      have H:=ih a.length ha' hau rfl
      simp only [List.length_cons] at *
      omega

end R163.Actual.Tucker
