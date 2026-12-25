import R163.ActualHamSandwich
import Mathlib.Data.ZMod.Basic

/-! Finite mod-two augmented simplex chains. Lists retain all
multiplicities; no topology theorem is asserted in this module. -/
namespace R163.Actual.Tucker
open scoped BigOperators
abbrev Parity := ZMod 2
abbrev Chain (V:Type*) := List (List V)
abbrev Cochain (V:Type*) := List V → Parity

def eval {V:Type*} (f:Cochain V) (C:Chain V) : Parity :=
  (C.map f).sum

def faces {V:Type*} : List V→Chain V
  | [] => []
  | a::s => s::(faces s).map (a::·)

def coboundary {V:Type*} (f:Cochain V) (s:List V) : Parity := eval f (faces s)
def boundary {V:Type*} (C:Chain V) : Chain V := C.flatMap faces

def cone {V:Type*} (v:V) (C:Chain V) : Chain V := C.map (v::·)

def chainEq {V:Type*} (C D:Chain V) : Prop := ∀ f:Cochain V,eval f C=eval f D

notation:50 C " ≡₂ " D => chainEq C D

lemma parity_twice (x:Parity) : x+x=0 := by
  have h : (2:Parity)=0 := by decide
  rw [←two_mul,h,zero_mul]

@[simp] theorem eval_nil {V:Type*} (f:Cochain V) : eval f []=0 := rfl
@[simp] theorem eval_cons {V:Type*} (f:Cochain V) (s:List V) (C:Chain V) :
    eval f (s::C)=f s+eval f C := rfl
@[simp] theorem eval_append {V:Type*} (f:Cochain V) (C D:Chain V) :
    eval f (C++D)=eval f C+eval f D := by simp [eval]
theorem eval_map {V W:Type*} (f:Cochain W) (g:List V→List W) (C:Chain V) :
    eval f (C.map g)=eval (fun s=>f (g s)) C := by simp [eval,List.map_map,Function.comp_def]
theorem eval_flatMap {V W:Type*} (f:Cochain W) (g:List V→Chain W) (C:Chain V) :
    eval f (C.flatMap g)=eval (fun s=>eval f (g s)) C := by
  induction C with
  | nil => rfl
  | cons s C ih =>
    rw [List.flatMap_cons,eval_append,ih,eval_cons]
@[simp] theorem eval_boundary {V:Type*} (f:Cochain V) (C:Chain V) :
    eval f (boundary C)=eval (coboundary f) C := eval_flatMap f faces C
@[simp] theorem eval_cone {V:Type*} (f:Cochain V) (v:V) (C:Chain V) :
    eval f (cone v C)=eval (fun s=>f (v::s)) C := eval_map f _ C

@[simp] theorem coboundary_nil {V:Type*} (f:Cochain V) : coboundary f []=0 := rfl
@[simp] theorem coboundary_cons {V:Type*} (f:Cochain V) (v:V) (s:List V) :
    coboundary f (v::s)=f s+coboundary (fun t=>f (v::t)) s := by
  unfold coboundary
  rw [faces,eval_cons,eval_map]

theorem eval_add {V:Type*} (f g:Cochain V) (C:Chain V) :
    eval (fun s=>f s+g s) C=eval f C+eval g C := by
  induction C with
  | nil => simp
  | cons s C ih => simp only [eval_cons,ih]; abel

theorem coboundary_add {V:Type*} (f g:Cochain V) (s:List V) :
    coboundary (fun t=>f t+g t) s=coboundary f s+coboundary g s := eval_add f g (faces s)

theorem coboundary_square {V:Type*} (f:Cochain V) (s:List V) :
    coboundary (coboundary f) s=0 := by
  induction s generalizing f with
  | nil => rfl
  | cons v s ih =>
    rw [coboundary_cons]
    simp only [coboundary_cons]
    rw [coboundary_add,ih,add_zero,parity_twice]

theorem boundary_square {V:Type*} (C:Chain V) : boundary (boundary C) ≡₂ [] := by
  intro f
  simp only [eval_boundary,eval_nil]
  induction C with
  | nil => rfl
  | cons s C ih => rw [eval_cons,coboundary_square,ih,zero_add]

theorem boundary_cone {V:Type*} (v:V) (C:Chain V) :
    boundary (cone v C) ≡₂ C++cone v (boundary C) := by
  intro f
  simp only [eval_boundary,eval_cone,eval_append,coboundary_cons,eval_add]

theorem chainEq_append {V:Type*} {C D E F:Chain V} (h1:C≡₂D) (h2:E≡₂F) :
    C++E≡₂D++F := by intro f; simp only [eval_append,h1 f,h2 f]

theorem chainEq_flatMap {V W:Type*} (g:List V→Chain W) {C D:Chain V} (h:C≡₂D) :
    C.flatMap g≡₂D.flatMap g := by intro f; simp only [eval_flatMap]; exact h _

theorem chainEq_cone {V:Type*} (v:V) {C D:Chain V} (h:C≡₂D) :
    cone v C≡₂cone v D := by intro f; simp only [eval_cone]; exact h _

theorem chainEq_refl {V:Type*} (C:Chain V) : C≡₂C := fun _=>rfl

theorem chainEq_trans {V:Type*} {C D E:Chain V} (h:C≡₂D) (h':D≡₂E) : C≡₂E :=
  fun f=>(h f).trans (h' f)

theorem chainEq_cancel {V:Type*} (C:Chain V) : C++C≡₂[] := by
  intro f; simp only [eval_append,eval_nil,parity_twice]

theorem face_length {V:Type*} {s t:List V} (h:t∈faces s) : t.length+1=s.length := by
  induction s generalizing t with
  | nil => simp [faces] at h
  | cons a s ih =>
    simp only [faces,List.mem_cons,List.mem_map] at h
    rcases h with rfl|⟨u,hu,rfl⟩
    · simp
    · simp only [List.length_cons]; have H:=ih hu; omega

theorem face_sublist {V:Type*} {s t:List V} (h:t∈faces s) : t.Sublist s := by
  induction s generalizing t with
  | nil => simp [faces] at h
  | cons a s ih =>
    simp only [faces,List.mem_cons,List.mem_map] at h
    rcases h with rfl|⟨u,hu,rfl⟩
    · exact List.Sublist.cons _ (List.Sublist.refl _)
    · exact List.Sublist.cons_cons _ (ih hu)

end R163.Actual.Tucker
