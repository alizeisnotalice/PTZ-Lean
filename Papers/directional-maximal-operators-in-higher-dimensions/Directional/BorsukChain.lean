import Mathlib
namespace Directional.Borsuk
open Finset Finsupp
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2100000
abbrev F₂:=ZMod 2
abbrev Chain (A:Type*):=Finset A→₀F₂
variable {A B C:Type*}[DecidableEq A][DecidableEq B][DecidableEq C]

def simplex (s:Finset A):Chain A:=Finsupp.single s 1
def extendChain (F:Finset A→Chain B):Chain A→ₗ[F₂]Chain B:=Finsupp.linearCombination F₂ F
@[simp] lemma extendChain_simplex (F:Finset A→Chain B)(s:Finset A):
    extendChain F (simplex s)=F s:=by simp [extendChain,simplex]
lemma chainMap_ext {F G:Chain A→ₗ[F₂]Chain B}(h:∀ s,F (simplex s)=G (simplex s)):F=G:=by
  apply Finsupp.lhom_ext
  intro s a
  rw [←Finsupp.smul_single_one s a,show Finsupp.single s (1:F₂)=simplex s from rfl, map_smul,map_smul,h]

def boundary : Chain A→ₗ[F₂]Chain A:=
  extendChain (fun s=>∑ a∈s,simplex (s.erase a))
@[simp] lemma boundary_simplex (s:Finset A):boundary (simplex s)=∑ a∈s,simplex (s.erase a):=extendChain_simplex _ _
@[simp] lemma boundary_empty:boundary (simplex (∅:Finset A))=0:=by simp

def cone (a:A):Chain A→ₗ[F₂]Chain A:=extendChain (fun s=>if a∈s then 0 else simplex (insert a s))
@[simp] lemma cone_simplex (a:A)(s:Finset A):
    cone a (simplex s)=if a∈s then 0 else simplex (insert a s):=extendChain_simplex _ _

/-- Augmented simplicial cone homotopy over characteristic two. -/
theorem boundary_cone_simplex (a:A)(s:Finset A):
    boundary (cone a (simplex s))+cone a (boundary (simplex s))=simplex s:=by
  classical
  by_cases ha:a∈s
  · rw [cone_simplex,if_pos ha,map_zero,zero_add,boundary_simplex,map_sum]
    rw [Finset.sum_eq_single a]
    · rw [cone_simplex,if_neg (notMem_erase _ _),insert_erase ha]
    · intro b hb hba
      rw [cone_simplex,if_pos (mem_erase.mpr ⟨Ne.symm hba,ha⟩)]
    · intro h;exact False.elim (h ha)
  · rw [cone_simplex,if_neg ha,boundary_simplex,Finset.sum_insert ha,Finset.erase_insert ha,
      boundary_simplex,map_sum]
    have he:∀ b∈s,simplex ((insert a s).erase b)=cone a (simplex (s.erase b)):=by
      intro b hb
      have hab:a≠b:=fun he=>ha (he.symm ▸ hb)
      rw [cone_simplex,if_neg (fun h=>ha (Finset.mem_of_mem_erase h)),Finset.erase_insert_of_ne hab]
    rw [Finset.sum_congr rfl he]
    rw [add_assoc,ZModModule.add_self,add_zero]

theorem boundary_cone (a:A)(c:Chain A):
    boundary (cone a c)+cone a (boundary c)=c:=by
  have h:(boundary.comp (cone a)+(cone a).comp boundary:Chain A→ₗ[F₂]Chain A)=LinearMap.id:=
    chainMap_ext (fun s=>boundary_cone_simplex a s)
  exact LinearMap.congr_fun h c

theorem boundary_sq_simplex (s:Finset A):boundary (boundary (simplex s))=0:=by
  classical
  induction s using Finset.induction_on with
  |empty=>simp
  |insert a s ha ih=>
    have hS:cone a (simplex s)=simplex (insert a s):=by rw [cone_simplex,if_neg ha]
    have H:=boundary_cone a (simplex s)
    have H2:=boundary_cone a (boundary (simplex s))
    rw [ih,map_zero,add_zero] at H2
    have H3:=congrArg (fun x:Chain A=>boundary x) H
    simp only [map_add,H2] at H3
    have H4:boundary (boundary (cone a (simplex s)))=0:=by
      exact add_right_cancel (H3.trans (zero_add _).symm)
    rwa [hS] at H4
theorem boundary_sq (c:Chain A):boundary (boundary c)=0:=by
  have h:(boundary.comp boundary:Chain A→ₗ[F₂]Chain A)=0:=chainMap_ext (fun s=>boundary_sq_simplex s)
  exact LinearMap.congr_fun h c

/-- Equivalences relabel all vertices of an augmented simplex. -/
def relabel (e:A≃B):Chain A→ₗ[F₂]Chain B:=extendChain (fun s=>simplex (s.map e.toEmbedding))
@[simp] lemma relabel_simplex (e:A≃B)(s:Finset A):
    relabel e (simplex s)=simplex (s.map e.toEmbedding):=extendChain_simplex _ _
lemma relabel_boundary (e:A≃B)(c:Chain A):relabel e (boundary c)=boundary (relabel e c):=by
  have h:(relabel e).comp boundary=boundary.comp (relabel e):=by
    apply chainMap_ext
    intro s
    simp only [LinearMap.comp_apply,boundary_simplex,map_sum,relabel_simplex]
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro a ha
    congr 1
    simp
  exact LinearMap.congr_fun h c

lemma relabel_cone (e:A≃B)(a:A)(c:Chain A):
    relabel e (cone a c)=cone (e a) (relabel e c):=by
  have h:(relabel e).comp (cone a)=(cone (e a)).comp (relabel e):=by
    apply chainMap_ext
    intro s
    simp only [LinearMap.comp_apply,cone_simplex,relabel_simplex]
    by_cases ha:a∈s
    · simp [ha]
    · simp [ha]
  exact LinearMap.congr_fun h c

lemma relabel_id (c:Chain A):relabel (Equiv.refl A) c=c:=by
  have he:relabel (Equiv.refl A)=LinearMap.id:=
    chainMap_ext (fun s=>by rw [relabel_simplex];congr 1;simp)
  exact LinearMap.congr_fun he c

lemma relabel_comp (e:A≃B)(f:B≃C)(c:Chain A):relabel f (relabel e c)=relabel (e.trans f) c:=by
  have he:(relabel f).comp (relabel e)=relabel (e.trans f):=
    chainMap_ext (fun s=>by simp [Finset.map_map])
  exact LinearMap.congr_fun he c

lemma relabel_involution (e:A≃A)(he:∀ a,e (e a)=a)(c:Chain A):relabel e (relabel e c)=c:=by
  rw [relabel_comp,show e.trans e=Equiv.refl A from Equiv.ext he,relabel_id]

end
end Directional.Borsuk
