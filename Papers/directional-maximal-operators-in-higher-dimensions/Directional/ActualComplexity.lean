import Directional.ActualTubeStrong
import Directional.ScalarTree
namespace Directional
open Set
open scoped ENNReal BigOperators Topology
noncomputable section
set_option maxHeartbeats 1700000

def coordinateZero {d k:ℕ} (h:Fin k→Form (EVec d)) (i:Fin k) (S:Set (EVec d)):Set (EVec d):=
  {u∈S|h i u=0}
def ratioAnnulus {d:ℕ} (H G:Form (EVec d))(r:ℝ)(S:Set (EVec d)):Set (EVec d):=
  {u∈S|H u≠0∧r ≤ |G u/H u|∧ |G u/H u| ≤2*r}
def ratioSlice {d:ℕ} (H G:Form (EVec d))(l:ℤ)(S:Set (EVec d)):Set (EVec d):=
  {u∈S|H u≠0∧(2:ℝ)^l < |G u/H u|∧ |G u/H u| ≤2^(l+1)}

/-- Exact finite complexity proof trees. The linear image constructor
does not add cost: it records the same containing-subspace construction
after choosing coordinates on that subspace. The slice constructor uses
one invertible coordinate system for *every* pair and every dyadic scale. -/
inductive Complexity : (d:ℕ)→ℕ→Set (EVec d)→Prop
  | axis {d b:ℕ} (S:Set (EVec d)) (v:EVec d)
      (h:∀ u∈S,∃ a:ℝ,u=a•v):Complexity d b S
  | widen {d b:ℕ} {S:Set (EVec d)} (h:Complexity d b S):Complexity d (b+1) S
  | union {d b:ℕ} {S T:Set (EVec d)}
      (hS:Complexity d b S)(hT:Complexity d b T):Complexity d (b+1) (S∪T)
  | linearImage {d m b:ℕ} (A:EVec m→ₗ[ℝ] EVec d)
      (hA:Function.Injective A) (S:Set (EVec m)) (hS:Complexity m b S):
      Complexity d b (A '' S)
  | slice {d b:ℕ} (hd:2≤d) (U:EVec d≃ₗ[ℝ] EVec d) (S:Set (EVec d))
      (hzero:∀ i:Fin d,Complexity d b (coordinateZero (fun j=>(coordForm j).comp U.toLinearMap) i S))
      (hslice:∀ i j:Fin d,i<j→∀ l:ℤ,Complexity d b
        (ratioSlice ((coordForm i).comp U.toLinearMap) ((coordForm j).comp U.toLinearMap) l S)):
      Complexity d (b+1) S

lemma complexity_empty (d b:ℕ):Complexity d b ∅:=Complexity.axis _ 0 (fun u hu=>False.elim (not_mem_empty u hu))

theorem complexity_mono_cost {d b c:ℕ}{S:Set (EVec d)}(h:Complexity d b S)(hbc:b≤c):
    Complexity d c S:=by
  induction c,hbc using Nat.le_induction with
  |base=>exact h
  |succ c hc ih=>exact Complexity.widen ih

theorem complexity_hereditary {d b:ℕ}{S:Set (EVec d)} (h:Complexity d b S)
    {T:Set (EVec d)}(hT:T⊆S):Complexity d b T:=by
  induction h with
  |axis S v h=>exact Complexity.axis T v (fun u hu=>h u (hT hu))
  |widen h ih=>exact Complexity.widen (ih hT)
  |@union d b S1 S2 h1 h2 ih1 ih2=>
    have he:T=(T∩S1)∪(T∩S2):=by
      ext x;constructor
      · intro hx;exact (hT hx).elim (fun h=>Or.inl ⟨hx,h⟩) (fun h=>Or.inr ⟨hx,h⟩)
      · rintro (h|h);exact h.1;exact h.1
    rw [he]
    exact Complexity.union (ih1 inter_subset_right) (ih2 inter_subset_right)
  |@linearImage d m b A hA S hS ih=>
    let W:=S∩A ⁻¹' T
    have hW:W⊆S:=inter_subset_left
    have he:A '' W=T:=by
      ext x;constructor
      · rintro ⟨y,hy,rfl⟩;exact hy.2
      · intro hx
        obtain ⟨y,hy,rfl⟩:=hT hx
        exact ⟨y,⟨hy,hx⟩,rfl⟩
    rw [←he]
    exact Complexity.linearImage A hA W (ih hW)
  |@slice d b hd U S hzero hslice ihz ihs=>
    exact Complexity.slice hd U T
      (fun i=>ihz i (fun _ h=>⟨hT h.1,h.2⟩))
      (fun i j hij l=>ihs i j hij l (fun _ h=>⟨hT h.1,h.2⟩))

lemma complexity_finite_union {d b:ℕ}(n:ℕ)(F:Fin n→Set (EVec d))(hF:∀ i,Complexity d b (F i)):
    Complexity d (b+n) (⋃ i,F i):=by
  induction n with
  |zero=>simpa using complexity_empty d b
  |succ n ih=>
    have he:(⋃ i,F i)=F 0∪⋃ i:Fin n,F i.succ:=by
      ext x;constructor
      · intro hx
        obtain ⟨i,hi⟩:=mem_iUnion.mp hx
        exact Fin.cases (fun h=>Or.inl h) (fun i h=>Or.inr (mem_iUnion.mpr ⟨i,h⟩)) i hi
      · rintro (hx|hx)
        · exact mem_iUnion.mpr ⟨0,hx⟩
        · obtain ⟨i,hi⟩:=mem_iUnion.mp hx;exact mem_iUnion.mpr ⟨i.succ,hi⟩
    rw [he]
    exact Complexity.union (complexity_mono_cost (hF 0) (Nat.le_add_right b n)) (ih _ (fun i=>hF i.succ))

lemma complexity_finite_cover {d b:ℕ}{S:Set (EVec d)}(n:ℕ)(F:Fin n→Set (EVec d))
    (hF:∀ i,Complexity d b (F i))(hS:S⊆⋃ i,F i):
    Complexity d (b+n) S:=complexity_hereditary (complexity_finite_union n F hF) hS

lemma complexity_finset_union {d b:ℕ}{I:Type*}(K:Finset I)(F:I→Set (EVec d))
    (hF:∀ i∈K,Complexity d b (F i)):
    Complexity d (b+K.card) (⋃ i∈K,F i):=by
  classical
  induction K using Finset.induction_on with
  |empty=>simpa using complexity_empty d b
  |insert a K ha ih=>
    have he:(⋃ i∈insert a K,F i)=F a∪⋃ i∈K,F i:=by
      ext x;simp [Finset.mem_insert,or_and_right,exists_or]
    rw [he,Finset.card_insert_of_notMem ha]
    exact Complexity.union (complexity_mono_cost (hF _ (Finset.mem_insert_self ..)) (Nat.le_add_right b K.card))
      (ih (fun i hi=>hF i (Finset.mem_insert_of_mem hi)))

/-- A fixed finite rank is inherited under actual injective coordinate
maps, via extension of linear tests from their genuine range. -/
lemma extend_form_linear_injection {d m:ℕ}(A:EVec m→ₗ[ℝ] EVec d)(hA:Function.Injective A)(h:Form (EVec m)):
    ∃ g:Form (EVec d),g.comp A=h:=by
  let T:=LinearEquiv.ofInjective A hA
  obtain ⟨g,hg⟩:=LinearMap.exists_extend (h.comp T.symm.toLinearMap)
  refine ⟨g,?_⟩
  ext x
  have H:=LinearMap.congr_fun hg (T x)
  change g (A x)=h (T.symm (T x)) at H
  simpa only [LinearEquiv.symm_apply_apply] using H

theorem hasTree_image_injective {d m:ℕ}(A:EVec m→ₗ[ℝ] EVec d)(hA:Function.Injective A)
    (h:Form (EVec m))(g:Form (EVec d))(hg:g.comp A=h)
    (η:ℝ)(n:ℕ)(S:Set (EVec m))(ht:HasTree h η n S):
    HasTree g η n (A '' S):=by
  have hG:∀ u,g (A u)=h u:=LinearMap.congr_fun hg
  induction n generalizing S with
  |zero=>
    obtain ⟨u,hu,hun⟩:=ht
    exact ⟨A u,⟨u,hu,rfl⟩,by rw [hG];exact hun⟩
  |succ n ih=>
    obtain ⟨l,h0,h1⟩:=ht
    obtain ⟨L,hL⟩:=extend_form_linear_injection A hA l
    have he:∀ i:ℝ,A '' band h l η i S⊆band g L η i (A '' S):=by
      intro i v hv
      obtain ⟨u,hu,rfl⟩:=hv
      refine ⟨⟨u,hu.1,rfl⟩,by rw [hG];exact hu.2.1,?_⟩
      change |L (A u)/g (A u)-i| ≤η
      have hLu:L (A u)=l u:=LinearMap.congr_fun hL u
      rw [hG,hLu]
      exact hu.2.2
    exact ⟨L,(ih _ h0).mono (he 0),(ih _ h1).mono (he 1)⟩

theorem rank_bound_preimage {d m R:ℕ}(η:ℝ)(A:EVec m→ₗ[ℝ] EVec d)(hA:Function.Injective A)
    {S:Set (EVec d)}(hS:adaptiveWeight η S≤(R:ℕ∞)):
    adaptiveWeight η (A ⁻¹' S)≤(R:ℕ∞):=by
  apply adaptiveWeight_le_iff.mpr
  intro h ht
  obtain ⟨g,hg⟩:=extend_form_linear_injection A hA h
  have H:=hasTree_image_injective A hA h g hg η R (A ⁻¹' S) ht
  exact (adaptiveWeight_le_iff.mp hS g) (H.mono (image_preimage_subset A S))

end
end Directional
