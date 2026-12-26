import Directional.BorsukSupport
namespace Directional.Borsuk
open Finset Finsupp Set
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2300000
variable {A B:Type*}[DecidableEq A][DecidableEq B]

/-- The induced simplicial chain map kills a collapsed simplex. -/
def simplexImage (f:A→B)(s:Finset A):Chain B:=
  if Set.InjOn f (↑s:Set A) then simplex (s.image f) else 0
def labelChain (f:A→B):Chain A→ₗ[F₂]Chain B:=extendChain (simplexImage f)
@[simp] lemma labelChain_simplex (f:A→B)(s:Finset A):
    labelChain f (simplex s)=simplexImage f s:=extendChain_simplex _ _

lemma erase_image_of_injOn (f:A→B)(s:Finset A)(h:Set.InjOn f (↑s:Set A)) (a:A)(ha:a∈s):
    (s.erase a).image f=(s.image f).erase (f a):=by
  ext b
  simp only [Finset.mem_image,Finset.mem_erase]
  constructor
  · rintro ⟨v,⟨hne,hv⟩,rfl⟩
    exact ⟨fun he=>hne (h hv ha he),⟨v,hv,rfl⟩⟩
  · rintro ⟨hne,⟨v,hv,rfl⟩⟩
    exact ⟨v,⟨fun he=>hne (congrArg f he),hv⟩,rfl⟩

lemma erase_same_image (f:A→B)(s:Finset A){a b:A}(ha:a∈s)(hb:b∈s)(hab:a≠b)(he:f a=f b):
    (s.erase a).image f=(s.erase b).image f:=by
  ext z
  simp only [Finset.mem_image,Finset.mem_erase]
  constructor
  · rintro ⟨v,⟨hvne,hv⟩,rfl⟩
    by_cases h:v=b
    · subst v;exact ⟨a,⟨hab,ha⟩,he⟩
    · exact ⟨v,⟨h,hv⟩,rfl⟩
  · rintro ⟨v,⟨hvne,hv⟩,rfl⟩
    by_cases h:v=a
    · subst v;exact ⟨b,⟨Ne.symm hab,hb⟩,he.symm⟩
    · exact ⟨v,⟨h,hv⟩,rfl⟩
lemma erase_same_injective (f:A→B)(s:Finset A){a b:A}(ha:a∈s)(hb:b∈s)(hab:a≠b)(he:f a=f b):
    Set.InjOn f (↑(s.erase a):Set A) ↔ Set.InjOn f (↑(s.erase b):Set A):=by
  rw [←Finset.card_image_iff,←Finset.card_image_iff,erase_same_image f s ha hb hab he,
    Finset.card_erase_of_mem ha,Finset.card_erase_of_mem hb]

theorem label_boundary_simplex (f:A→B)(s:Finset A):
    boundary (labelChain f (simplex s))=labelChain f (boundary (simplex s)):=by
  classical
  simp only [labelChain_simplex,boundary_simplex,map_sum]
  unfold simplexImage
  by_cases h:Set.InjOn f (↑s:Set A)
  · rw [if_pos h,boundary_simplex]
    have hG:∀ a∈s,Set.InjOn f (↑(s.erase a):Set A):=
      fun a _=>h.mono (Finset.erase_subset _ _)
    have hEq:∀ a∈s,(if Set.InjOn f (↑(s.erase a):Set A) then simplex ((s.erase a).image f) else 0)=
        simplex ((s.image f).erase (f a)):=by
      intro a ha
      rw [if_pos (hG a ha),erase_image_of_injOn f s h a ha]
    rw [Finset.sum_congr rfl hEq,Finset.sum_image h]
  · rw [if_neg h,map_zero]
    unfold Set.InjOn at h
    push_neg at h
    obtain ⟨a,ha,b,hb,he,hab⟩:=h
    have ha':a∈s:=ha
    have hb':b∈s.erase a:=Finset.mem_erase.mpr ⟨Ne.symm hab,hb⟩
    let G: A→Chain B :=fun c=>if Set.InjOn f (↑(s.erase c):Set A)
      then simplex ((s.erase c).image f) else 0
    change 0=∑ c∈s,G c
    rw [←Finset.sum_erase_add _ _ ha',←Finset.sum_erase_add _ _ hb']
    have hzero:∑ c∈(s.erase a).erase b,G c=0:=by
      apply Finset.sum_eq_zero
      intro c hc
      have hc0:=Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)
      have hc1:=Finset.mem_erase.mp hc
      have hn:¬Set.InjOn f (↑(s.erase c):Set A):=by
        intro H
        exact hab (H (Finset.mem_erase.mpr ⟨Ne.symm hc0.1,ha⟩)
          (Finset.mem_erase.mpr ⟨Ne.symm hc1.1,hb⟩) he)
      change (if Set.InjOn f (↑(s.erase c):Set A) then simplex ((s.erase c).image f) else 0)=0
      rw [if_neg hn]
    have hEq:G a=G b:=by
      unfold G
      by_cases hh:Set.InjOn f (↑(s.erase a):Set A)
      · rw [if_pos hh,if_pos ((erase_same_injective f s ha hb hab he).mp hh),erase_same_image f s ha hb hab he]
      · rw [if_neg hh,if_neg (fun H=>hh ((erase_same_injective f s ha hb hab he).mpr H))]
    rw [hzero,zero_add,hEq,ZModModule.add_self]

theorem label_boundary (f:A→B)(c:Chain A):boundary (labelChain f c)=labelChain f (boundary c):=by
  have h:boundary.comp (labelChain f)=(labelChain f).comp boundary:=
    chainMap_ext (fun s=>label_boundary_simplex f s)
  exact LinearMap.congr_fun h c

lemma label_relabel_simplex (f:A→B)(e:A≃A)(g:B≃B)(s:Finset A)
    (hf:∀ a∈s,f (e a)=g (f a)):
    labelChain f (relabel e (simplex s))=relabel g (labelChain f (simplex s)):=by
  classical
  simp only [relabel_simplex,labelChain_simplex,simplexImage]
  have hInj:Set.InjOn f (↑(s.map e.toEmbedding):Set A)↔Set.InjOn f (↑s:Set A):=by
    constructor
    · intro h a ha b hb hab
      apply e.injective
      apply h (Finset.mem_map.mpr ⟨a,ha,rfl⟩) (Finset.mem_map.mpr ⟨b,hb,rfl⟩)
      change f (e a)=f (e b)
      rw [hf a ha,hf b hb,hab]
    · intro h a ha b hb hab
      obtain ⟨u,hu,rfl⟩:=Finset.mem_map.mp ha
      obtain ⟨v,hv,rfl⟩:=Finset.mem_map.mp hb
      apply congrArg e
      apply h hu hv
      apply g.injective
      rw [←hf u hu,←hf v hv]
      exact hab
  by_cases h:Set.InjOn f (↑s:Set A)
  · rw [if_pos (hInj.mpr h),if_pos h,relabel_simplex]
    congr 1
    ext z
    simp only [Finset.mem_image,Finset.mem_map]
    constructor
    · rintro ⟨a,⟨u,hu,rfl⟩,he⟩
      exact ⟨f u,⟨u,hu,rfl⟩,(hf u hu).symm.trans he⟩
    · rintro ⟨v,⟨u,hu,rfl⟩,he⟩
      exact ⟨e u,⟨u,hu,rfl⟩,(hf u hu).trans he⟩
  · rw [if_neg (fun H=>h (hInj.mp H)),if_neg h,map_zero]
lemma label_relabel (f:A→B)(e:A≃A)(g:B≃B){c:Chain A}
    (hf:∀ s∈c.support,∀a∈s,f (e a)=g (f a)):
    labelChain f (relabel e c)=relabel g (labelChain f c):=by
  have h0:(∑ s∈c.support,c s•simplex s)=c:=by
    calc
      _=c.sum (fun s a=>Finsupp.single s a):=by
        unfold Finsupp.sum
        apply Finset.sum_congr rfl
        intro s hs
        rw [simplex,Finsupp.smul_single_one]
      _=c:=Finsupp.sum_single c
  nth_rewrite 1 2 [←h0]
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro s hs
  rw [label_relabel_simplex f e g s (hf s hs)]
end
end Directional.Borsuk
