import Directional.BorsukChain
namespace Directional.Borsuk
open Finset Finsupp
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1800000
variable {A B:Type*}[DecidableEq A][DecidableEq B]

def Supported (P:Finset A→Prop)(c:Chain A):Prop:=∀ s∈c.support,P s
lemma supported_zero (P:Finset A→Prop):Supported P 0:=by simp [Supported]
lemma supported_simplex {P:Finset A→Prop}{s:Finset A}(hs:P s):Supported P (simplex s):=by
  intro t ht
  have hne:=Finsupp.mem_support_iff.mp ht
  by_cases he:t=s
  · exact he.symm ▸ hs
  · simp [simplex,Finsupp.single_eq_of_ne (Ne.symm he)] at hne
lemma supported_mono {P Q:Finset A→Prop}{c:Chain A}(h:Supported P c)(hPQ:∀ s,P s→Q s):Supported Q c:=
  fun s hs=>hPQ s (h s hs)
lemma supported_add {P:Finset A→Prop}{c e:Chain A}(hc:Supported P c)(he:Supported P e):Supported P (c+e):=by
  intro s hs
  have h:=Finsupp.mem_support_iff.mp hs
  rw [Finsupp.add_apply] at h
  by_cases hc0:c s=0
  · rw [hc0,zero_add] at h;exact he s (Finsupp.mem_support_iff.mpr h)
  · exact hc s (Finsupp.mem_support_iff.mpr hc0)
lemma supported_smul {P:Finset A→Prop}{c:Chain A}(hc:Supported P c)(a:F₂):Supported P (a•c):=by
  intro s hs
  exact hc s (Finsupp.support_smul hs)
lemma supported_sum {I:Type*}(U:Finset I)(F:I→Chain A){P:Finset A→Prop}
    (hF:∀ i∈U,Supported P (F i)):Supported P (∑ i∈U,F i):=by
  classical
  induction U using Finset.induction_on with
  |empty=>simp [supported_zero]
  |insert a U ha ih=>
    rw [Finset.sum_insert ha]
    exact supported_add (hF a (Finset.mem_insert_self ..)) (ih (fun i hi=>hF i (Finset.mem_insert_of_mem hi)))
lemma supported_extend {P:Finset A→Prop}{Q:Finset B→Prop}(F:Finset A→Chain B)
    {c:Chain A}(hc:Supported P c)(hF:∀ s,P s→Supported Q (F s)):
    Supported Q (extendChain F c):=by
  unfold extendChain
  rw [Finsupp.linearCombination_apply]
  exact supported_sum c.support _ (fun s hs=>supported_smul (hF s (hc s hs)) (c s))

lemma supported_boundary {P:Finset A→Prop}{c:Chain A}(hc:Supported P c)(Q:Finset A→Prop)
    (h:∀ s,P s→∀ a∈s,Q (s.erase a)):Supported Q (boundary c):=by
  exact supported_extend _ hc (fun s hs=>supported_sum s _ (fun a ha=>supported_simplex (h s hs a ha)))
lemma supported_cone {P:Finset A→Prop}{c:Chain A}(hc:Supported P c)(Q:Finset A→Prop)(a:A)
    (h:∀ s,P s→a∉s→Q (insert a s)):Supported Q (cone a c):=by
  unfold cone
  refine supported_extend (fun s=>if a∈s then 0 else simplex (insert a s)) hc ?_
  intro s hs
  dsimp only
  split_ifs with ha
  · exact supported_zero _
  · exact supported_simplex (h s hs ha)
lemma supported_relabel {P:Finset A→Prop}{c:Chain A}(hc:Supported P c)(Q:Finset B→Prop)(e:A≃B)
    (h:∀ s,P s→Q (s.map e.toEmbedding)):Supported Q (relabel e c):=
  supported_extend _ hc (fun s hs=>supported_simplex (h s hs))

lemma supported_eq_zero {P:Finset A→Prop}{c:Chain A}(hc:Supported P c)(h:∀ s,¬P s):
    c=0:=by
  ext s
  by_contra hs
  exact h s (hc s (Finsupp.mem_support_iff.mpr hs))

lemma relabel_mapDomain (e:A≃B):
    relabel e=Finsupp.lmapDomain F₂ F₂ (fun s:Finset A=>s.map e.toEmbedding):=by
  apply chainMap_ext
  intro s
  rw [relabel_simplex,Finsupp.lmapDomain_apply]
  simp [simplex,Finsupp.mapDomain_single]
lemma relabel_coeff (e:A≃B)(c:Chain A)(s:Finset A):
    relabel e c (s.map e.toEmbedding)=c s:=by
  rw [relabel_mapDomain,Finsupp.lmapDomain_apply]
  exact Finsupp.mapDomain_apply (Finset.map_injective e.toEmbedding) c s

lemma map_involution (e:A≃A)(he:∀ a,e (e a)=a)(s:Finset A):
    (s.map e.toEmbedding).map e.toEmbedding=s:=by
  rw [Finset.map_map]
  have he0:e.toEmbedding.trans e.toEmbedding=Function.Embedding.refl A:=Function.Embedding.ext he
  rw [he0,Finset.map_refl]

/-- A nonempty admissible set of signed labels cannot be fixed by
the simultaneous sign flip. -/
def Admissible {A:Type*}[DecidableEq A](e:A≃A)(s:Finset A):Prop:=
  ∀ a∈s,e a∉s
lemma admissible_mono (e:A≃A){s t:Finset A}(ht:Admissible e t)(hst:s⊆t):Admissible e s:=
  fun a ha hn=>ht a (hst ha) (hst hn)
lemma admissible_not_fixed (e:A≃A){s:Finset A}(hs:Admissible e s)(hn:s.Nonempty):
    s.map e.toEmbedding≠s:=by
  intro he
  obtain ⟨a,ha⟩:=hn
  exact hs a ha (he ▸ Finset.mem_map.mpr ⟨a,ha,rfl⟩)
lemma admissible_relabel (e:A≃A)(he:∀ a,e (e a)=a){s:Finset A}(hs:Admissible e s):
    Admissible e (s.map e.toEmbedding):=by
  intro a ha hna
  obtain ⟨u,hu,rfl⟩:=Finset.mem_map.mp ha
  obtain ⟨v,hv,hev⟩:=Finset.mem_map.mp hna
  simp only [Equiv.coe_toEmbedding,he] at hev
  have h0:v=e u:=by rw [←he v,hev]
  exact hs u hu (h0 ▸ hv)

lemma supported_degree_zero {c:Chain A}(h:Supported (fun s=>s.card=0) c):
    c=c (∅:Finset A)•simplex ∅:=by
  ext s
  by_cases he:s=∅
  · subst s;simp [simplex]
  · have h0:c s=0:=by by_contra hn;exact he (Finset.card_eq_zero.mp (h s (Finsupp.mem_support_iff.mpr hn)))
    rw [h0]
    simp [simplex,Finsupp.single_eq_of_ne (Ne.symm he)]

/-- Every invariant nonempty chain on a free set of simplex orbits is
of the form e+τe, with the same support restriction. -/
theorem invariant_chain_split [Fintype A](e:A≃A)(he:∀ a,e (e a)=a)
    {P:Finset A→Prop}{c:Chain A}
    (hc:Supported P c)(hfree:∀ s,P s→s.map e.toEmbedding≠s)(hinv:relabel e c=c):
    ∃ b:Chain A,Supported P b∧c=b+relabel e b:=by
  classical
  let idx:Finset A≃Fin (Fintype.card (Finset A)):=Fintype.equivFin _
  let K:Finset A→Prop:=fun s=>idx s < idx (s.map e.toEmbedding)
  let b:=c.filter K
  refine ⟨b,?_ ,?_⟩
  · intro s hs
    have h:=Finsupp.mem_support_iff.mp hs
    unfold b at h
    rw [Finsupp.filter_apply] at h
    split_ifs at h
    · exact hc _ (Finsupp.mem_support_iff.mpr h)
    · exact False.elim (h rfl)
  · ext s
    have hsym:c (s.map e.toEmbedding)=c s:=by
      have H:=relabel_coeff e c s
      rwa [hinv] at H
    have hb:relabel e b s=b (s.map e.toEmbedding):=by
      have H:=relabel_coeff e b (s.map e.toEmbedding)
      rwa [map_involution e he s] at H
    rw [Finsupp.add_apply,hb]
    change c s=c.filter K s+c.filter K (s.map e.toEmbedding)
    rw [Finsupp.filter_apply,Finsupp.filter_apply]
    unfold K
    rw [map_involution e he s,hsym]
    by_cases hz:s.map e.toEmbedding=s
    · have h0:c s=0:=by by_contra H;exact hfree s (hc s (Finsupp.mem_support_iff.mpr H)) hz
      simp [hz,h0]
    · rcases lt_or_gt_of_ne (fun h=>hz (idx.injective h.symm)) with H|H
      · rw [if_pos H,if_neg (not_lt_of_ge H.le),add_zero]
      · rw [if_neg (not_lt_of_ge H.le),if_pos H,zero_add]
end
end Directional.Borsuk
