import Directional.BorsukSubdivision
import Directional.Countability
namespace Directional.Borsuk
open Finset
open scoped BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000
variable {A:Type*}[DecidableEq A] {d:ℕ}

def barycenter (x:A→EVec d)(s:Finset A):EVec d:=(s.card:ℝ)⁻¹ • ∑ a∈s,x a
lemma barycenter_norm (x:A→EVec d)(s:Finset A){C:ℝ}(hC:0≤C)(h:∀ a∈s,‖x a‖≤C):
    ‖barycenter x s‖≤C:=by
  by_cases hs:s=∅
  · simp [hs,barycenter,hC]
  · have hc:0<(s.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
    rw [barycenter,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hc.le)]
    calc
      _≤(s.card:ℝ)⁻¹*∑ a∈s,‖x a‖:=mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _≤(s.card:ℝ)⁻¹*∑ a∈s,C:=mul_le_mul_of_nonneg_left (Finset.sum_le_sum h) (by positivity)
      _=C:=by simp [Finset.sum_const,nsmul_eq_mul,←mul_assoc,hc.ne']
lemma barycenter_inner (x:A→EVec d)(s:Finset A)(hs:s.Nonempty)(v:EVec d)
    (h:∀ a∈s,⟪v,x a⟫_ℝ=1):⟪v,barycenter x s⟫_ℝ=1:=by
  have hc:0<(s.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr hs
  rw [barycenter,inner_smul_right,inner_sum,Finset.sum_congr rfl h]
  simp [Finset.sum_const,nsmul_eq_mul,hc.ne']
lemma barycenter_sub (x:A→EVec d)(s:Finset A)(hs:s.Nonempty)(y:EVec d):
    barycenter x s-y=barycenter (fun a=>x a-y) s:=by
  have hc:0<(s.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr hs
  rw [barycenter,barycenter,Finset.sum_sub_distrib,Finset.sum_const,smul_sub,←Nat.cast_smul_eq_nsmul ℝ,
    smul_smul,inv_mul_cancel₀ hc.ne',one_smul]
lemma barycenter_anti (x:A→EVec d)(e:A≃A)(hx:∀a,x (e a)= -x a)(s:Finset A):
    barycenter x (faceEquiv e s)= -barycenter x s:=by
  rw [faceEquiv_apply,barycenter,barycenter,Finset.card_map,Finset.sum_map]
  simp only [Equiv.coe_toEmbedding,hx,Finset.sum_neg_distrib,smul_neg]

/-- Nested barycentres in a parent of at most d vertices contract the mesh
by exactly the usual factor 1−1/d. -/
theorem barycenter_nested_dist (x:A→EVec d) {s p q:Finset A}{δ:ℝ}
    (hd:0<d)(hδ:0≤δ)(hs:s.card≤d)(hp:p.Nonempty)(hpq:p⊆q)(hqs:q⊆s)
    (hDist:∀ a∈s,∀ b∈s,‖x a-x b‖≤δ):
    ‖barycenter x q-barycenter x p‖≤(1-(d:ℝ)⁻¹)*δ:=by
  have hq:q.Nonempty:=hp.mono hpq
  have hpc:0<(p.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr hp
  have hqc:0<(q.card:ℝ):=by exact_mod_cast Finset.card_pos.mpr hq
  have hdR:0<(d:ℝ):=by exact_mod_cast hd
  have hPoint:∀ a∈q,‖x a-barycenter x p‖≤δ:=by
    intro a ha
    rw [←norm_neg,neg_sub,barycenter_sub x p hp (x a)]
    exact barycenter_norm _ _ hδ (fun b hb=>hDist b (hqs (hpq hb)) a (hqs ha))
  have hSum:∑ a∈p,(x a-barycenter x p)=0:=by
    rw [←show (p.card:ℝ)•barycenter (fun a=>x a-barycenter x p) p=∑ a∈p,(x a-barycenter x p) from
      by rw [barycenter,smul_smul,mul_inv_cancel₀ hpc.ne',one_smul]]
    rw [←barycenter_sub x p hp,sub_self,smul_zero]
  rw [barycenter_sub x q hq,barycenter,←Finset.sum_sdiff hpq,hSum,add_zero,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity:(0:ℝ)≤(q.card:ℝ)⁻¹)]
  have hRatio:(q.card:ℝ)⁻¹*((q\p).card:ℝ)≤1-(d:ℝ)⁻¹:=by
    have hc:((q\p).card:ℝ)≤(q.card:ℝ)-1:=by
      rw [Finset.card_sdiff hpq,Nat.cast_sub (Finset.card_le_card hpq)]
      exact sub_le_sub_left (by exact_mod_cast Finset.card_pos.mpr hp) _
    have hqd:(q.card:ℝ)≤(d:ℝ):=by exact_mod_cast (Finset.card_le_card hqs).trans hs
    calc
      _≤(q.card:ℝ)⁻¹*((q.card:ℝ)-1):=mul_le_mul_of_nonneg_left hc (by positivity)
      _=1-(q.card:ℝ)⁻¹:=by rw [mul_sub,inv_mul_cancel₀ hqc.ne',mul_one]
      _≤1-(d:ℝ)⁻¹:=sub_le_sub_left ((inv_le_inv₀ hdR hqc).mpr hqd) _
  calc
    _≤(q.card:ℝ)⁻¹*(∑ a∈q\p,‖x a-barycenter x p‖):=mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _≤(q.card:ℝ)⁻¹*(∑ a∈q\p,δ):=mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a ha=>hPoint a (Finset.mem_sdiff.mp ha).1)) (by positivity)
    _=((q.card:ℝ)⁻¹*((q\p).card:ℝ))*δ:=by simp [Finset.sum_const,nsmul_eq_mul,mul_assoc]
    _≤_:=mul_le_mul_of_nonneg_right hRatio hδ

/-- A flat simplex on the cross-polytope boundary: a common supporting
normal certifies the uniform positive distance from the origin. -/
def FaceGeom (x:A→EVec d)(δ:ℝ)(s:Finset A):Prop:=
  s.card≤d ∧ (∃ v:EVec d,‖v‖≤d ∧ (∀ a∈s,‖x a‖≤1 ∧ ⟪v,x a⟫_ℝ=1)) ∧
    (∀ a∈s,∀ b∈s,‖x a-x b‖≤δ)

theorem faceGeom_subdiv (x:A→EVec d){δ:ℝ}{s:Finset A}{T:Finset (Finset A)}
    (hd:0<d)(hδ:0≤δ)(hS:FaceGeom x δ s)(hT:FlagIn s T):
    FaceGeom (barycenter x) ((1-(d:ℝ)⁻¹)*δ) T:=by
  obtain ⟨hc,⟨v,hv,hx⟩,hDist⟩:=hS
  refine ⟨hT.1.trans_le hc,⟨v,hv,?_⟩,?_⟩
  · intro p hp
    have h:=hT.2.1 p hp
    exact ⟨barycenter_norm x p zero_le_one (fun a ha=>(hx a (h.2 ha)).1),
      barycenter_inner x p h.1 v (fun a ha=>(hx a (h.2 ha)).2)⟩
  · intro p hp q hq
    rcases hT.2.2 p hp q hq with h|h
    · rw [←norm_neg,neg_sub]
      exact barycenter_nested_dist x hd hδ hc (hT.2.1 p hp).1 h (hT.2.1 q hq).2 hDist
    · exact barycenter_nested_dist x hd hδ hc (hT.2.1 q hq).1 h (hT.2.1 p hp).2 hDist
end
end Directional.Borsuk
