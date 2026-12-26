import Directional.ActualTheoremA
import Mathlib.Analysis.InnerProductSpace.Dual
namespace Directional
open Set Metric
open scoped ENNReal InnerProductSpace BigOperators Topology
noncomputable section
set_option maxHeartbeats 2000000
variable {d:ℕ}

/-- True finite-dimensional Riesz representative of an arbitrary real form. -/
def formNormal (H:Form (EVec d)):EVec d:=(InnerProductSpace.toDual ℝ (EVec d)).symm H.toContinuousLinearMap
lemma formNormal_eval (H:Form (EVec d))(u:EVec d):⟪formNormal H,u⟫_ℝ=H u:=InnerProductSpace.toDual_symm_apply
lemma formNormal_injective : Function.Injective (formNormal (d:=d)):=by
  intro H L h
  ext u
  rw [←formNormal_eval H,←formNormal_eval L,h]
lemma formNormal_ne_zero {H:Form (EVec d)}(h:H≠0):formNormal H≠0:=by
  intro he
  apply h
  ext u
  rw [←formNormal_eval,he,inner_zero_left]
  rfl

def positiveCone (S:Set (EVec d)):Set (EVec d):={x|∃u∈S,∃t:ℝ,0<t∧x=t•u}
def unitSection (ν:EVec d):Set (EVec d):={x|⟪ν,x⟫_ℝ=1}
def sectionObservation (e X₀:EVec d)(U:Set (EVec d)):Set ℝ:=(fun x=>⟪e,x-X₀⟫_ℝ) '' U

/-- Literal section-coordinate identity on an actual positive cone. -/
theorem actual_section_coordinate (S:Set (EVec d))(ν e X₀:EVec d)
    (U:Set (EVec d))(hU:U⊆positiveCone S∩unitSection ν):
    sectionObservation e X₀ U⊆quotientValues S
      ((innerSL ℝ e).toLinearMap-⟪e,X₀⟫_ℝ•(innerSL ℝ ν).toLinearMap)
      (innerSL ℝ ν).toLinearMap:=by
  intro y hy
  obtain ⟨x,hx,rfl⟩:=hy
  obtain ⟨u,hu,t,ht,rfl⟩:=(hU hx).1
  have hN:⟪ν,t•u⟫_ℝ=1:=(hU hx).2
  rw [real_inner_smul_right] at hN
  have hDen:⟪ν,u⟫_ℝ≠0:=by intro he;rw [he,mul_zero] at hN;norm_num at hN
  refine ⟨u,hu,hDen,?_⟩
  change ⟪e,t•u-X₀⟫_ℝ = (⟪e,u⟫_ℝ - ⟪e,X₀⟫_ℝ * ⟪ν,u⟫_ℝ) / ⟪ν,u⟫_ℝ
  rw [inner_sub_right,real_inner_smul_right]
  apply (eq_div_iff hDen).mpr
  calc
    _ = ⟪e,u⟫_ℝ * (t * ⟪ν,u⟫_ℝ) - ⟪e,X₀⟫_ℝ * ⟪ν,u⟫_ℝ:=by ring
    _=_:=by rw [hN,mul_one]

lemma sectionObservation_bounded (e X₀:EVec d)(U:Set (EVec d))(hU:IsCompact (closure U)):
    BoundedReal (sectionObservation e X₀ U):=by
  by_cases hn:U.Nonempty
  · have hc:Continuous (fun x:EVec d=>|⟪e,x-X₀⟫_ℝ|):=(continuous_const.inner (continuous_id.sub continuous_const)).abs
    obtain ⟨x,hx,hMax⟩:=hU.exists_isMaxOn (hn.mono subset_closure) hc.continuousOn
    refine ⟨|⟪e,x-X₀⟫_ℝ|,?_⟩
    rintro y ⟨u,hu,rfl⟩
    exact hMax (subset_closure hu)
  · rw [Set.not_nonempty_iff_eq_empty.mp hn,sectionObservation,image_empty]
    exact ⟨0,fun _ h=>False.elim (not_mem_empty _ h)⟩

/-- Orthogonal decomposition of two arbitrary real forms, giving the
literal affine slope formula in the source. -/
theorem actual_form_orth_decomposition (H L:Form (EVec d))(hH:H≠0):
    (∃ A:ℝ,∀u,H u≠0→L u/H u=A) ∨
    ∃ (ν e:EVec d)(A B:ℝ),‖ν‖=1 ∧ ‖e‖=1 ∧ ⟪ν,e⟫_ℝ=0 ∧ 0<B ∧
      (∀u,H u=‖formNormal H‖*⟪ν,u⟫_ℝ) ∧
      (∀u,H u≠0→L u/H u=A+B*(⟪e,u⟫_ℝ/⟪ν,u⟫_ℝ)):=by
  let h:=formNormal H
  let ν:=‖h‖⁻¹•h
  have hn:0<‖h‖:=norm_pos_iff.mpr (formNormal_ne_zero hH)
  have hν:‖ν‖=1:=norm_smul_inv_norm (formNormal_ne_zero hH)
  have hHnorm:∀u,H u=‖h‖*⟪ν,u⟫_ℝ:=by
    intro u
    rw [←formNormal_eval H]
    change ⟪h,u⟫_ℝ=‖h‖*⟪‖h‖⁻¹•h,u⟫_ℝ
    rw [real_inner_smul_left,←mul_assoc,mul_inv_cancel₀ hn.ne',one_mul]
  let l:=formNormal L
  let α:=⟪ν,l⟫_ℝ
  let w:=l-α•ν
  have hW:⟪ν,w⟫_ℝ=0:=by
    rw [show w=l-α•ν from rfl,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hν]
    simp [α]
  by_cases hz:w=0
  · refine Or.inl ⟨α/‖h‖,?_⟩
    intro u hu
    have hL:l=α•ν:=sub_eq_zero.mp hz
    rw [←formNormal_eval L,show formNormal L=l from rfl,hL,real_inner_smul_left,hHnorm]
    have hD:⟪ν,u⟫_ℝ≠0:=by intro he;exact hu (by rw [hHnorm,he,mul_zero])
    generalize hnorm : ‖h‖ = A at hn ⊢
    generalize hinner : ⟪ν,u⟫_ℝ = B at hD ⊢
    field_simp <;> ring
  · let e:=‖w‖⁻¹•w
    have hw:0<‖w‖:=norm_pos_iff.mpr hz
    have he:‖e‖=1:=norm_smul_inv_norm hz
    have hO:⟪ν,e⟫_ℝ=0:=by
      change ⟪ν,‖w‖⁻¹ • w⟫_ℝ = 0
      rw [real_inner_smul_right,hW,mul_zero]
    refine Or.inr ⟨ν,e,α/‖h‖,‖w‖/‖h‖,hν,he,hO,div_pos hw hn,hHnorm,?_⟩
    intro u hu
    have hD:⟪ν,u⟫_ℝ≠0:=by intro he;exact hu (by rw [hHnorm,he,mul_zero])
    have hL:l=α•ν+w:=by dsimp [w];abel
    have hwE:w=‖w‖•e:=by dsimp [e];rw [smul_smul,mul_inv_cancel₀ hw.ne',one_smul]
    have hLin : ⟪w,u⟫_ℝ = ‖w‖ * ⟪e,u⟫_ℝ := calc
      _ = ⟪‖w‖ • e,u⟫_ℝ := congrArg (fun v : EVec d => ⟪v,u⟫_ℝ) hwE
      _ = _ := real_inner_smul_left .. 
    rw [←formNormal_eval L,show formNormal L=l from rfl,hL,inner_add_left,
      real_inner_smul_left,hLin,hHnorm]
    generalize hnorm : ‖h‖ = A at hn ⊢
    generalize hinner : ⟪ν,u⟫_ℝ = B at hD ⊢
    field_simp <;> ring
end
end Directional
