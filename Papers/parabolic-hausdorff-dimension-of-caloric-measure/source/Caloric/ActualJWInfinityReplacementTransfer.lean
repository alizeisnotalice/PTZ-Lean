import Caloric.ActualJWWeakMeasureOrder

/-! Direct physical finite-pole Main-Lemma comparison transfer at
infinity. Both old and new compacts contain actual interior balls
possibly at different anchors, and common surviving compact is
disjoint from both selected parts. No premise of convergence or
probability/actual support; those have been proved independently. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Complex
set_option maxHeartbeats 1500000

theorem jw_far_poles_outside {K:Set ℂ}(hK:IsCompact K):
    ∀ᶠj:ℕ in atTop,(j:ℂ)∉K:=by
  obtain ⟨R,hR,hKbound⟩:=hK.isBounded.exists_pos_norm_lt
  obtain ⟨j0,hj0⟩:=exists_nat_gt R
  filter_upwards [eventually_ge_atTop j0] with j hj hKMem
  have h:=hKbound (j:ℂ) hKMem
  rw [Complex.norm_natCast] at h
  have hj':(j0:ℝ)≤j:=by exact_mod_cast hj
  linarith

theorem jwInfinity_replacement_compare {A B G:Set ℂ}
    (hA:IsCompact A)(hB:IsCompact B)(hG:IsCompact G)
    (hAG:Disjoint A G)(hBG:Disjoint B G)
    {a b:ℂ}{r s:ℝ}(hr:0<r)(hs:0<s)
    (hInnerA:ball a r⊆A∪G)(hInnerB:ball b s⊆B∪G)
    (R:ℝ)(c:ℝ)
    (hLocal:∀z:ℂ,R<‖z‖→z∉A∪G→z∉B∪G→
      (jwComplexExit (A∪G)ᶜ z).restrict G≤(jwComplexExit (B∪G)ᶜ z).restrict G∧
      c*(jwComplexExit (A∪G)ᶜ z).real A≤(jwComplexExit (B∪G)ᶜ z).real B):
    (jwInfinityLawAt (A∪G) a).restrict G≤(jwInfinityLawAt (B∪G) b).restrict G∧
      c*(jwInfinityLawAt (A∪G) a).real A≤(jwInfinityLawAt (B∪G) b).real B:=by
  let K:=A∪G
  let L:=B∪G
  let μ(j:ℕ):Measure ℂ:=jwComplexExit Kᶜ (j:ℂ)
  let ν(j:ℕ):Measure ℂ:=jwComplexExit Lᶜ (j:ℂ)
  let μLim:=jwInfinityLawAt K a
  let νLim:=jwInfinityLawAt L b
  have hK:IsCompact K:=hA.union hG
  have hL:IsCompact L:=hB.union hG
  have hμFin(j:ℕ):IsFiniteMeasure (μ j):=by
    unfold μ jwComplexExit harmonicMeasure
    infer_instance
  have hνFin(j:ℕ):IsFiniteMeasure (ν j):=by
    unfold ν jwComplexExit harmonicMeasure
    infer_instance
  letI:=jwInfinityLawAt_probability hK hr hInnerA
  letI:=jwInfinityLawAt_probability hL hs hInnerB
  have hμW:∀f:ℂ→ᵇℝ,Tendsto (fun j=>∫w,f w∂μ j) atTop (𝓝 (∫w,f w∂μLim)):=by
    intro f
    apply jwInfinityLawAt_far_test_tendsto hK hr hInnerA (fun j:ℕ=>(j:ℂ)) ?_ f
    simpa using (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hνW:∀f:ℂ→ᵇℝ,Tendsto (fun j=>∫w,f w∂ν j) atTop (𝓝 (∫w,f w∂νLim)):=by
    intro f
    apply jwInfinityLawAt_far_test_tendsto hL hs hInnerB (fun j:ℕ=>(j:ℂ)) ?_ f
    simpa using (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hμSupp:∀ᶠj in atTop,μ j Kᶜ=0:=
    (jw_far_poles_outside hK).mono fun j hj=>jwComplexExit_exterior_supported hK.isClosed hj
  have hνSupp:∀ᶠj in atTop,ν j Lᶜ=0:=
    (jw_far_poles_outside hL).mono fun j hj=>jwComplexExit_exterior_supported hL.isClosed hj
  have hμLim:μLim Kᶜ=0:=jwInfinityLawAt_supported hK a
  have hνLim:νLim Lᶜ=0:=jwInfinityLawAt_supported hL b
  obtain ⟨j0,hj0⟩:=exists_nat_gt R
  have hComp:∀ᶠj in atTop,(μ j).restrict G≤(ν j).restrict G∧c*(μ j).real A≤(ν j).real B:=by
    filter_upwards [jw_far_poles_outside hK,jw_far_poles_outside hL,eventually_ge_atTop j0] with j hKj hLj hj
    apply hLocal (j:ℂ) _ hKj hLj
    rw [Complex.norm_natCast]
    exact hj0.trans_le (by exact_mod_cast hj)
  exact ⟨jw_weak_restricted_measure_order hA.isClosed hB.isClosed hG.isClosed hAG hBG
      μ ν μLim νLim hμFin hνFin hμSupp hνSupp hμLim hνLim hμW hνW
      (hComp.mono fun _ h=>h.1),
    jw_weak_selected_mass_order hA.isClosed hB.isClosed hG.isClosed hAG hBG
      μ ν μLim νLim hμSupp hνSupp hμLim hνLim hμW hνW c
      (hComp.mono fun _ h=>h.2)⟩

end Caloric.Actual
