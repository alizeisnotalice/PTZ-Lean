import R210.ActualSmoothParameterEnergy
namespace R210.Actual
open MeasureTheory Set Filter Complex
open scoped ENNReal Classical SchwartzMap
noncomputable section
set_option maxHeartbeats 2400000

def translateCompactSchwartz (s:𝓢(Plane,ℂ)) (h:HasCompactSupport (⇑s)) (c:Plane):𝓢(Plane,ℂ):=
  R493.actualSchwartzOfCompact (fun x=>s (x-c)) (s.smooth'.comp (contDiff_id.sub contDiff_const))
    (HasCompactSupport.intro ((h.isCompact.image (continuous_id.add continuous_const))) (fun x hx=>by
      apply Function.notMem_support.mp
      intro hS
      apply hx
      exact ⟨x-c,subset_tsupport _ hS,sub_add_cancel _ _⟩))

lemma translateCompactSchwartz_apply (s:𝓢(Plane,ℂ)) (h:HasCompactSupport (⇑s)) (c x:Plane):
    translateCompactSchwartz s h c x=s (x-c):=rfl

lemma translate_partial_iter (s:𝓢(Plane,ℂ)) (h:HasCompactSupport (⇑s)) (c:Plane) (i:Fin 2) (k:ℕ):
    ∀ x,partialIter i k (translateCompactSchwartz s h c) x=partialIter i k s (x-c):=by
  induction k with
  | zero=>intro x;rfl
  | succ k ih=>
    intro x
    unfold partialIter specPartial
    rw [SchwartzMap.pderivCLM_apply,SchwartzMap.pderivCLM_apply,show ⇑(partialIter i k (translateCompactSchwartz s h c))=(fun x=>partialIter i k s (x-c)) from funext ih]
    have H:HasFDerivAt (fun y:Plane=>partialIter i k s (y-c))
        (fderiv ℝ (⇑(partialIter i k s)) (x-c)) x:=by
      have HD:HasFDerivAt (fun y:Plane=>y-c) (ContinuousLinearMap.id ℝ Plane) x:=(hasFDerivAt_id x).sub_const c
      simpa using (partialIter i k s).differentiable.differentiableAt.hasFDerivAt.comp x HD
    rw [H.fderiv]

lemma translate_partial_energy (s:𝓢(Plane,ℂ)) (h:HasCompactSupport (⇑s)) (c:Plane) (i:Fin 2) (k l:ℕ):
    (∫ x,‖partialIter i k (translateCompactSchwartz s h c) x‖^l)=∫ x,‖partialIter i k s x‖^l:=by
  simp_rw [translate_partial_iter]
  exact integral_sub_right_eq_self (μ:=(volume:Measure Plane)) (fun x:Plane=>‖partialIter i k s x‖^l) c

/-- Kernel-combination integrability for genuine Schwartz multipliers. -/
lemma schwartz_kernel_sum_integrable {ι:Type*} [Fintype ι] (s:ι→𝓢(Plane,ℂ)) (c:ι→ℂ):
    Integrable (fun z=>∑ j,c j*(spectrumOfSchwartz (s j)).inverse z):=by
  apply integrable_finset_sum
  intro j hj
  apply Integrable.const_mul
  have H:Integrable (⇑((SchwartzMap.fourierTransformCLE ℂ (V:=Plane) (E:=ℂ)).symm (s j))) volume:=((SchwartzMap.fourierTransformCLE ℂ (V:=Plane) (E:=ℂ)).symm (s j)).integrable
  simpa [Spectrum.inverse,SchwartzMap.fourierTransformCLE_symm_apply] using H

/-- True adjacent translated normalized packet family: bounded overlap of
actual supports also bounds derivative overlap, with energies unchanged. -/
theorem translated_packet_bessel {ι:Type*} [Fintype ι] (s:ι→𝓢(Plane,ℂ))
    (hs:∀ j,HasCompactSupport (⇑(s j))) (c:ι→Plane)
    {R B:ℝ} (hB0:0≤B)
    (hO:∀ ξ,((Finset.univ.filter fun j=>ξ-c j∈tsupport (⇑(s j))).card:ℝ)≤R)
    (hB:∀ j,(∫ ξ,‖s j ξ‖^2)≤B)
    (hBD:∀ i:Fin 2,∀ j,(∫ ξ,‖partialIter i 2 (s j) ξ‖^2)≤B)
    (A:Plane≃ₗ[ℝ]Plane) (a:ι→ℂ) (ha:∑ j,‖a j‖^2≤1):
    Integrable (fun z=>∑ j,a j*(spectrumOfSchwartz (pullSchwartz A (translateCompactSchwartz (s j) (hs j) (c j)))).inverse z)∧
    (∫ x,‖∑ j,a j*(spectrumOfSchwartz (pullSchwartz A (translateCompactSchwartz (s j) (hs j) (c j)))).inverse x‖)≤
      Real.sqrt (∫ x,weightMoment x)*Real.sqrt (243*R*B):=by
  let t:=fun j=>translateCompactSchwartz (s j) (hs j) (c j)
  have hD:∀ i:Fin 2,∀ k:ℕ,∀ ξ,((Finset.univ.filter fun j=>partialIter i k (t j) ξ≠0).card:ℝ)≤R:=by
    intro i k ξ
    refine (Nat.cast_le.mpr (Finset.card_le_card ?_)).trans (hO ξ)
    intro j hj
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have H:partialIter i k (t j) ξ≠0:=(Finset.mem_filter.mp hj).2
    rw [translate_partial_iter] at H
    exact partialIter_support _ _ _ (subset_tsupport _ H)
  have hO':∀ ξ,((Finset.univ.filter fun j=>t j ξ≠0).card:ℝ)≤R:=hD 0 0
  have hB':∀ j,(∫ ξ,‖t j ξ‖^2)≤B:=fun j=>by
    change (∫ ξ,‖partialIter 0 0 (t j) ξ‖^2)≤B
    rw [translate_partial_energy]
    exact hB j
  have hBD':∀ i:Fin 2,∀ j,(∫ ξ,‖partialIter i 2 (t j) ξ‖^2)≤B:=fun i j=>by
    rw [translate_partial_energy];exact hBD i j
  refine ⟨schwartz_kernel_sum_integrable (fun j=>pullSchwartz A (t j)) a,?_⟩
  change (∫ x,‖∑ j,a j*(spectrumOfSchwartz (pullSchwartz A (t j))).inverse x‖)≤_
  rw [actual_linear_kernel_L1]
  exact actual_kernel_bessel t hB0 hO' (fun i=>hD i 2) hB' hBD' a ha

end
end R210.Actual
