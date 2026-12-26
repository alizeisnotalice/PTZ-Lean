import Directional.BoxFourier
import Directional.TorusBoundary

namespace Directional
open MeasureTheory Set Filter Complex
open scoped ENNReal Topology InnerProductSpace ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 1800000
attribute [local instance] Real.fact_zero_lt_one
local instance : IsProbabilityMeasure (volume:Measure UnitAddCircle):=⟨by simp⟩

/-- Genuine integer nonresonance, exactly the frequency condition in
the manuscript. -/
def Nonresonant {I:Type*} [Fintype I] {d:ℕ} (ξ:I→Fin d→ℝ):Prop :=
  ∀ k:I→ℤ,k≠0→∃ j:Fin d,∑ v,(k v:ℝ)*ξ v j≠0

lemma haar_circle_volume_eq : (volume:Measure UnitAddCircle)=AddCircle.haarAddCircle:=by
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  simp

theorem torusHaar_character_integral {I:Type*} [Fintype I] (k:I→ℤ):
    (∫ U,UnitAddTorus.mFourier k U ∂(torusHaar:ProbabilityMeasure (UnitAddTorus I)).toMeasure)=
      if k=0 then (1:ℂ) else 0:=by
  classical
  have H:⟪UnitAddTorus.mFourierLp 2 (0:I→ℤ),UnitAddTorus.mFourierLp 2 k⟫_ℂ=
      (if (0:I→ℤ)=k then (1:ℂ) else 0):=
    (orthonormal_iff_ite.mp (UnitAddTorus.orthonormal_mFourier (d:=I))) 0 k
  simp only [ContinuousMap.inner_toLp,←UnitAddTorus.mFourier_neg,←UnitAddTorus.mFourier_add,
    neg_zero,zero_add] at H
  unfold torusHaar
  simp only [ProbabilityMeasure.toMeasure,haar_circle_volume_eq,eq_comm] at *
  simpa only [add_zero] using H

theorem actual_phaseFourier_tendsto {I:Type*} [Fintype I] {d:ℕ}
    (a:I→ℝ) (ξ:I→Fin d→ℝ) (hξ:Nonresonant ξ) (x:ℝ) (k:I→ℤ):
    Tendsto (fun R=>∫ U,UnitAddTorus.mFourier k U ∂(phasePush a ξ x R).toMeasure)
      atTop (𝓝 (∫ U,UnitAddTorus.mFourier k U ∂(torusHaar:ProbabilityMeasure (UnitAddTorus I)).toMeasure)):=by
  classical
  rw [torusHaar_character_integral]
  simp_rw [actual_phaseFourier_average]
  by_cases h:k=0
  · subst k
    simp [osc,boxAvgOsc_zero]
  · rw [if_neg h]
    let f:Fin d→ℝ:=fun j=>2*Real.pi*∑ v,(k v:ℝ)*ξ v j
    let g:Fin d→ℂ:=fun j=>if f j=0 then 1 else 0
    have H:∀ j:Fin d,Tendsto (boxAvgOsc (f j)) atTop (𝓝 (g j)):=by
      intro j
      by_cases hj:f j=0
      · rw [show g j=1 by simp [g,hj],hj,show boxAvgOsc 0=(fun _=>1) from funext boxAvgOsc_zero]
        exact tendsto_const_nhds
      · simpa [g,hj] using actual_boxAvgOsc_tendsto hj
    have Hprod:=tendsto_finset_prod (Finset.univ:Finset (Fin d)) (fun j _=>H j)
    obtain ⟨j,hj⟩:=hξ k h
    have hfj:f j≠0:=mul_ne_zero (by positivity : 2*Real.pi≠0) hj
    have hp:∏ j,g j=0:=Finset.prod_eq_zero (Finset.mem_univ j) (by simp [g,hfj])
    rw [hp] at Hprod
    simpa [f] using Hprod.const_mul (osc (2*Real.pi*∑ v,(k v:ℝ)*a v) x)

section Approximation
variable {Ω:Type*} [TopologicalSpace Ω] [CompactSpace Ω]
  [MeasurableSpace Ω] [BorelSpace Ω]

lemma compactContinuous_integrable (μ:Measure Ω) [IsFiniteMeasure μ] (f:C(Ω,ℂ)):
    Integrable f μ:=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma probability_integral_lipschitz (μ:Measure Ω) [IsProbabilityMeasure μ] (f g:C(Ω,ℂ)):
    ‖(∫ u,f u ∂μ)-(∫ u,g u ∂μ)‖≤‖f-g‖:=by
  rw [←integral_sub (compactContinuous_integrable μ f) (compactContinuous_integrable μ g)]
  have H:=norm_integral_le_of_norm_le_const (μ:=μ) (C:=‖f-g‖)
    (ae_of_all _ fun u=>(f-g).norm_coe_le_norm u)
  simpa [measureReal_def] using H
end Approximation

theorem actual_phase_span_tendsto {I:Type*} [Fintype I] {d:ℕ}
    (a:I→ℝ) (ξ:I→Fin d→ℝ) (hξ:Nonresonant ξ) (x:ℝ)
    (g:C(UnitAddTorus I,ℂ)) (hg:g∈Submodule.span ℂ (range UnitAddTorus.mFourier)):
    Tendsto (fun R=>∫ U,g U ∂(phasePush a ξ x R).toMeasure)
      atTop (𝓝 (∫ U,g U ∂(torusHaar:ProbabilityMeasure (UnitAddTorus I)).toMeasure)):=by
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k,rfl⟩:=hf
    exact actual_phaseFourier_tendsto a ξ hξ x k
  | zero=>simp
  | add f g hf hg ihf ihg =>
    simp only [ContinuousMap.add_apply]
    simp_rw [integral_add (compactContinuous_integrable _ f) (compactContinuous_integrable _ g)]
    exact ihf.add ihg
  | smul c f hf ih =>
    simp only [ContinuousMap.smul_apply]
    simp_rw [integral_smul]
    exact ih.const_smul c

/-- Literal equidistribution of actual probability measures on the
finite product of unit circles under nonresonant phase linear map,
for the full real limiting box radius, using Stone-Weierstrass and
the exact Fourier integral. -/
theorem actual_phase_equidistribution {I:Type*} [Fintype I] {d:ℕ}
    (a:I→ℝ) (ξ:I→Fin d→ℝ) (hξ:Nonresonant ξ) (x:ℝ):
    Tendsto (phasePush a ξ x) atTop (𝓝 (torusHaar:ProbabilityMeasure (UnitAddTorus I))):=by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  intro f
  let F:=f.toContinuousMap
  change Tendsto (fun R=>∫ u,F u ∂(phasePush a ξ x R).toMeasure) atTop
    (𝓝 (∫ u,F u ∂(torusHaar:ProbabilityMeasure (UnitAddTorus I)).toMeasure))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let S:=Submodule.span ℂ (range (UnitAddTorus.mFourier (d:=I)))
  have hF:F∈closure (S:Set C(UnitAddTorus I,ℂ)):=by
    have he:S.topologicalClosure=⊤:=UnitAddTorus.span_mFourier_closure_eq_top
    have hc:F∈S.topologicalClosure:=by rw [he];trivial
    exact hc
  obtain ⟨g,hg,hfg⟩:=Metric.mem_closure_iff.mp hF (ε/3) (by positivity)
  have hgconv:=actual_phase_span_tendsto a ξ hξ x g hg
  have H:=Metric.tendsto_nhds.mp hgconv (ε/3) (by positivity)
  filter_upwards [H] with R hR
  let μ:Measure (UnitAddTorus I):=(phasePush a ξ x R).toMeasure
  let ν:Measure (UnitAddTorus I):=(torusHaar:ProbabilityMeasure (UnitAddTorus I)).toMeasure
  let IF:=∫ u,F u ∂μ
  let IG:=∫ u,g u ∂μ
  let JF:=∫ u,F u ∂ν
  let JG:=∫ u,g u ∂ν
  have h1:dist IF IG≤‖F-g‖:=by rw [dist_eq_norm];exact probability_integral_lipschitz μ F g
  have h2:dist JG JF≤‖F-g‖:=by rw [dist_comm,dist_eq_norm];exact probability_integral_lipschitz ν F g
  have h3:dist IG JG<ε/3:=hR
  have hfg':‖F-g‖<ε/3:=by simpa [dist_eq_norm] using hfg
  change dist IF JF<ε
  have hh:dist IF JF≤dist IF IG+(dist IG JG+dist JG JF):=
    (dist_triangle _ IG _).trans (add_le_add_left (dist_triangle _ JG _) _)
  linarith

theorem actual_accessible_equidistribution {d n:ℕ}
    (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ) (hξ:Nonresonant ξ) (e x:ℝ):
    Tendsto (fun R=>(phasePush a ξ x R).toMeasure.real (indexedAccessible n e x))
      atTop (𝓝 (survivalProb e x n)):=by
  have hconv:=actual_phase_equidistribution a ξ hξ x
  have hbdry:(torusHaar:ProbabilityMeasure (IndexedPhase n)).toMeasure
      (frontier (indexedAccessible n e x))=0:=indexed_accessible_null_frontier n e x
  have hraw:=ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hconv hbdry
  have hμ: (torusHaar:ProbabilityMeasure (IndexedPhase n)).toMeasure (indexedAccessible n e x)≠⊤:=
    measure_ne_top _ _
  have H: Tendsto (fun R=>(phasePush a ξ x R).toMeasure.real (indexedAccessible n e x))
      atTop (𝓝 ((indexedHaar n).real (indexedAccessible n e x))) :=
    (ENNReal.continuousAt_toReal hμ).tendsto.comp hraw
  exact (indexed_survival_probability n e x) ▸ H

end
end Directional
