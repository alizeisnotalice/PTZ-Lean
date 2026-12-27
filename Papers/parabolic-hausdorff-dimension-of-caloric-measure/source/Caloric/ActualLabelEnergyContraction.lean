import Caloric.ActualRenewalAggregateCorrection
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-! Positive finite domination and exact clock×time×label energy:
all output dimensions and finite groups may be pooled before
applying Minkowski. A global dominating positive sum implies
conditional absolute continuity and genuine canonical next-stage
input energy. This is a receiver for the exact physical transfer
budget, not an assumed Proposition2 or a theorem about a model.
Source-only until checked. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 950000

variable {X I:Type*}[MeasurableSpace X]

def actualPositiveEnergy (ν:Measure X)(q:ℝ)(f:X→ℝ≥0∞):ℝ≥0∞:=
  ∫⁻x,(f x)^q∂ν

def actualPositiveNorm (ν:Measure X)(q:ℝ)(f:X→ℝ≥0∞):ℝ≥0∞:=
  (actualPositiveEnergy ν q f)^(1/q:ℝ)

theorem actualPositiveNorm_add (ν:Measure X){q:ℝ}(hq:1≤q)
    {f g:X→ℝ≥0∞}(hf:Measurable f)(hg:Measurable g):
    actualPositiveNorm ν q (f+g)≤actualPositiveNorm ν q f+actualPositiveNorm ν q g:=
  ENNReal.lintegral_Lp_add_le hf.aemeasurable hg.aemeasurable hq

theorem actualPositiveNorm_finset_sum (ν:Measure X){q:ℝ}(hq:1≤q)
    (s:Finset I)(g:I→X→ℝ≥0∞)(hg:∀i,Measurable (g i)):
    actualPositiveNorm ν q (∑i∈s,g i)≤∑i∈s,actualPositiveNorm ν q (g i):=by
  classical
  have hq0:0<q:=lt_of_lt_of_le zero_lt_one hq
  induction s using Finset.induction_on with
  | empty =>
      simp [actualPositiveNorm,actualPositiveEnergy,ENNReal.zero_rpow_of_pos hq0,
        ENNReal.zero_rpow_of_pos (one_div_pos.mpr hq0),hq0]
  | insert i s hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi]
      have hMeas:Measurable (∑j∈s,g j):=by
        simpa only [←Finset.sum_apply] using
          (Finset.measurable_sum s (fun j _=>hg j))
      have hA:=actualPositiveNorm_add ν hq (hg i) hMeas
      exact hA.trans (add_le_add (le_refl _) ih)

/-- A true dominated measure has an actual density, bounded by
the dominating density; valid for infinite energy also. -/
theorem actualPositiveNorm_of_domination (ν P:Measure X)[SigmaFinite ν][SigmaFinite P]
    (g:X→ℝ≥0∞)(hg:Measurable g)(hDom:P≤ν.withDensity g){q:ℝ}(hq:0<q):
    ∃f:X→ℝ≥0∞,Measurable f∧P=ν.withDensity f∧
      actualPositiveNorm ν q f≤actualPositiveNorm ν q g:=by
  let f:=P.rnDeriv ν
  have hf:Measurable f:=Measure.measurable_rnDeriv _ _
  have hAC:P≪ν:=hDom.absolutelyContinuous.trans (withDensity_absolutelyContinuous ν g)
  have hEq:P=ν.withDensity f:=(Measure.withDensity_rnDeriv_eq _ _ hAC).symm
  have hLe:f≤ᵐ[ν]g:=by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hf
    intro S hS _
    have h:=Measure.le_iff'.mp hDom S
    rw [hEq,withDensity_apply _ hS,withDensity_apply _ hS] at h
    exact h
  refine ⟨f,hf,hEq,?_⟩
  apply ENNReal.rpow_le_rpow _ (one_div_nonneg.mpr hq.le)
  exact lintegral_mono_ae (hLe.mono (fun x hx=>ENNReal.rpow_le_rpow hx hq.le))

theorem actual_finite_sum_density [Fintype I] (ν:Measure X)
    (g:I→X→ℝ≥0∞)(hg:∀i,Measurable (g i)):
    Measure.sum (fun i=>ν.withDensity (g i))=ν.withDensity (∑i,g i):=by
  classical
  rw [←withDensity_tsum hg,tsum_fintype]

theorem actualPositiveNorm_finite_domination [Fintype I] (ν P:Measure X)
    [SigmaFinite ν][SigmaFinite P](g:I→X→ℝ≥0∞)(hg:∀i,Measurable (g i))
    (hDom:P≤Measure.sum (fun i=>ν.withDensity (g i))){q:ℝ}(hq:1≤q):
    ∃f:X→ℝ≥0∞,Measurable f∧P=ν.withDensity f∧
      actualPositiveNorm ν q f≤∑i,actualPositiveNorm ν q (g i):=by
  classical
  rw [actual_finite_sum_density ν g hg] at hDom
  have hMeas:Measurable (∑i,g i):=by
    simpa only [←Finset.sum_apply] using
      (Finset.measurable_sum Finset.univ (fun j _=>hg j))
  obtain ⟨f,hf,hEq,hN⟩:=actualPositiveNorm_of_domination ν P (∑i,g i)
    hMeas hDom (lt_of_lt_of_le zero_lt_one hq)
  exact ⟨f,hf,hEq,hN.trans (actualPositiveNorm_finset_sum ν hq Finset.univ g hg)⟩

theorem actualPositiveEnergy_contract {P E c:ℝ≥0∞}{q:ℝ}
    (hq:1≤q)(hc:c≤1)(h:P^(1/q:ℝ)≤c*E^(1/q:ℝ)):P≤c*E:=by
  have hq0:0<q:=lt_of_lt_of_le zero_lt_one hq
  have he:1/q*q=1:=by field_simp
  have h' := ENNReal.rpow_le_rpow h hq0.le
  rw [←ENNReal.rpow_mul,he,ENNReal.rpow_one,ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
    ←ENNReal.rpow_mul,he,ENNReal.rpow_one] at h'
  exact h'.trans (mul_le_mul_left (ENNReal.rpow_le_self_of_le_one hc hq) _)

variable {W E:Type*}[MeasurableSpace W][MeasurableSpace E][Countable E][MeasurableSingletonClass E]

theorem actualGroupTimeEnergy_global_eq (μ:Measure W)(κ:Kernel W (ℝ×E))
    [IsFiniteKernel κ](q:ℝ):
    (∫⁻w,actualGroupTimeEnergy κ w q∂μ)=
      actualPositiveEnergy (μ.prod ((volume:Measure ℝ).prod (Measure.count:Measure E)))
        q (actualLabelTimeDensity κ):=
  (lintegral_prod _ ((actualLabelTimeDensity_measurable κ).pow_const q).aemeasurable).symm

/-- Domination by actual finite positive outputs with a common
norm budget yields precisely the conditional time AC and the
next-stage clock×time×group q-energy contraction. No assumed
existence of conditional time densities is needed at the output. -/
theorem actualLabelEnergy_contraction_of_dominating_outputs [Fintype I]
    (μ:Measure W)[IsFiniteMeasure μ](κ:Kernel W (ℝ×E))[IsFiniteKernel κ]
    [MeasurableSpace.CountableOrCountablyGenerated W (ℝ×E)]
    {q:ℝ}(hq:1≤q){c Eprev:ℝ≥0∞}(hc:c≤1)
    (g:I→W×(ℝ×E)→ℝ≥0∞)(hg:∀i,Measurable (g i))
    (hDom:μ⊗ₘκ≤Measure.sum (fun i=>
      (μ.prod ((volume:Measure ℝ).prod (Measure.count:Measure E))).withDensity (g i)))
    (hN:(∑i,actualPositiveNorm
      (μ.prod ((volume:Measure ℝ).prod (Measure.count:Measure E))) q (g i))≤c*Eprev^(1/q:ℝ)):
    (∀ᵐw∂μ,κ.fst w≪(volume:Measure ℝ))∧
      (∫⁻w,actualGroupTimeEnergy κ w q∂μ)≤c*Eprev:=by
  let ν:=μ.prod ((volume:Measure ℝ).prod (Measure.count:Measure E))
  obtain ⟨f,hf,hEq,hNorm⟩:=actualPositiveNorm_finite_domination ν (μ⊗ₘκ) g hg hDom hq
  have hUnique:=actualLabeledHit_density_unique μ κ f hf hEq
  refine ⟨hUnique.1,?_⟩
  have hEnergy:actualPositiveEnergy ν q (actualLabelTimeDensity κ)=actualPositiveEnergy ν q f:=
    lintegral_congr_ae (hUnique.2.mono (fun z hz=>congrArg (fun a:ℝ≥0∞=>a^q) hz))
  rw [actualGroupTimeEnergy_global_eq, hEnergy]
  exact actualPositiveEnergy_contract hq hc (hNorm.trans hN)

end Caloric.Actual
