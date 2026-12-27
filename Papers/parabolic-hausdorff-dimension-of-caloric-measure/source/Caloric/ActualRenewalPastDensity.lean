import Caloric.ActualRenewalFiltration
import Mathlib.MeasureTheory.Covering.OneDim
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.Probability.Kernel.MeasurableLIntegral
import Mathlib.Probability.Kernel.Composition.MapComap
import Mathlib.Analysis.SpecificLimits.Basic

/-! Left difference-quotient density choice, exactly as the paper's
paragraph after Lemma9. This module proves Borel choice and natural
past observability of a genuine finite hit-time kernel's RN density;
the condition that the CDF at each deterministic time depends only
on past is verified separately from actual stopped contact events.
For spatial rational half-lines this receiver applies to each
restricted kernel. Source-only until compilation. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function IsUnifLocDoublingMeasure
set_option maxHeartbeats 700000

def renewalDensityLeft (n:ℕ)(t:ℝ):ℝ:=t-1/((n:ℝ)+1)

def renewalDensityInterval (n:ℕ)(t:ℝ):Set ℝ:=Ioc (renewalDensityLeft n t) t

def renewalDensityRatio (ν:Measure ℝ)(n:ℕ)(t:ℝ):ℝ≥0∞:=
  ν (renewalDensityInterval n t)/volume (renewalDensityInterval n t)

def renewalLeftDensity (ν:Measure ℝ)(t:ℝ):ℝ≥0∞:=
  limsup (fun n:ℕ=>renewalDensityRatio ν n t) atTop

theorem renewalDensityLeft_lt (n:ℕ)(t:ℝ):renewalDensityLeft n t<t:=by
  unfold renewalDensityLeft
  exact sub_lt_self _ (by positivity)

theorem renewalDensityLeft_tendsto (t:ℝ):
    Tendsto (fun n:ℕ=>renewalDensityLeft n t) atTop (𝓝[<] t):=by
  apply tendsto_nhdsWithin_iff.2
  refine ⟨?_ ,?_⟩
  · have H: Tendsto (fun n:ℕ=>t-1/((n:ℝ)+1)) atTop (𝓝 (t-0)):=
      tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
    simpa [renewalDensityLeft] using H
  · exact Eventually.of_forall fun n=>renewalDensityLeft_lt n t

/-- Left intervals are a genuine Vitali differentiation family, and
the strict choice (a,b] gives the same ratio as [a,b] for an actual
absolutely continuous measure. -/
theorem renewalDensityRatio_tendsto_rnDeriv (ν:Measure ℝ)[IsFiniteMeasure ν]
    (hν:ν≪(volume:Measure ℝ)):
    ∀ᵐt∂(volume:Measure ℝ),Tendsto (fun n:ℕ=>renewalDensityRatio ν n t) atTop
      (𝓝 (ν.rnDeriv volume t)):=by
  filter_upwards [(vitaliFamily (volume:Measure ℝ) 1).ae_tendsto_rnDeriv ν] with t ht
  have H:=ht.comp ((Real.tendsto_Icc_vitaliFamily_left t).comp (renewalDensityLeft_tendsto t))
  refine H.congr' (Eventually.of_forall fun n=>?_)
  let a:=renewalDensityLeft n t
  have ha:a<t:=renewalDensityLeft_lt n t
  have he:Icc a t=({a}:Set ℝ)∪Ioc a t:=by
    ext x
    simp only [mem_Icc,mem_union,mem_singleton_iff,mem_Ioc]
    constructor
    · intro hx;rcases lt_or_eq_of_le hx.1 with h|h
      · exact Or.inr ⟨h,hx.2⟩
      · exact Or.inl h.symm
    · rintro (rfl|hx)
      · exact ⟨le_rfl,ha.le⟩
      · exact ⟨hx.1.le,hx.2⟩
  have hd:Disjoint ({a}:Set ℝ) (Ioc a t):=by
    rw [Set.disjoint_left]
    intro x hx hx'
    rw [Set.mem_singleton_iff.mp hx] at hx'
    exact lt_irrefl _ hx'.1
  have hν0:ν ({a}:Set ℝ)=0:=hν (by simp)
  have hn:ν (Icc a t)=ν (Ioc a t):=by rw [he,measure_union hd measurableSet_Ioc,hν0,zero_add]
  change ν (Icc a t)/volume (Icc a t)=ν (Ioc a t)/volume (Ioc a t)
  rw [hn,Real.volume_Icc,Real.volume_Ioc]

theorem renewalLeftDensity_ae_rnDeriv (ν:Measure ℝ)[IsFiniteMeasure ν]
    (hν:ν≪(volume:Measure ℝ)):
    renewalLeftDensity ν=ᵐ[volume] ν.rnDeriv volume:=by
  filter_upwards [renewalDensityRatio_tendsto_rnDeriv ν hν] with t ht
  exact ht.limsup_eq

/-- Literal jointly measurable CDF of a true s-finite time kernel. -/
theorem renewalKernel_cdf_measurable {W:Type*}[MeasurableSpace W]
    (κ:Kernel W ℝ)[IsSFiniteKernel κ]:
    Measurable (fun v:W×ℝ=>κ v.1 (Iic v.2)):=by
  let K:=κ.comap Prod.fst (measurable_fst:Measurable (Prod.fst:W×ℝ→ W))
  let S:Set ((W×ℝ)×ℝ):={p|p.2 ≤ p.1.2}
  have hS:MeasurableSet S:=measurableSet_le measurable_snd measurable_fst.snd
  have H:=Kernel.measurable_kernel_prodMk_left (κ:=K) hS
  exact H

theorem renewalKernel_leftRatio_measurable {W:Type*}[MeasurableSpace W]
    (κ:Kernel W ℝ)[IsSFiniteKernel κ](n:ℕ):
    Measurable (fun v:W×ℝ=>renewalDensityRatio (κ v.1) n v.2):=by
  let K:=κ.comap Prod.fst (measurable_fst:Measurable (Prod.fst:W×ℝ→ W))
  let S:Set ((W×ℝ)×ℝ):={p|renewalDensityLeft n p.1.2<p.2∧p.2 ≤ p.1.2}
  have hl:Measurable (fun p:(W×ℝ)×ℝ=>renewalDensityLeft n p.1.2):=by
    unfold renewalDensityLeft;fun_prop
  have hS:MeasurableSet S:=(measurableSet_lt hl measurable_snd).inter
    (measurableSet_le measurable_snd measurable_fst.snd)
  have H:Measurable (fun v:W×ℝ=>κ v.1 (renewalDensityInterval n v.2)):=
    Kernel.measurable_kernel_prodMk_left (κ:=K) hS
  have hDen:Measurable (fun v:W×ℝ=>volume (renewalDensityInterval n v.2)):=by
    have he:∀v:W×ℝ,volume (renewalDensityInterval n v.2)=ENNReal.ofReal (1/((n:ℝ)+1)):=by
      intro v;rw [renewalDensityInterval,Real.volume_Ioc,renewalDensityLeft]
      congr 1 <;> ring
    exact measurable_const' (fun x y=> (he x).trans (he y).symm)
  exact H.div hDen

/-- One globally Borel chosen density, not an arbitrary version of a
Radon--Nikodym derivative that might depend on future clocks. -/
theorem renewalKernel_leftDensity_measurable {W:Type*}[MeasurableSpace W]
    (κ:Kernel W ℝ)[IsSFiniteKernel κ]:
    Measurable (fun v:W×ℝ=>renewalLeftDensity (κ v.1) v.2):=
  Measurable.limsup (fun n=>renewalKernel_leftRatio_measurable κ n)

/-- The left difference quotient is measurable in the actual
filtration at its right endpoint, whenever the true finite
hit-time law has past-determined CDF at each time. Infinite kernels
are excluded because the CDF difference must be literal. -/
theorem adaptedKernel_leftDensity {W:Type*}[m:MeasurableSpace W](ℱ:Filtration ℝ m)(κ:Kernel W ℝ)
    [IsFiniteKernel κ]
    (hCDF:∀t,Measurable[ℱ t] (fun w=>κ w (Iic t)))(t:ℝ):
    Measurable[ℱ t] (fun w=>renewalLeftDensity (κ w) t):=by
  apply Measurable.limsup
  intro n
  let a:=renewalDensityLeft n t
  have ha:a<t:=renewalDensityLeft_lt n t
  have hA:Measurable[ℱ t] (fun w=>κ w (Iic a)):=
    (hCDF a).mono (ℱ.mono ha.le) le_rfl
  have hDiff:∀w:W,κ w (renewalDensityInterval n t)=κ w (Iic t)-κ w (Iic a):=by
    intro w
    have he:renewalDensityInterval n t=Iic t\Iic a:=by ext x;simp [renewalDensityInterval,a,not_le,and_comm]
    rw [he,measure_sdiff (Iic_subset_Iic.mpr ha.le) measurableSet_Iic.nullMeasurableSet (measure_ne_top _ _)]
  have hN:Measurable[ℱ t] (fun w=>κ w (renewalDensityInterval n t)):=by
    simp_rw [hDiff]
    exact (hCDF t).sub hA
  exact hN.div_const _


/-- Actual accepted-clock specialization. -/
theorem renewalKernel_leftDensity_past (κ:Kernel RenewalPhase ℝ)
    [IsFiniteKernel κ]
    (hCDF:∀t,Measurable[renewalPastFiltration t] (fun w=>κ w (Iic t)))(t:ℝ):
    Measurable[renewalPastFiltration t] (fun w=>renewalLeftDensity (κ w) t):=
  adaptedKernel_leftDensity renewalPastFiltration κ hCDF t

end Caloric.Actual
