import Caloric.ActualDimensions
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The quantitative logarithmic-energy estimate used in
Jones–Wolff Lemma 1.4. For a genuine nonatomic probability with
ball growth μ(B(x,r)) ≤ A*r^s, split the logarithmic layer-cake
integral at (log A)/s. The small level range costs (log A)/s; the
exponential tail costs 1/s. Thus the energy is at most
(log A+1)/s, with the precise exponent rather than an arbitrary
multiplicative logarithmic loss.

The nonnegative logarithmic kernel below is the actual classical
kernel on sets of diameter at most one, including +∞ on the diagonal.
This proves the potential-theoretic implication from an actual
Frostman probability, not general Frostman measure existence or
Jones–Wolff's domain replacement lemma. Source-only candidate. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real

section LogEnergy
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

def jwLogKernel (x y : X) : ℝ≥0∞ :=
  if x=y then ∞ else ENNReal.ofReal (max 0 (-Real.log (dist x y)))

def jwLogPotential (μ : Measure X) (x : X) : ℝ≥0∞ :=
  ∫⁻ y,jwLogKernel x y∂μ

def jwLogEnergy (μ : Measure X) : ℝ≥0∞ :=
  ∫⁻ x,jwLogPotential μ x∂μ

theorem jwLogKernel_diag (x : X) : jwLogKernel x x=∞ := by simp [jwLogKernel]

theorem jwLogKernel_diameter_one {x y : X} (hne:x≠y) (hd:dist x y≤1) :
    jwLogKernel x y=ENNReal.ofReal (-Real.log (dist x y)) := by
  have hn : -Real.log (dist x y)≥0 := neg_nonneg.mpr
    (Real.log_nonpos (dist_nonneg) hd)
  simp [jwLogKernel,hne,max_eq_right hn]

theorem jwLogKernel_section_ae (μ : Measure X) [NullSingletonClass μ] (x : X) :
    (fun y=>jwLogKernel x y)=ᵐ[μ] (fun y=>ENNReal.ofReal (max 0 (-Real.log (dist x y)))) := by
  have hae : ∀ᵐ y∂μ,y≠x := ae_iff.mpr (by simpa using (measure_singleton x : μ {x}=0))
  filter_upwards [hae] with y hy
  simp [jwLogKernel,Ne.symm hy]

theorem jwLogLevel_subset_ball (x : X) {t : ℝ} (ht : 0<t) :
    {y : X | t<max 0 (-Real.log (dist x y))}⊆ball x (Real.exp (-t)) := by
  intro y hy
  have hlog : Real.log (dist x y) < -t := by
    simp only [mem_setOf_eq,lt_max_iff] at hy
    rcases hy with hy | hy
    · exact (ht.not_ge hy.le).elim
    · linarith
  have hd : 0<dist x y := by
    by_contra! hn
    have hz : dist x y=0 := le_antisymm hn dist_nonneg
    rw [hz,Real.log_zero] at hlog
    linarith
  exact mem_ball.mpr (by rw [dist_comm]; exact (Real.log_lt_iff_lt_exp hd).mp hlog)

/-- Exact real logarithmic layer-cake tail bound for all x, using
a probability with ball exponent s. -/
theorem jwLogPotential_le_of_ball_growth (μ : Measure X) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {A s : ℝ} (hA : 1≤A) (hs : 0<s)
    (hBall : ∀ x : X,∀ r : ℝ,0<r→μ (ball x r)≤ENNReal.ofReal (A*r^s))
    (x : X) :
    jwLogPotential μ x≤ENNReal.ofReal ((Real.log A+1)/s) := by
  let f (y : X) := max 0 (-Real.log (dist x y))
  have hf : Measurable f := measurable_const.max
    (Real.measurable_log.comp (continuous_const.dist continuous_id).measurable).neg
  let L (t : ℝ) : ℝ≥0∞ := μ {y | t<f y}
  unfold jwLogPotential
  rw [lintegral_congr_ae (jwLogKernel_section_ae μ x)]
  change (∫⁻ y,ENNReal.ofReal (f y)∂μ)≤_
  have hnn : 0≤ᵐ[μ] f := ae_of_all _ (fun y=>by exact le_max_left _ _)
  rw [lintegral_eq_lintegral_meas_lt μ hnn hf.aemeasurable]
  change (∫⁻ t in Ioi (0:ℝ),L t)≤_
  let T := Real.log A/s
  have hA0 : 0<A := lt_of_lt_of_le zero_lt_one hA
  have hT : 0≤T := div_nonneg (Real.log_nonneg hA) hs.le
  have hUnion : Ioi (0:ℝ)=Ioc 0 T ∪ Ioi T := by
    ext t
    simp only [mem_Ioi,mem_union,mem_Ioc]
    constructor
    · intro h
      rcases le_or_gt t T with ht | ht
      · exact Or.inl ⟨h,ht⟩
      · exact Or.inr ht
    · rintro (⟨h,ht⟩ | ht)
      · exact h
      · exact hT.trans_lt ht
  have hDisj : Disjoint (Ioc (0:ℝ) T) (Ioi T) := by
    exact Set.disjoint_left.mpr (fun t ht h=>h.not_ge ht.2)
  rw [hUnion,lintegral_union measurableSet_Ioi hDisj]
  have hLow : (∫⁻ t in Ioc (0:ℝ) T,L t)≤ENNReal.ofReal T := by
    calc
      _≤∫⁻ t in Ioc (0:ℝ) T,(1:ℝ≥0∞) := by
        apply lintegral_mono
        intro t
        exact (measure_mono (subset_univ _)).trans_eq measure_univ
      _=ENNReal.ofReal T := by rw [lintegral_one,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]
  have hHigh : (∫⁻ t in Ioi T,L t)≤ENNReal.ofReal (1/s) := by
    calc
      _≤∫⁻ t in Ioi T,ENNReal.ofReal (A*Real.exp (-s*t)) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0<t := hT.trans_lt ht
        calc
          L t≤μ (ball x (Real.exp (-t))) :=
            measure_mono (jwLogLevel_subset_ball x ht0)
          _≤ENNReal.ofReal (A*(Real.exp (-t))^s) := hBall x _ (Real.exp_pos _)
          _=ENNReal.ofReal (A*Real.exp (-s*t)) := by
            rw [Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp]
            congr 2
            ring
      _=ENNReal.ofReal (∫ t in Ioi T,A*Real.exp (-s*t)) := by
        rw [ofReal_integral_eq_lintegral_ofReal
          ((integrableOn_exp_mul_Ioi (a:=-s) (neg_neg_of_pos hs) T).const_mul A)
          (ae_of_all _ fun t=>mul_nonneg hA0.le (Real.exp_pos _).le)]
      _=ENNReal.ofReal (1/s) := by
        rw [integral_const_mul,integral_exp_mul_Ioi (neg_neg_of_pos hs)]
        have hExp : Real.exp (-s*T)=A⁻¹ := by
          rw [show -s*T= -Real.log A by unfold T;field_simp [hs.ne'] <;> ring,
            Real.exp_neg,Real.exp_log hA0]
        rw [hExp]
        congr 1
        field_simp [hA0.ne',hs.ne']
  calc
    _≤ENNReal.ofReal T+ENNReal.ofReal (1/s) := add_le_add hLow hHigh
    _=ENNReal.ofReal ((Real.log A+1)/s) := by
      rw [←ENNReal.ofReal_add hT (by positivity)]
      congr 1
      unfold T
      ring

/-- The growth condition itself forces every singleton to be null.
So the infinite diagonal singularity has not been elided by an
unproved additional non-atomicity assumption. -/
theorem jw_ball_growth_nullSingletonClass (μ : Measure X) {A s : ℝ}
    (hA : 0≤A) (hs : 0<s)
    (hBall : ∀ x : X,∀ r : ℝ,0<r→μ (ball x r)≤ENNReal.ofReal (A*r^s)) :
    NullSingletonClass μ := by
  constructor
  intro x
  have hseq : Tendsto (fun k : ℕ=>ENNReal.ofReal (A*Real.exp (-(k:ℝ))))
      atTop (𝓝 0) := by
    have hExp : Tendsto (fun k : ℕ=>Real.exp (-(k:ℝ))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
    simpa only [Function.comp_def,mul_zero,ENNReal.ofReal_zero] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hExp.const_mul A)
  apply le_antisymm ?_ zero_le
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds hseq
  intro k
  let r:=Real.exp (-(k:ℝ)/s)
  have hr:0<r:=Real.exp_pos _
  have hR : r^s=Real.exp (-(k:ℝ)) := by
    rw [Real.rpow_def_of_pos hr]
    unfold r
    rw [Real.log_exp]
    congr 1
    field_simp [hs.ne']
  calc
    μ {x}≤μ (ball x r) := measure_mono (singleton_subset_iff.mpr (mem_ball_self hr))
    _≤ENNReal.ofReal (A*r^s) := hBall x r hr
    _=_ := by rw [hR]

theorem jwLogEnergy_le_of_ball_growth (μ : Measure X) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] {A s : ℝ} (hA : 1≤A) (hs : 0<s)
    (hBall : ∀ x : X,∀ r : ℝ,0<r→μ (ball x r)≤ENNReal.ofReal (A*r^s)) :
    jwLogEnergy μ≤ENNReal.ofReal ((Real.log A+1)/s) := by
  unfold jwLogEnergy
  calc
    _≤∫⁻ x,ENNReal.ofReal ((Real.log A+1)/s)∂μ :=
      lintegral_mono (jwLogPotential_le_of_ball_growth μ hA hs hBall)
    _=_ := by rw [lintegral_const,measure_univ,mul_one]

/-- Positive logarithmic capacity on a diameter-one compact set:
exp of the negative infimum of actual logarithmic energies, with
zero capacity if the infimum is infinite. The general signed-energy
framework is not required for this normalized part of JW's proof. -/
def jwLogMinEnergy (K : Set X) : ℝ≥0∞ :=
  sInf {e | ∃ μ : Measure X,IsProbabilityMeasure μ ∧ μ Kᶜ=0 ∧ e=jwLogEnergy μ}

def jwLogCapacity (K : Set X) : ℝ :=
  if jwLogMinEnergy K=∞ then 0 else Real.exp (-(jwLogMinEnergy K).toReal)

theorem jwLogCapacity_lower_of_probability_growth (K : Set X)
    (μ : Measure X) [IsProbabilityMeasure μ] [NullSingletonClass μ] (hμ : μ Kᶜ=0)
    {A s : ℝ} (hA : 1≤A) (hs : 0<s)
    (hBall : ∀ x : X,∀ r : ℝ,0<r→μ (ball x r)≤ENNReal.ofReal (A*r^s)) :
    Real.exp (-(Real.log A+1)/s)≤jwLogCapacity K := by
  have he : jwLogMinEnergy K≤jwLogEnergy μ :=
    sInf_le ⟨μ,inferInstance,hμ,rfl⟩
  have hE := he.trans (jwLogEnergy_le_of_ball_growth μ hA hs hBall)
  have hfin : jwLogMinEnergy K≠∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE
  have hReal := (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mpr hE
  rw [ENNReal.toReal_ofReal (div_nonneg (add_nonneg (Real.log_nonneg hA) zero_le_one) hs.le)] at hReal
  rw [jwLogCapacity,if_neg hfin]
  apply Real.exp_le_exp.mpr
  rw [neg_div]
  exact neg_le_neg hReal

/-- Exact quantitative capacity bound without presupposing
non-atomicity of the Frostman probability. -/
theorem jwLogCapacity_lower_of_growth (K : Set X)
    (μ : Measure X) [IsProbabilityMeasure μ] (hμ : μ Kᶜ=0)
    {A s : ℝ} (hA : 1≤A) (hs : 0<s)
    (hBall : ∀ x : X,∀ r : ℝ,0<r→μ (ball x r)≤ENNReal.ofReal (A*r^s)) :
    Real.exp (-(Real.log A+1)/s)≤jwLogCapacity K := by
  letI := jw_ball_growth_nullSingletonClass μ (zero_le_one.trans hA) hs hBall
  exact jwLogCapacity_lower_of_probability_growth K μ hμ hA hs hBall

end LogEnergy
#print axioms jwLogPotential_le_of_ball_growth
#print axioms jwLogCapacity_lower_of_probability_growth
#print axioms jwLogCapacity_lower_of_growth
end Caloric.Actual
