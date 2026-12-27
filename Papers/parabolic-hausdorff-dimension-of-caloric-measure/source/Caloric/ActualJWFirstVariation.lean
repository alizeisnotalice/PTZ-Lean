import Caloric.ActualJWEquilibrium

/-! Genuine variational inequality for a normalized logarithmic
equilibrium probability: its mixed logarithmic energy against every
supported finite-energy probability is at least the minimum energy.
This is obtained by expansion of the actual mixture of measures,
not by postulating a classical equilibrium-potential property.
Source-only candidate. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric

section Mixed
variable {X:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]

def jwMixedEnergy (μ ν:Measure X):ℝ≥0∞ :=
  ∫⁻ x,jwLogPotential ν x∂μ

theorem jwLogPotential_measurable (ν:Measure X) [IsFiniteMeasure ν] :
    Measurable (jwLogPotential ν) :=
  jwLogKernel_joint_measurable.lintegral_prod_right'

theorem jwMixedEnergy_prod (μ ν:Measure X) [IsFiniteMeasure ν] :
    jwMixedEnergy μ ν=∫⁻ z,jwLogKernel z.1 z.2∂μ.prod ν := by
  unfold jwMixedEnergy jwLogPotential
  exact (lintegral_prod _ jwLogKernel_joint_measurable.aemeasurable).symm

theorem jwLogKernel_symm (x y:X):jwLogKernel x y=jwLogKernel y x := by
  by_cases h:x=y
  · subst y; rfl
  · simp [jwLogKernel,h,Ne.symm h,dist_comm]

theorem jwMixedEnergy_symm (μ ν:Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    jwMixedEnergy μ ν=jwMixedEnergy ν μ := by
  rw [jwMixedEnergy_prod,lintegral_prod_symm _ jwLogKernel_joint_measurable.aemeasurable]
  unfold jwMixedEnergy jwLogPotential
  apply lintegral_congr_ae
  filter_upwards [] with y
  apply lintegral_congr_ae
  filter_upwards [] with x
  exact jwLogKernel_symm x y

theorem jwMixedEnergy_add_left (μ ρ ν:Measure X):
    jwMixedEnergy (μ+ρ) ν=jwMixedEnergy μ ν+jwMixedEnergy ρ ν := by
  simp [jwMixedEnergy,lintegral_add_measure]

theorem jwMixedEnergy_smul_left (a:ℝ≥0∞) (μ ν:Measure X):
    jwMixedEnergy (a•μ) ν=a*jwMixedEnergy μ ν := by
  simp [jwMixedEnergy,lintegral_smul_measure,smul_eq_mul]

theorem jwMixedEnergy_add_right (μ ν ρ:Measure X)
    [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    jwMixedEnergy μ (ν+ρ)=jwMixedEnergy μ ν+jwMixedEnergy μ ρ := by
  have h : jwLogPotential (ν+ρ)=fun x=>jwLogPotential ν x+jwLogPotential ρ x := by
    funext x
    exact lintegral_add_measure _ _ _
  unfold jwMixedEnergy
  rw [h,lintegral_add_left (jwLogPotential_measurable ν)]

theorem jwMixedEnergy_smul_right (a:ℝ≥0∞) (μ ν:Measure X)
    [IsFiniteMeasure ν] :
    jwMixedEnergy μ (a•ν)=a*jwMixedEnergy μ ν := by
  have h : jwLogPotential (a•ν)=fun x=>a*jwLogPotential ν x := by
    funext x
    simpa [jwLogPotential,smul_eq_mul] using
      (lintegral_smul_measure (μ:=ν) a (fun y=>jwLogKernel x y))
  unfold jwMixedEnergy
  rw [h,lintegral_const_mul _ (jwLogPotential_measurable ν)]

theorem jwLogEnergy_mixture (μ ν:Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (a b:ℝ≥0∞) (ha:a≠∞) (hb:b≠∞) :
    jwLogEnergy (a•μ+b•ν)=
      a^2*jwLogEnergy μ+(2:ℝ≥0∞)*a*b*jwMixedEnergy μ ν+b^2*jwLogEnergy ν := by
  letI:IsFiniteMeasure (a•μ):=⟨by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top ha.lt_top (measure_lt_top _ _)⟩
  letI:IsFiniteMeasure (b•ν):=⟨by
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top hb.lt_top (measure_lt_top _ _)⟩
  change jwMixedEnergy (a•μ+b•ν) (a•μ+b•ν)=
    a^2*jwMixedEnergy μ μ+2*a*b*jwMixedEnergy μ ν+b^2*jwMixedEnergy ν ν
  rw [jwMixedEnergy_add_left]
  simp only [jwMixedEnergy_add_right,jwMixedEnergy_smul_left,jwMixedEnergy_smul_right]
  rw [jwMixedEnergy_symm ν μ]
  ring

end Mixed

theorem jw_variation_scalar {m c v:ℝ}
    (h:∀ t:ℝ,0<t→t<1→ m≤(1-t)^2*m+2*(1-t)*t*c+t^2*v) : m≤c := by
  by_contra! hmc
  let δ:=m-c
  let B:=|m-2*c+v|+1
  have hδ:0<δ:=sub_pos.mpr hmc
  have hB:0<B:=by unfold B;positivity
  let t:=min (1/2:ℝ) (δ/B)
  have ht:0<t:=lt_min (by norm_num) (div_pos hδ hB)
  have ht1:t<1:=(min_le_left _ _).trans_lt (by norm_num)
  have h1:=h t ht ht1
  have h2:t*(2*(m-c))≤t*(t*(m-2*c+v)):=by nlinarith
  have h3:2*(m-c)≤t*(m-2*c+v):=le_of_mul_le_mul_left h2 ht
  have h4:t*(m-2*c+v)≤t*B:=mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans (by unfold B;linarith)) ht.le
  have h5:t*B≤δ:=(le_div_iff₀ hB).mp (min_le_right _ _)
  change 2*δ≤t*(m-2*c+v) at h3
  linarith [h3.trans (h4.trans h5)]

section Variation
variable {X:Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]

theorem jw_energy_mixture_probability (μ ν:Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (t:ℝ) (ht:0≤t) (ht1:t≤1) :
    IsProbabilityMeasure (ENNReal.ofReal (1-t)•μ+ENNReal.ofReal t•ν) := by
  constructor
  simp only [Measure.add_apply,Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
  rw [←ENNReal.ofReal_add (sub_nonneg.mpr ht1) ht]
  simp

/-- The exact actual first variation inequality at a minimum-energy
probability of finite energy. No implicit regularity of K is needed
once the actual minimizer and supported competitor have been supplied. -/
theorem jw_equilibrium_mixed_ge {K:Set X} (μ ν:Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ:μ Kᶜ=0) (hν:ν Kᶜ=0)
    (hMin:jwLogEnergy μ=jwLogMinEnergy K) (hFin:jwLogEnergy μ≠∞)
    (hComp:jwLogEnergy ν≠∞) :
    jwLogEnergy μ≤jwMixedEnergy ν μ := by
  by_cases hx:jwMixedEnergy ν μ=∞
  · rw [hx];exact le_top
  have hMix:jwMixedEnergy μ ν≠∞:=by rw [jwMixedEnergy_symm μ ν];exact hx
  apply (ENNReal.toReal_le_toReal hFin hx).mp
  rw [←jwMixedEnergy_symm μ ν]
  apply jw_variation_scalar
  intro t ht ht1
  let a:ℝ≥0∞:=ENNReal.ofReal (1-t)
  let b:ℝ≥0∞:=ENNReal.ofReal t
  let ρ:Measure X:=a•μ+b•ν
  have hρ:IsProbabilityMeasure ρ:=jw_energy_mixture_probability μ ν t ht.le ht1.le
  have hNull:ρ Kᶜ=0:=by
    simp [ρ,Measure.add_apply,Measure.smul_apply,hμ,hν]
  have hMin' : jwLogEnergy μ≤jwLogEnergy ρ:=hMin.le.trans (sInf_le ⟨ρ,hρ,hNull,rfl⟩)
  have hF := jwLogEnergy_mixture μ ν a b ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  change jwLogEnergy ρ=_ at hF
  rw [hF] at hMin'
  let A:=a^2*jwLogEnergy μ
  let B:ℝ≥0∞:=2*a*b*jwMixedEnergy μ ν
  let C:=b^2*jwLogEnergy ν
  have ha:A≠∞:=ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hFin
  have hb:B≠∞:=ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top) hMix
  have hc:C≠∞:=ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hComp
  have hReal:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ha,hb⟩,hc⟩) hMin'
  change (jwLogEnergy μ).toReal≤(A+B+C).toReal at hReal
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ha,hb⟩) hc,
    ENNReal.toReal_add ha hb] at hReal
  simpa [A,B,C,a,b,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht1.le),ENNReal.toReal_ofReal ht.le]
    using hReal

end Variation
#print axioms jwLogEnergy_mixture
#print axioms jw_variation_scalar
#print axioms jw_equilibrium_mixed_ge
end Caloric.Actual
