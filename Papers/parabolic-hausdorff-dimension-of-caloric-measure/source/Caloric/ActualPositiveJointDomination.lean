import Caloric.ActualLabelEnergyContraction

/-! The positive comparison joint is dominated by the two actual
open-start output laws. Its p-density follows from this measure
domination and the verified two physical p-norm bounds. Even if
the input power f^(q/p) has infinite L¹ mass globally, finite
p-energy makes both output reference densities finite a.e. and
therefore the actual dominated measure is sigma-finite. No
hidden finite-mass or uniform future-clock conditioning premise. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 850000
variable {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]

def actualWeightedJointOutput (R:Measure (Y×X))(f:X→ℝ≥0∞):Measure Y:=
  Measure.map Prod.fst (R.withDensity (f∘Prod.snd))

theorem actualWeightedJointOutput_mono {R S:Measure (Y×X)}(hRS:R≤S)(f:X→ℝ≥0∞):
    actualWeightedJointOutput R f≤actualWeightedJointOutput S f:=by
  unfold actualWeightedJointOutput
  apply Measure.map_mono _ measurable_fst
  apply Measure.le_iff.mpr
  intro E hE
  rw [withDensity_apply _ hE,withDensity_apply _ hE]
  exact lintegral_mono' (Measure.restrict_mono le_rfl hRS) le_rfl

theorem actualWeightedJointOutput_add (R S:Measure (Y×X))(f:X→ℝ≥0∞):
    actualWeightedJointOutput (R+S) f=actualWeightedJointOutput R f+actualWeightedJointOutput S f:=by
  unfold actualWeightedJointOutput
  rw [withDensity_add_measure,Measure.map_add _ _ measurable_fst]

theorem actualDensity_finite_ae_of_energy (ν:Measure Y)
    {g:Y→ℝ≥0∞}(hg:Measurable g){p:ℝ}(hp:0<p)
    (hE:actualPositiveEnergy ν p g≠⊤):∀ᵐy∂ν,g y≠⊤:=by
  have h:=ae_lt_top (hg.pow_const p) hE
  filter_upwards [h] with y hy he
  rw [he,ENNReal.top_rpow_of_pos hp] at hy
  exact (lt_irrefl _) hy

theorem actual_positive_joint_two_domination
    (ν:Measure Y)[SigmaFinite ν](R R₁ R₂:Measure (Y×X))(hR:R≤R₁+R₂)
    (f:X→ℝ≥0∞){p:ℝ}(hp:1≤p)
    {g₁ g₂:Y→ℝ≥0∞}(hg₁:Measurable g₁)(hg₂:Measurable g₂)
    (h₁:actualWeightedJointOutput R₁ f=ν.withDensity g₁)
    (h₂:actualWeightedJointOutput R₂ f=ν.withDensity g₂)
    (hF₁:actualPositiveEnergy ν p g₁≠⊤)(hF₂:actualPositiveEnergy ν p g₂≠⊤):
    ∃g:Y→ℝ≥0∞,Measurable g∧actualWeightedJointOutput R f=ν.withDensity g∧
      actualPositiveNorm ν p g≤actualPositiveNorm ν p g₁+actualPositiveNorm ν p g₂:=by
  let P:=actualWeightedJointOutput R f
  let G:=g₁+g₂
  have hg:Measurable G:=hg₁.add hg₂
  have hDom:P≤ν.withDensity G:=by
    have h:=actualWeightedJointOutput_mono hR f
    rw [actualWeightedJointOutput_add,h₁,h₂,←withDensity_add_left hg₁ g₂] at h
    exact h
  have hp0:0<p:=lt_of_lt_of_le zero_lt_one hp
  have hFin:∀ᵐy∂ν,G y≠⊤:=by
    filter_upwards [actualDensity_finite_ae_of_energy ν hg₁ hp0 hF₁,
      actualDensity_finite_ae_of_energy ν hg₂ hp0 hF₂] with y hy hz
    exact ENNReal.add_ne_top.2 ⟨hy,hz⟩
  letI:SigmaFinite (ν.withDensity G):=SigmaFinite.withDensity_of_ne_top hFin
  letI:SigmaFinite P:=Measure.sigmaFinite_of_le _ hDom
  obtain ⟨g,hg',hEq,hN⟩:=actualPositiveNorm_of_domination ν P G hg hDom hp0
  exact ⟨g,hg',hEq,hN.trans (actualPositiveNorm_add ν hp hg₁ hg₂)⟩

theorem actual_positive_joint_two_domination_energy
    (ν:Measure Y)[SigmaFinite ν](μ:Measure X)(R R₁ R₂:Measure (Y×X))(hR:R≤R₁+R₂)
    (f:X→ℝ≥0∞){p:ℝ}(hp:1≤p)
    (hInput:actualPositiveEnergy μ p f≠⊤)
    {B₁ B₂:ℝ≥0∞}(hB₁:B₁≠⊤)(hB₂:B₂≠⊤)
    {g₁ g₂:Y→ℝ≥0∞}(hg₁:Measurable g₁)(hg₂:Measurable g₂)
    (h₁:actualWeightedJointOutput R₁ f=ν.withDensity g₁)
    (h₂:actualWeightedJointOutput R₂ f=ν.withDensity g₂)
    (hN₁:actualPositiveEnergy ν p g₁≤B₁^p*actualPositiveEnergy μ p f)
    (hN₂:actualPositiveEnergy ν p g₂≤B₂^p*actualPositiveEnergy μ p f):
    ∃g:Y→ℝ≥0∞,Measurable g∧actualWeightedJointOutput R f=ν.withDensity g∧
      actualPositiveEnergy ν p g≤(B₁+B₂)^p*actualPositiveEnergy μ p f:=by
  have hp0:0<p:=lt_of_lt_of_le zero_lt_one hp
  let E:=actualPositiveEnergy μ p f
  have hF₁:actualPositiveEnergy ν p g₁≠⊤:=ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le hB₁) hInput) hN₁
  have hF₂:actualPositiveEnergy ν p g₂≠⊤:=ne_top_of_le_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le hB₂) hInput) hN₂
  obtain ⟨g,hg,hEq,hN⟩:=actual_positive_joint_two_domination ν R R₁ R₂ hR f hp
    hg₁ hg₂ h₁ h₂ hF₁ hF₂
  have hPow:p*(1/p)=1:=by field_simp
  have hn₁:=ENNReal.rpow_le_rpow hN₁ (one_div_nonneg.mpr hp0.le)
  have hn₂:=ENNReal.rpow_le_rpow hN₂ (one_div_nonneg.mpr hp0.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le),←ENNReal.rpow_mul,hPow,ENNReal.rpow_one] at hn₁ hn₂
  have hBound:actualPositiveNorm ν p g≤(B₁+B₂)*E^(1/p:ℝ):=
    hN.trans ((add_le_add hn₁ hn₂).trans_eq (add_mul _ _ _).symm)
  refine ⟨g,hg,hEq,?_⟩
  have hBack:=ENNReal.rpow_le_rpow hBound hp0.le
  unfold actualPositiveNorm at hBack
  rw [←ENNReal.rpow_mul,show (1/p)*p=1 by field_simp,ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hp0.le,←ENNReal.rpow_mul,show (1/p)*p=1 by field_simp,ENNReal.rpow_one] at hBack
  exact hBack

end Caloric.Actual
