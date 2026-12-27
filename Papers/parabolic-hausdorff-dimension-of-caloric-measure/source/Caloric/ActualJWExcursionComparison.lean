import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
/-! The true positive two-interface excursion comparison used in
planar disk replacement. One local return kernel is dominated by
the other; a uniform probability of absorption gives strict
contraction at the inner interface. The inequalities for global
hitting probabilities follow by a geometric iteration, not by
assuming the disk replacement theorem. All actual Brownian inputs
and local killed Green bounds are to be supplied separately.
Source-only candidate. -/
noncomputable section
open scoped ENNReal Topology
namespace Caloric.Actual
open MeasureTheory Set Filter

/-- The two-interface comparison works for both the selected
obstacle (after scaling one probability by a constant) and the
unchanged obstacle outside the far circle. All measures below are
positive actual subprobability return measures on the indicated
state spaces, and the second interface is common. -/
theorem jw_two_interface_comparison
    {X Y:Type*}[MeasurableSpace X][MeasurableSpace Y]
    (K₁ K₂:X→Measure Y)(L:Y→Measure X)
    (u₁ u₂:X→ℝ)(v₁ v₂:Y→ℝ)
    (p₁ p₂:X→ℝ)(a₁ a₂:Y→ℝ)
    {η C:ℝ}(hη:0<η)(hη1:η≤1)(hC:0≤C)
    (hKfin:∀x,IsFiniteMeasure (K₁ x))
    (hLfin:∀y,IsFiniteMeasure (L y))
    (hK:∀x,K₁ x≤K₂ x)
    (hKmass:∀x,((K₁ x) univ).toReal≤1-η)
    (hLmass:∀y,((L y) univ).toReal≤1)
    (hp:∀x,p₁ x≤p₂ x)(ha:∀y,a₁ y≤a₂ y)
    (hu₁:∀x,u₁ x=p₁ x+∫y,v₁ y∂K₁ x)
    (hu₂:∀x,u₂ x=p₂ x+∫y,v₂ y∂K₂ x)
    (hv₁:∀y,v₁ y=a₁ y+∫x,u₁ x∂L y)
    (hv₂:∀y,v₂ y=a₂ y+∫x,u₂ x∂L y)
    (hv₂nonneg:∀y,0≤v₂ y)
    (hu₁bound:∀x,u₁ x-u₂ x≤C)
    (hiu₁:∀y,Integrable u₁ (L y))(hiu₂:∀y,Integrable u₂ (L y))
    (hiv₁:∀x,Integrable v₁ (K₁ x))(hiv₂:∀x,Integrable v₂ (K₂ x)):
    (∀x,u₁ x≤u₂ x)∧(∀y,v₁ y≤v₂ y):=by
  have hV (B:ℝ)(hB:0≤B)(hU:∀x,u₁ x-u₂ x≤B):
      ∀y,v₁ y-v₂ y≤B:=by
    intro y
    letI:IsFiniteMeasure (L y):=hLfin y
    have hInt:(∫x,u₁ x-u₂ x∂L y)≤∫_x:X,B∂L y:=
      integral_mono ((hiu₁ y).sub (hiu₂ y)) (integrable_const _) hU
    rw [integral_sub (hiu₁ y) (hiu₂ y),integral_const] at hInt
    change (∫x,u₁ x∂L y)-(∫x,u₂ x∂L y)≤
      ((L y) univ).toReal*B at hInt
    rw [hv₁ y,hv₂ y]
    nlinarith [ha y,mul_le_mul_of_nonneg_right (hLmass y) hB]
  have hU (B:ℝ)(hB:0≤B)(hVB:∀y,v₁ y-v₂ y≤B):
      ∀x,u₁ x-u₂ x≤(1-η)*B:=by
    intro x
    letI:IsFiniteMeasure (K₁ x):=hKfin x
    have hi2:Integrable v₂ (K₁ x):=(hiv₂ x).mono_measure (hK x)
    have hMono: (∫y,v₂ y∂K₁ x)≤(∫y,v₂ y∂K₂ x):=
      integral_mono_measure (hK x) (ae_of_all _ hv₂nonneg) (hiv₂ x)
    have hInt:(∫y,v₁ y-v₂ y∂K₁ x)≤∫_y:Y,B∂K₁ x:=
      integral_mono ((hiv₁ x).sub hi2) (integrable_const _) hVB
    rw [integral_sub (hiv₁ x) hi2,integral_const] at hInt
    change (∫y,v₁ y∂K₁ x)-(∫y,v₂ y∂K₁ x)≤
      ((K₁ x) univ).toReal*B at hInt
    rw [hu₁ x,hu₂ x]
    nlinarith [hp x,mul_le_mul_of_nonneg_right (hKmass x) hB]
  have hIter:∀j:ℕ,∀x,u₁ x-u₂ x≤(1-η)^j*C:=by
    intro j
    induction j with
    | zero=>simpa using hu₁bound
    | succ j ih=>
      have hB:0≤(1-η)^j*C:=mul_nonneg (pow_nonneg (sub_nonneg.mpr hη1) _) hC
      have hh:=hU _ hB (hV _ hB ih)
      intro x
      calc
        _≤(1-η)*((1-η)^j*C):=hh x
        _=(1-η)^(j+1)*C:=by rw [pow_succ];ring
  have hlim:Tendsto (fun j:ℕ=>(1-η)^j*C) atTop (𝓝 0):=by
    have h:= (tendsto_pow_atTop_nhds_zero_of_lt_one
      (sub_nonneg.mpr hη1) (by linarith : 1-η<1)).mul_const C
    simpa using h
  have hUzero:∀x,u₁ x-u₂ x≤0:=fun x=>ge_of_tendsto' hlim (fun j=>hIter j x)
  exact ⟨fun x=>sub_nonpos.mp (hUzero x),
    fun y=>sub_nonpos.mp (hV 0 le_rfl hUzero y)⟩

#print axioms jw_two_interface_comparison
end Caloric.Actual
