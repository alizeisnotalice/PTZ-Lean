import Mathlib
import R324.Orlicz

/-!
# R324: Random 2-Frame Kernel and Averaged Orlicz Norm Bound

Formalizes Sections 3 and 4 of R324 (*Dimension-Free Variation and Jumps for
Rough Singular Integrals*, Peng–Tang–Zheng):

* Definition of the circle kernel
  `K_F(β) = Ω_F(β) - ∫ Ω_F(β - α) dν_d(α)` (equation (4))
* Mean-zero property on the circle (`∫ K_F(β) dτ(β) = 0`)
* Pointwise-in-frame modular bound `∫ Φ(|K_F(β)| / (2a)) dτ(β) ≤ B_F`
* Per-frame Luxemburg norm bound `‖K_F‖_{Φ,τ} ≤ 2a * max 1 B_F`
* Expectation bound `E_F ‖K_F‖_{Φ,τ} ≤ 4a` (equation (6)) and infimum form
  `E_F ‖K_F‖_{Φ,τ} ≤ 4 ‖Ω‖_{Φ,σ_d}`.
-/

open MeasureTheory Set Filter Topology Real

namespace R324

/-- Convolution of a periodic circle function `Ω_F` with an angular probability
measure `ν`: `β ↦ ∫ α, Ω_F (β - α) ∂ν`. -/
noncomputable def circleConv {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    (ν : Measure G) (Ω_F : G → ℝ) (β : G) : ℝ :=
  ∫ α, Ω_F (β - α) ∂ν

/-- The random 2-frame circle kernel from equation (4):
`K_F(β) = Ω_F(β) - ∫ Ω_F(β - α) dν(α)`. -/
noncomputable def frameKernel {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    (ν : Measure G) (Ω_F : G → ℝ) (β : G) : ℝ :=
  Ω_F β - circleConv ν Ω_F β

/-- **Section 3 (mean-zero property)**:
For any translation-invariant probability measure `τ` on an additive group `G`
and any probability measure `ν` on `G`, `K_F` has mean zero on `G` whenever
`(α, β) ↦ Ω_F (β - α)` is integrable with respect to `ν.prod τ`. -/
theorem frameKernel_integral_eq_zero
    {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G]
    {τ ν : Measure G} [IsProbabilityMeasure τ] [IsProbabilityMeasure ν]
    [τ.IsAddRightInvariant]
    {Ω_F : G → ℝ}
    (hΩ_int : Integrable Ω_F τ)
    (hprod_int : Integrable (fun p : G × G => Ω_F (p.1 - p.2)) (τ.prod ν)) :
    ∫ β, frameKernel ν Ω_F β ∂τ = 0 := by
  have hconv_int : Integrable (circleConv ν Ω_F) τ := by
    exact hprod_int.integral_prod_left
  unfold frameKernel
  rw [integral_sub hΩ_int hconv_int]
  have hconv_eq : ∫ β, circleConv ν Ω_F β ∂τ = ∫ β, Ω_F β ∂τ := by
    unfold circleConv
    rw [integral_integral_swap hprod_int]
    have hshift : ∀ α : G, ∫ β, Ω_F (β - α) ∂τ = ∫ β, Ω_F β ∂τ := by
      intro α
      simpa [sub_eq_add_neg] using integral_add_right_eq_self Ω_F (-α)
    simp_rw [hshift]
    simp [integral_const]
  rw [hconv_eq, sub_self]

/-- **Section 4 (pointwise-in-frame modular bound)**:
For any `a > 0`, translation-invariant probability measure `τ`, and probability
measure `ν`, letting `B_F = ∫ Φ(|Ω_F| / a) dτ`, we have
`∫ Φ(|K_F| / (2a)) dτ ≤ B_F`. -/
theorem frameKernel_modular_le
    {G : Type*} [AddCommGroup G] [MeasurableSpace G]
    [MeasurableAdd₂ G] [MeasurableNeg G]
    {τ ν : Measure G} [IsProbabilityMeasure τ] [IsProbabilityMeasure ν]
    [τ.IsAddRightInvariant]
    {Ω_F : G → ℝ} {a : ℝ} (ha : 0 < a)
    (hK_meas : AEStronglyMeasurable (frameKernel ν Ω_F) τ)
    (hΩ_a_int : Integrable (fun β => |Ω_F β| / a) τ)
    (hΦ_int : Integrable (fun β => Phi (|Ω_F β| / a)) τ)
    (hprod_norm_int : Integrable (fun p : G × G => |Ω_F (p.1 - p.2)| / a) (τ.prod ν))
    (hprod_Φ_int : Integrable (fun p : G × G => Phi (|Ω_F (p.1 - p.2)| / a)) (τ.prod ν))
    (hslice_int : ∀ β, Integrable (fun α => Ω_F (β - α)) ν)
    (hslice_Φ_int : ∀ β, Integrable (fun α => Phi (|Ω_F (β - α)| / a)) ν) :
    ∫ β, Phi (|frameKernel ν Ω_F β| / (2 * a)) ∂τ ≤
      ∫ β, Phi (|Ω_F β| / a) ∂τ := by
  have h2a_pos : 0 < 2 * a := by positivity
  -- Pointwise inequality: Φ(|K_F β| / (2a)) ≤ (Φ(|Ω_F β| / a) + ∫ α, Φ(|Ω_F (β - α)| / a) ∂ν) / 2
  have hpt : ∀ β, Phi (|frameKernel ν Ω_F β| / (2 * a)) ≤
      (Phi (|Ω_F β| / a) + ∫ α, Phi (|Ω_F (β - α)| / a) ∂ν) / 2 := by
    intro β
    have htri : |frameKernel ν Ω_F β| ≤ |Ω_F β| + ∫ α, |Ω_F (β - α)| ∂ν := by
      unfold frameKernel circleConv
      calc |Ω_F β - ∫ α, Ω_F (β - α) ∂ν|
          ≤ |Ω_F β| + |∫ α, Ω_F (β - α) ∂ν| := abs_sub _ _
        _ ≤ |Ω_F β| + ∫ α, |Ω_F (β - α)| ∂ν := by
            gcongr
            exact abs_integral_le_integral_abs
    have hdiv : |frameKernel ν Ω_F β| / (2 * a) ≤
        (|Ω_F β| / a + ∫ α, |Ω_F (β - α)| / a ∂ν) / 2 := by
      have hconv_div : (∫ α, |Ω_F (β - α)| ∂ν) / a = ∫ α, |Ω_F (β - α)| / a ∂ν :=
        (integral_div a _).symm
      calc |frameKernel ν Ω_F β| / (2 * a)
          ≤ (|Ω_F β| + ∫ α, |Ω_F (β - α)| ∂ν) / (2 * a) :=
            div_le_div_of_nonneg_right htri (le_of_lt h2a_pos)
        _ = (|Ω_F β| / a + (∫ α, |Ω_F (β - α)| ∂ν) / a) / 2 := by
            rw [← add_div, div_div, mul_comm a 2]
        _ = (|Ω_F β| / a + ∫ α, |Ω_F (β - α)| / a ∂ν) / 2 := by rw [hconv_div]
    have hnonneg_avg : 0 ≤ ∫ α, |Ω_F (β - α)| / a ∂ν :=
      integral_nonneg fun α => div_nonneg (abs_nonneg _) (le_of_lt ha)
    have hmono := Phi_le_Phi (div_nonneg (abs_nonneg _) (le_of_lt h2a_pos)) hdiv
    have hmid := Phi_add_div_two_le (div_nonneg (abs_nonneg (Ω_F β)) (le_of_lt ha)) hnonneg_avg
    have hjensen : Phi (∫ α, |Ω_F (β - α)| / a ∂ν) ≤
        ∫ α, Phi (|Ω_F (β - α)| / a) ∂ν :=
      Phi_integral_le_integral_Phi
        (fun α => div_nonneg (abs_nonneg _) (le_of_lt ha))
        ((hslice_int β).norm.div_const a)
        (hslice_Φ_int β)
    linarith
  have hrhs_int : Integrable
      (fun β => (Phi (|Ω_F β| / a) + ∫ α, Phi (|Ω_F (β - α)| / a) ∂ν) / 2) τ :=
    (hΦ_int.add hprod_Φ_int.integral_prod_left).div_const 2
  have hlhs_int : Integrable (fun β => Phi (|frameKernel ν Ω_F β| / (2 * a))) τ := by
    have hm_arg : AEStronglyMeasurable (fun β => |frameKernel ν Ω_F β| / (2 * a)) τ := by
      simpa [div_eq_mul_inv] using hK_meas.norm.mul_const (2 * a)⁻¹
    have hm : AEStronglyMeasurable (fun β => Phi (|frameKernel ν Ω_F β| / (2 * a))) τ := by
      have hcomp := continuous_PhiAbs.comp_aestronglyMeasurable hm_arg
      refine hcomp.congr (Eventually.of_forall fun β => ?_)
      exact PhiAbs_eq_Phi (div_nonneg (abs_nonneg _) (le_of_lt h2a_pos))
    exact hrhs_int.mono hm (Eventually.of_forall fun β => by
      have h1 : 0 ≤ Phi (|frameKernel ν Ω_F β| / (2 * a)) :=
        Phi_nonneg (div_nonneg (abs_nonneg _) (le_of_lt h2a_pos))
      have h2 : 0 ≤ (Phi (|Ω_F β| / a) + ∫ α, Phi (|Ω_F (β - α)| / a) ∂ν) / 2 :=
        div_nonneg (add_nonneg
          (Phi_nonneg (div_nonneg (abs_nonneg _) (le_of_lt ha)))
          (integral_nonneg fun α => Phi_nonneg (div_nonneg (abs_nonneg _) (le_of_lt ha))))
          (by norm_num)
      rw [Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
      exact hpt β)
  calc ∫ β, Phi (|frameKernel ν Ω_F β| / (2 * a)) ∂τ
      ≤ ∫ β, (Phi (|Ω_F β| / a) + ∫ α, Phi (|Ω_F (β - α)| / a) ∂ν) / 2 ∂τ :=
        integral_mono hlhs_int hrhs_int hpt
    _ = (∫ β, Phi (|Ω_F β| / a) ∂τ +
          ∫ β, ∫ α, Phi (|Ω_F (β - α)| / a) ∂ν ∂τ) / 2 := by
        rw [integral_div 2 _, integral_add hΦ_int hprod_Φ_int.integral_prod_left]
    _ = (∫ β, Phi (|Ω_F β| / a) ∂τ + ∫ β, Phi (|Ω_F β| / a) ∂τ) / 2 := by
        congr 2
        rw [integral_integral_swap hprod_Φ_int]
        have hshift : ∀ α : G,
            ∫ β, Phi (|Ω_F (β - α)| / a) ∂τ = ∫ β, Phi (|Ω_F β| / a) ∂τ := by
          intro α
          simpa [sub_eq_add_neg] using
            integral_add_right_eq_self (fun β => Phi (|Ω_F β| / a)) (-α)
        simp_rw [hshift]
        simp [integral_const]
    _ = ∫ β, Phi (|Ω_F β| / a) ∂τ := by ring

/-- **Equation (6) of R324**:
If for every frame `F`, `‖K_F‖_{Φ,τ} ≤ 2a * max 1 B_F` with `B_F ≥ 0` and
`E_F B_F ≤ 1`, then `E_F ‖K_F‖_{Φ,τ} ≤ 4a`. -/
theorem averaged_orlicz_bound_of_modular_le_one
    {ℱ G : Type*} [MeasurableSpace ℱ] [MeasurableSpace G]
    {μF : Measure ℱ} [IsProbabilityMeasure μF]
    {τ : Measure G}
    {K : ℱ → G → ℝ} {B : ℱ → ℝ} {a : ℝ}
    (ha : 0 < a)
    (hB_nonneg : ∀ F, 0 ≤ B F)
    (hB_int : Integrable B μF)
    (hEB : ∫ F, B F ∂μF ≤ 1)
    (hK_norm_int : Integrable (fun F => luxemburgNorm τ (K F)) μF)
    (hpt : ∀ F, luxemburgNorm τ (K F) ≤ 2 * a * max 1 (B F)) :
    ∫ F, luxemburgNorm τ (K F) ∂μF ≤ 4 * a := by
  have h1B_int : Integrable (fun F => 2 * a * (1 + B F)) μF :=
    ((integrable_const (1 : ℝ)).add hB_int).const_mul (2 * a)
  calc ∫ F, luxemburgNorm τ (K F) ∂μF
      ≤ ∫ F, 2 * a * (1 + B F) ∂μF := by
        refine integral_mono hK_norm_int h1B_int fun F => ?_
        calc luxemburgNorm τ (K F)
            ≤ 2 * a * max 1 (B F) := hpt F
          _ ≤ 2 * a * (1 + B F) :=
            mul_le_mul_of_nonneg_left (max_one_le_one_add (hB_nonneg F)) (by positivity)
    _ = 2 * a * (1 + ∫ F, B F ∂μF) := by
        rw [integral_const_mul, integral_add (integrable_const 1) hB_int]
        simp [integral_const]
    _ ≤ 2 * a * (1 + 1) := by nlinarith
    _ = 4 * a := by ring

/-- **Infimum form of Section 4 (`E_F ‖K_F‖_{Φ,τ} ≤ 4 ‖Ω‖_{Φ,σ}`)**:
If `E_F ‖K_F‖_{Φ,τ} ≤ 4a` for every `a` in the defining set of `‖Ω‖_{Φ,σ}`
(when that set is nonempty), then `E_F ‖K_F‖_{Φ,τ} ≤ 4 ‖Ω‖_{Φ,σ}`. -/
theorem averaged_orlicz_bound_le_four_luxemburg
    {ℱ G S : Type*} [MeasurableSpace ℱ] [MeasurableSpace G] [MeasurableSpace S]
    {μF : Measure ℱ} {τ : Measure G} {σ : Measure S}
    {K : ℱ → G → ℝ} {Ω : S → ℝ}
    (hne : {a : ℝ | 0 < a ∧ ∫ θ, Phi (|Ω θ| / a) ∂σ ≤ 1}.Nonempty)
    (hbound : ∀ a : ℝ, 0 < a → ∫ θ, Phi (|Ω θ| / a) ∂σ ≤ 1 →
      ∫ F, luxemburgNorm τ (K F) ∂μF ≤ 4 * a) :
    ∫ F, luxemburgNorm τ (K F) ∂μF ≤ 4 * luxemburgNorm σ Ω := by
  have hdiv : (∫ F, luxemburgNorm τ (K F) ∂μF) / 4 ≤ luxemburgNorm σ Ω := by
    apply le_csInf hne
    intro a ha
    have h := hbound a ha.1 ha.2
    linarith
  linarith

end R324
