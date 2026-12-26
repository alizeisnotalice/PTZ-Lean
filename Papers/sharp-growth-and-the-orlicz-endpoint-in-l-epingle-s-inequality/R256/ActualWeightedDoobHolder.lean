import R256.ActualDoobStrong

/-! The actual mixed weighted Doob integral in W6. The Hölder
factors retain their distinct original weighted measures;
the dual weight identity is verified in real powers. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω]

def actualDoobFactor (p : ℝ) : ℝ := (2:ℝ)^p*p/(p-1)

theorem actual_weighted_doob_holder (μ : Measure Ω) [IsFiniteMeasure μ]
    (filt : Filtration ℕ ‹_›) (σ w : Ω→ℝ≥0) (hσ : Measurable σ) (hw : Measurable w)
    (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    [IsFiniteMeasure (μ.withDensity (fun x=>(σ x:ℝ≥0∞)))]
    [IsFiniteMeasure (μ.withDensity (fun x=>(w x:ℝ≥0∞)))]
    {p : ℝ} (hp : 1<p)
    (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (F G : Ω→ℝ) (hFm : Measurable F) (hGm : Measurable G)
    (hF : Integrable F (μ.withDensity (fun x=>(σ x:ℝ≥0∞))))
    (hG : Integrable G (μ.withDensity (fun x=>(w x:ℝ≥0∞))))
    (hFn : ∀ x,0≤F x) (hGn : ∀ x,0≤G x) (N : ℕ) :
    (∫⁻ x,ENNReal.ofReal (actualDoobMax (μ.withDensity (fun x=>(σ x:ℝ≥0∞))) filt F N x*
       actualDoobMax (μ.withDensity (fun x=>(w x:ℝ≥0∞))) filt G N x*(σ x:ℝ)^(2-p)) ∂μ)≤
      (ENNReal.ofReal (actualDoobFactor p)*(∫⁻ x,ENNReal.ofReal (F x^p)
        ∂μ.withDensity (fun x=>(σ x:ℝ≥0∞))))^(1/p)*
      (ENNReal.ofReal (actualDoobFactor (p/(p-1)))*(∫⁻ x,ENNReal.ofReal (G x^(p/(p-1)))
        ∂μ.withDensity (fun x=>(w x:ℝ≥0∞))))^(1/(p/(p-1))) := by
  let ν := μ.withDensity (fun x=>(σ x:ℝ≥0∞))
  let η := μ.withDensity (fun x=>(w x:ℝ≥0∞))
  let r := p/(p-1)
  let U := actualDoobMax ν filt F N
  let V := actualDoobMax η filt G N
  let f := fun x=>ENNReal.ofReal (U x*(σ x:ℝ)^(1/p))
  let g := fun x=>ENNReal.ofReal (V x*(w x:ℝ)^(1/r))
  have hp0 : 0<p := by linarith
  have hr : 1<r := by
    dsimp [r]
    exact (lt_div_iff₀ (sub_pos.mpr hp)).2 (by linarith)
  have hr0 : 0<r := by linarith
  have hpq : p.HolderConjugate r := Real.HolderConjugate.conjExponent hp
  have hU := actualDoobMax_nonneg ν filt F N
  have hV := actualDoobMax_nonneg η filt G N
  have hUm := actualDoobMax_measurable ν filt F N
  have hVm := actualDoobMax_measurable η filt G N
  have hfm : Measurable f := ENNReal.measurable_ofReal.comp (hUm.mul (hσ.coe_nnreal_real.pow_const _))
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp (hVm.mul (hw.coe_nnreal_real.pow_const _))
  have hsplit (x : Ω) : (σ x:ℝ)^(1/p)*(w x:ℝ)^(1/r)=(σ x:ℝ)^(2-p) := by
    have hσx : 0<(σ x:ℝ) := by exact_mod_cast hσp x
    rw [hdual,←Real.rpow_mul hσx.le,←Real.rpow_add hσx]
    congr 1
    dsimp [r]
    field_simp <;> ring
  have hfg : (fun x=>ENNReal.ofReal (U x*V x*(σ x:ℝ)^(2-p)))=f*g := by
    funext x
    change _=ENNReal.ofReal (U x*(σ x:ℝ)^(1/p))*ENNReal.ofReal (V x*(w x:ℝ)^(1/r))
    rw [←ENNReal.ofReal_mul (mul_nonneg (hU x) (Real.rpow_nonneg (σ x).coe_nonneg _))]
    congr 1
    rw [←hsplit]
    ring
  have hfp : (∫⁻ x,f x^p ∂μ)=∫⁻ x,ENNReal.ofReal (U x^p) ∂ν := by
    change _=∫⁻ x,ENNReal.ofReal (U x^p) ∂μ.withDensity (fun x=>(σ x:ℝ≥0∞))
    rw [lintegral_withDensity_eq_lintegral_mul μ (f:=fun x=>(σ x:ℝ≥0∞))
      (g:=fun x=>ENNReal.ofReal (U x^p)) hσ.coe_nnreal_ennreal (ENNReal.measurable_ofReal.comp (hUm.pow_const p))]
    apply lintegral_congr
    intro x
    change ENNReal.ofReal (U x*(σ x:ℝ)^(1/p))^p=(σ x:ℝ≥0∞)*ENNReal.ofReal (U x^p)
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hU x) (Real.rpow_nonneg (σ x).coe_nonneg _)) hp0.le,
      Real.mul_rpow (hU x) (Real.rpow_nonneg (σ x).coe_nonneg _),←Real.rpow_mul (σ x).coe_nonneg,
      show 1/p*p=1 by field_simp,Real.rpow_one,ENNReal.ofReal_mul (Real.rpow_nonneg (hU x) _),
      ENNReal.ofReal_coe_nnreal,mul_comm]
  have hgr : (∫⁻ x,g x^r ∂μ)=∫⁻ x,ENNReal.ofReal (V x^r) ∂η := by
    change _=∫⁻ x,ENNReal.ofReal (V x^r) ∂μ.withDensity (fun x=>(w x:ℝ≥0∞))
    rw [lintegral_withDensity_eq_lintegral_mul μ (f:=fun x=>(w x:ℝ≥0∞))
      (g:=fun x=>ENNReal.ofReal (V x^r)) hw.coe_nnreal_ennreal (ENNReal.measurable_ofReal.comp (hVm.pow_const r))]
    apply lintegral_congr
    intro x
    change ENNReal.ofReal (V x*(w x:ℝ)^(1/r))^r=(w x:ℝ≥0∞)*ENNReal.ofReal (V x^r)
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (hV x) (Real.rpow_nonneg (w x).coe_nonneg _)) hr0.le,
      Real.mul_rpow (hV x) (Real.rpow_nonneg (w x).coe_nonneg _),←Real.rpow_mul (w x).coe_nonneg,
      show 1/r*r=1 by field_simp,Real.rpow_one,ENNReal.ofReal_mul (Real.rpow_nonneg (hV x) _),
      ENNReal.ofReal_coe_nnreal,mul_comm]
  change (∫⁻ x,ENNReal.ofReal (U x*V x*(σ x:ℝ)^(2-p)) ∂μ)≤_
  rw [hfg]
  apply (ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hfm.aemeasurable hgm.aemeasurable).trans
  rw [hfp,hgr]
  exact mul_le_mul'
    (ENNReal.rpow_le_rpow (actual_doob_strong_rpow ν filt F hF hFm hFn N hp) (by positivity))
    (ENNReal.rpow_le_rpow (actual_doob_strong_rpow η filt G hG hGm hGn N hr) (by positivity))

end
end R256.Actual
