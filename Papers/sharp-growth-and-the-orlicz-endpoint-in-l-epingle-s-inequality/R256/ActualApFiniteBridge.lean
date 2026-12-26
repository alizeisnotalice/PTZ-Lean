import R256.ActualSparseFiniteWeight
import R256.ActualWeights

/-! The genuine extended positive conditional expectation used in the
paper agrees with the ordinary Bochner conditional mean on finite
integrable weights. Consequently its actual A_p characteristic controls
the real conditional products used by W6. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped NNReal ENNReal
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]

theorem actual_positiveCondExp_finite_eq (μ : Measure Ω) [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ m0) (w : Ω→ℝ≥0) (hw : Measurable[m0] w) (hwi : Integrable (fun x=>(w x:ℝ)) μ) :
    @positiveCondExp Ω m0 μ m (fun x=>(w x:ℝ≥0∞))=ᵐ[μ]
      fun x=>ENNReal.ofReal (μ[fun x=>(w x:ℝ)|m] x) := by
  let f := fun n=>truncWeight (fun x=>(w x:ℝ≥0∞)) n
  have hfi (n:ℕ) := @truncWeight_integrable Ω m0 μ _ _ hw.coe_nnreal_ennreal n
  have hfle (n:ℕ) (x:Ω) : f n x≤(w x:ℝ) := by
    exact ENNReal.toReal_mono ENNReal.coe_ne_top (min_le_left _ _)
  have hmon (x:Ω) : Monotone (fun n=>f n x) :=
    monotone_nat_of_le_succ (fun n=>truncWeight_mono _ n x)
  have H := actual_condExp_pos_mono_limit μ hm f (fun x=>(w x:ℝ)) hfi hwi
    (fun n x=>ENNReal.toReal_nonneg) (fun x=>(w x).coe_nonneg) hmon hfle
    (Eventually.of_forall (fun x=>by
      change (⨆ n:ℕ,ENNReal.ofReal ((min (w x:ℝ≥0∞) n).toReal))=ENNReal.ofReal (w x:ℝ)
      rw [truncWeight_sup,ENNReal.ofReal_coe_nnreal]))
  exact H

theorem actual_dualWeight_finite_eq (p : ℝ) (hp : 1<p)
    (σ w : Ω→ℝ≥0) (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p)) :
    dualWeight p (fun x=>(w x:ℝ≥0∞))=fun x=>(σ x:ℝ≥0∞) := by
  funext x
  unfold dualWeight
  have H : (1-p)*(-(1/(p-1)))=1 := by field_simp [(sub_pos.mpr hp).ne']
  change (w x:ℝ≥0∞)^(-(1/(p-1)))=(σ x:ℝ≥0∞)
  rw [←ENNReal.ofReal_coe_nnreal (p:=w x),ENNReal.ofReal_rpow_of_pos (by exact_mod_cast hwp x),
    hdual,←Real.rpow_mul (σ x).coe_nonneg,H,Real.rpow_one,ENNReal.ofReal_coe_nnreal]

theorem actual_Ap_finite_conditional (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (σ w : Ω→ℝ≥0) (hσ : Measurable σ) (hw : Measurable w)
    (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    (hσi : Integrable (fun x=>(σ x:ℝ)) μ) (hwi : Integrable (fun x=>(w x:ℝ)) μ)
    {p Q : ℝ} (hp : 1<p) (hQ : 0≤Q) (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp : actualAp p μ filt (fun x=>(w x:ℝ≥0∞))≤ENNReal.ofReal Q) (k : ℕ) :
    ∀ᵐ x ∂μ,μ[fun x=>(w x:ℝ)|filt k] x*(μ[fun x=>(σ x:ℝ)|filt k] x)^(p-1)≤Q := by
  let a := positiveCondExp μ (filt k) (fun x=>(w x:ℝ≥0∞))
  let b := positiveCondExp μ (filt k) (fun x=>(σ x:ℝ≥0∞))
  let W := μ[fun x=>(w x:ℝ)|filt k]
  let S := μ[fun x=>(σ x:ℝ)|filt k]
  have hc : essSup (fun x=>a x*b x^(p-1)) μ ≤ ENNReal.ofReal Q := by
    unfold actualAp at hAp
    rw [actual_dualWeight_finite_eq p hp σ w hσp hwp hdual] at hAp
    exact (le_iSup (fun k=>essSup (fun x=>positiveCondExp μ (filt k) (fun x=>(w x:ℝ≥0∞)) x*
      (positiveCondExp μ (filt k) (fun x=>(σ x:ℝ≥0∞)) x)^(p-1)) μ) k).trans hAp
  have hc' := (ENNReal.ae_le_essSup (μ:=μ) (fun x=>a x*b x^(p-1))).mono (fun x hx=>hx.trans hc)
  have hW := actual_positiveCondExp_finite_eq μ (filt.le k) w hw hwi
  have hS := actual_positiveCondExp_finite_eq μ (filt.le k) σ hσ hσi
  have hW0 : 0≤ᵐ[μ] W := condExp_nonneg (Eventually.of_forall (fun x=>(w x).coe_nonneg))
  have hS0 : 0≤ᵐ[μ] S := condExp_nonneg (Eventually.of_forall (fun x=>(σ x).coe_nonneg))
  filter_upwards [hc',hW,hS,hW0,hS0] with x hx hw' hs' hw0 hs0
  change a x=ENNReal.ofReal (W x) at hw'
  change b x=ENNReal.ofReal (S x) at hs'
  change 0≤W x at hw0
  change 0≤S x at hs0
  change a x*b x^(p-1)≤ENNReal.ofReal Q at hx
  rw [hw',hs',ENNReal.ofReal_rpow_of_nonneg hs0 (by linarith : 0≤p-1),←ENNReal.ofReal_mul hw0] at hx
  exact (ENNReal.ofReal_le_ofReal_iff hQ).1 hx

end
end R256.Actual
