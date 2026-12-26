import R256.ActualCriticalMain

/-! The original a.e. positive finite weight, not a stronger everywhere
positive or finite-integrable assumption. True A_p congruence and
original weighted measure are preserved by the representative. -/
namespace R256.Actual
open Set MeasureTheory Filter TopologicalSpace
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000
variable {Ω:Type*} [m0:MeasurableSpace Ω]

theorem positiveCondExp_congr_ae (μ:Measure Ω) (m:MeasurableSpace Ω)
    (v w:Ω→ℝ≥0∞) (h:v=ᵐ[μ] w) :
    @positiveCondExp Ω m0 μ m v=ᵐ[μ] @positiveCondExp Ω m0 μ m w := by
  have hN (n:ℕ) : μ[truncWeight v n|m]=ᵐ[μ] μ[truncWeight w n|m] :=
    condExp_congr_ae (h.mono (fun x hx=>by simp [truncWeight,hx]))
  filter_upwards [ae_all_iff.mpr hN] with x hx
  unfold positiveCondExp
  simp_rw [hx]

theorem actualAp_congr_ae (p:ℝ) (μ:Measure Ω) (filt:Filtration ℕ m0)
    (v w:Ω→ℝ≥0∞) (h:v=ᵐ[μ] w) : actualAp p μ filt v=actualAp p μ filt w := by
  unfold actualAp
  congr 1
  funext k
  apply essSup_congr_ae
  have hdual : dualWeight p v=ᵐ[μ] dualWeight p w := h.mono (fun x hx=>by simp [dualWeight,hx])
  filter_upwards [positiveCondExp_congr_ae μ (filt k) v w h,
    positiveCondExp_congr_ae μ (filt k) _ _ hdual] with x hh hh'
  rw [hh,hh']

theorem actual_weight_representative (μ:Measure Ω) (w:Ω→ℝ≥0∞)
    (hw:AEMeasurable w μ) (hpos:∀ᵐ x ∂μ,0<w x ∧ w x≠⊤) :
    ∃ v:Ω→ℝ≥0,Measurable v ∧ (∀ x,0<v x) ∧
      (fun x=>(v x:ℝ≥0∞))=ᵐ[μ] w := by
  let z:=hw.mk w
  have hz:Measurable z := hw.measurable_mk
  let A := {x|0<z x ∧ z x≠⊤}
  have htop : MeasurableSet {x|z x=⊤} := hz (measurableSet_singleton _)
  have hAm : MeasurableSet A := (measurableSet_lt measurable_const hz).inter htop.compl
  let v:=fun x=>if x∈A then (z x).toNNReal else 1
  refine ⟨v,Measurable.ite hAm hz.ennreal_toNNReal measurable_const,?_,?_⟩
  · intro x
    by_cases h:x∈A
    · have hh := h.2
      change 0 < (if x∈A then (z x).toNNReal else (1:ℝ≥0))
      rw [if_pos h]
      have H : ((z x).toNNReal:ℝ≥0∞)=z x := ENNReal.coe_toNNReal hh
      exact ENNReal.coe_pos.mp (by rw [H]; exact h.1)
    · simp [v,h]
  · filter_upwards [hpos,hw.ae_eq_mk] with x hx he
    change w x=z x at he
    have hA:x∈A := by change 0<z x ∧ z x≠⊤; rwa [←he]
    change (↑(if x∈A then (z x).toNNReal else 1):ℝ≥0∞)=w x
    rw [if_pos hA,ENNReal.coe_toNNReal hA.2,←he]

theorem actualSparseFactor_power (p Q:ℝ) (hp:1<p) (hQ:0≤Q) :
    actualSparseFactor p Q=actualSparseFactor p 1*ENNReal.ofReal (Q^gammaP p) := by
  unfold actualSparseFactor actualSparseApScale gammaP
  split_ifs with hh
  · have ha : 1/(p-1)≤1 := (div_le_iff₀ (by linarith : 0<p-1)).mpr (by linarith)
    rw [max_eq_left ha,Real.rpow_one]
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _),mul_one]
    ac_rfl
  · have ha : 1≤1/(p-1) := (le_div_iff₀ (by linarith : 0<p-1)).mpr (by linarith)
    rw [max_eq_right ha,Real.one_rpow,mul_one,ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
    ac_rfl

theorem actualCriticalStrongFactor_power (p Q:ℝ) (hp:1<p) (hQ:0≤Q) :
    actualCriticalStrongFactor p Q=actualCriticalStrongFactor p 1*ENNReal.ofReal (Q^gammaP p) := by
  unfold actualCriticalStrongFactor
  rw [actualSparseFactor_power p Q hp hQ,mul_assoc]

variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_weighted_critical_ae (μ:Measure Ω) [IsFiniteMeasure μ]
    (filt:Filtration ℕ m0) {p Q:ℝ} (hp:1<p) (hQ:0≤Q)
    (w:Ω→ℝ≥0∞) (hw:AEMeasurable w μ) (hwp:∀ᵐ x ∂μ,0<w x ∧ w x≠⊤)
    (hAp:actualAp p μ filt w≤ENNReal.ofReal Q) (f:Ω→H) (hf:Integrable f μ)
    (hfLp:(∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity w)≠⊤) :
    (∫⁻ x,(variationLux orliczPsi (fun k=>μ[f|filt k] x))^p ∂μ.withDensity w)^(1/p)≤
      actualCriticalStrongFactor p 1*ENNReal.ofReal (Q^gammaP p)*
        (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity w)^(1/p) := by
  obtain ⟨v,hv,hvp,hvw⟩:=actual_weight_representative μ w hw hwp
  let σ:=fun x=> (v x)^(-(1/(p-1)))
  have hσ : Measurable σ := by
    have H : (fun x=>(σ x:ℝ)) = (fun x=>(v x:ℝ)^(-(1/(p-1)))) :=
      funext (fun x=>NNReal.coe_rpow _ _)
    exact (measurable_coe_nnreal_real_iff).mp (H ▸ hv.coe_nnreal_real.pow_const _)
  have hσp : ∀ x,0<σ x := fun x=>NNReal.rpow_pos (hvp x)
  have hd : ∀ x,(v x:ℝ)=(σ x:ℝ)^(1-p) := by
    intro x
    change (v x:ℝ)=((v x:ℝ)^(-(1/(p-1))))^(1-p)
    rw [←Real.rpow_mul (NNReal.coe_nonneg _),
      show -(1/(p-1))*(1-p)=1 by field_simp [show p-1≠0 by linarith] <;> ring]
    exact (Real.rpow_one _).symm
  have hA' := (le_of_eq (actualAp_congr_ae p μ filt _ w hvw)).trans hAp
  have hμ := withDensity_congr_ae hvw
  have h := actual_weighted_critical_integrable μ filt hp hQ σ v hσ hv hσp hvp hd hA' f hf (by rwa [hμ])
  rwa [hμ,actualCriticalStrongFactor_power p Q hp hQ] at h

theorem actual_weighted_r_ae (μ:Measure Ω) [IsFiniteMeasure μ]
    (filt:Filtration ℕ m0) {p Q r:ℝ} (hr:2<r) (hp:1<p) (hQ:0≤Q)
    (w:Ω→ℝ≥0∞) (hw:AEMeasurable w μ) (hwp:∀ᵐ x ∂μ,0<w x ∧ w x≠⊤)
    (hAp:actualAp p μ filt w≤ENNReal.ofReal Q) (f:Ω→H) (hf:Integrable f μ)
    (hfLp:(∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity w)≠⊤) :
    (∫⁻ x,(variationR r (fun k=>μ[f|filt k] x))^p ∂μ.withDensity w)^(1/p)≤
      ENNReal.ofReal (allGrowthC*growthA r)*(actualCriticalStrongFactor p 1*ENNReal.ofReal (Q^gammaP p)*
        (∫⁻ x,ENNReal.ofReal (‖f x‖^p) ∂μ.withDensity w)^(1/p)) := by
  obtain ⟨v,hv,hvp,hvw⟩:=actual_weight_representative μ w hw hwp
  let σ:=fun x=> (v x)^(-(1/(p-1)))
  have hσ : Measurable σ := by
    have H : (fun x=>(σ x:ℝ)) = (fun x=>(v x:ℝ)^(-(1/(p-1)))) :=
      funext (fun x=>NNReal.coe_rpow _ _)
    exact (measurable_coe_nnreal_real_iff).mp (H ▸ hv.coe_nnreal_real.pow_const _)
  have hσp : ∀ x,0<σ x := fun x=>NNReal.rpow_pos (hvp x)
  have hd : ∀ x,(v x:ℝ)=(σ x:ℝ)^(1-p) := by
    intro x
    change (v x:ℝ)=((v x:ℝ)^(-(1/(p-1))))^(1-p)
    rw [←Real.rpow_mul (NNReal.coe_nonneg _),
      show -(1/(p-1))*(1-p)=1 by field_simp [show p-1≠0 by linarith] <;> ring]
    exact (Real.rpow_one _).symm
  have hA' := (le_of_eq (actualAp_congr_ae p μ filt _ w hvw)).trans hAp
  have hμ := withDensity_congr_ae hvw
  have h := actual_weighted_r_integrable μ filt hr hp hQ σ v hσ hv hσp hvp hd hA' f hf (by rwa [hμ])
  rwa [hμ,actualCriticalStrongFactor_power p Q hp hQ] at h

end
end R256.Actual
