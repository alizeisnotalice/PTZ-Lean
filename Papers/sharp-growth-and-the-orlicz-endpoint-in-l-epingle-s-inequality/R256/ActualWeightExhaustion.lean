import R256.ActualWeightedCritical

/-! Actual F0 weight exhaustion for arbitrary positive finite-valued
dual weights, not presumed globally integrable. The extended positive
conditional means identify the true finite restrictions. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal NNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1000000
variable {Ω : Type*} [m0 : MeasurableSpace Ω]

theorem actual_positiveCondExp_strict_pos (μ : Measure Ω) [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m0) (w : Ω→ℝ≥0) (hw : Measurable[m0] w)
    (hwp : ∀ x,0<w x) :
    ∀ᵐ x ∂μ,0<@positiveCondExp Ω m0 μ m (fun x=>(w x:ℝ≥0∞)) x := by
  let f := truncWeight (fun x=>(w x:ℝ≥0∞)) 1
  have hfi := @truncWeight_integrable Ω m0 μ _ _ hw.coe_nnreal_ennreal 1
  have hf0 (x:Ω) : 0<f x := by
    dsimp [f,truncWeight]; rw [Nat.cast_one]
    apply ENNReal.toReal_pos (ne_of_gt (lt_min (by exact_mod_cast hwp x) (by norm_num)))
    exact ne_of_lt ((min_le_right _ _).trans_lt (by norm_num : (1:ℝ≥0∞)<⊤))
  have H := actual_condExp_masked_pos μ hm univ MeasurableSet.univ f hf0 hfi
  filter_upwards [H] with x hx
  have H' : 0<μ[f|m] x := by
    apply (show 0<μ[univ.indicator (fun _=>1:Ω→ℝ)|m] x→0<μ[f|m] x from by simpa [indicator_univ] using hx)
    simp [indicator_univ,condExp_const hm (1:ℝ)]
  exact (ENNReal.ofReal_pos.mpr H').trans_le (le_iSup (fun n=>ENNReal.ofReal (μ[truncWeight (fun x=>(w x:ℝ≥0∞)) n|m] x)) 1)

theorem actual_Ap_finite_means (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (σ w : Ω→ℝ≥0) (hσ : Measurable σ) (hw : Measurable w)
    (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    {p Q : ℝ} (hp : 1<p) (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp : actualAp p μ filt (fun x=>(w x:ℝ≥0∞))≤ENNReal.ofReal Q)
    (k : ℕ) :
    ∀ᵐ x ∂μ,positiveCondExp μ (filt k) (fun x=>(w x:ℝ≥0∞)) x≠⊤ ∧
      positiveCondExp μ (filt k) (fun x=>(σ x:ℝ≥0∞)) x≠⊤ := by
  let W := positiveCondExp μ (filt k) (fun x=>(w x:ℝ≥0∞))
  let S := positiveCondExp μ (filt k) (fun x=>(σ x:ℝ≥0∞))
  have hc : essSup (fun x=>W x*(S x)^(p-1)) μ≤ENNReal.ofReal Q := by
    unfold actualAp at hAp
    rw [actual_dualWeight_finite_eq p hp σ w hσp hwp hdual] at hAp
    exact (le_iSup (fun k=>essSup (fun x=>positiveCondExp μ (filt k) (fun x=>(w x:ℝ≥0∞)) x*
      (positiveCondExp μ (filt k) (fun x=>(σ x:ℝ≥0∞)) x)^(p-1)) μ) k).trans hAp
  have H := (ENNReal.ae_le_essSup (μ:=μ) (fun x=>W x*(S x)^(p-1))).mono (fun x hx=>hx.trans hc)
  have hS := actual_positiveCondExp_strict_pos μ (filt.le k) σ hσ hσp
  have hW := actual_positiveCondExp_strict_pos μ (filt.le k) w hw hwp
  filter_upwards [H,hS,hW] with x hx hs hw'
  change W x*S x^(p-1)≤ENNReal.ofReal Q at hx
  change 0<S x at hs
  change 0<W x at hw'
  constructor
  · intro he
    change W x=⊤ at he
    rw [he,ENNReal.top_mul (ne_of_gt (ENNReal.rpow_pos_of_nonneg hs (by linarith)))] at hx
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hx)
  · intro he
    change S x=⊤ at he
    rw [he,ENNReal.top_rpow_of_pos (sub_pos.mpr hp),ENNReal.mul_top hw'.ne'] at hx
    exact ENNReal.ofReal_ne_top (top_le_iff.mp hx)

def actualWeightGate (μ : Measure Ω) (filt : Filtration ℕ m0) (σ w : Ω→ℝ≥0) (N : ℕ) : Set Ω :=
  {x|positiveCondExp μ (filt 0) (fun x=>(σ x:ℝ≥0∞)) x≤(N:ℝ≥0∞)}∩
  {x|positiveCondExp μ (filt 0) (fun x=>(w x:ℝ≥0∞)) x≤(N:ℝ≥0∞)}

theorem actualWeightGate_measurable (μ : Measure Ω) (filt : Filtration ℕ m0)
    (σ w : Ω→ℝ≥0) (N : ℕ) : MeasurableSet[filt 0] (actualWeightGate μ filt σ w N) :=
  (measurableSet_le (measurable_positiveCondExp μ (filt 0) _) measurable_const).inter
  (measurableSet_le (measurable_positiveCondExp μ (filt 0) _) measurable_const)

theorem actualWeightGate_mono (μ : Measure Ω) (filt : Filtration ℕ m0) (σ w : Ω→ℝ≥0) :
    Monotone (actualWeightGate μ filt σ w) := by
  intro N M hNM x hx
  have H : (N:ℝ≥0∞)≤(M:ℝ≥0∞) := by exact_mod_cast hNM
  exact ⟨hx.1.trans H,hx.2.trans H⟩

theorem actualWeightGate_ae_cover (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (σ w : Ω→ℝ≥0) (hσ : Measurable σ) (hw : Measurable w)
    (hσp : ∀ x,0<σ x) (hwp : ∀ x,0<w x)
    {p Q : ℝ} (hp : 1<p) (hdual : ∀ x,(w x:ℝ)=(σ x:ℝ)^(1-p))
    (hAp : actualAp p μ filt (fun x=>(w x:ℝ≥0∞))≤ENNReal.ofReal Q) :
    ∀ᵐ x ∂μ,∃ N:ℕ,x∈actualWeightGate μ filt σ w N := by
  filter_upwards [actual_Ap_finite_means μ filt σ w hσ hw hσp hwp hp hdual hAp 0] with x hx
  let W := positiveCondExp μ (filt 0) (fun x=>(w x:ℝ≥0∞)) x
  let S := positiveCondExp μ (filt 0) (fun x=>(σ x:ℝ≥0∞)) x
  have hw' : W<⨆ n:ℕ,(n:ℝ≥0∞) := by rw [ENNReal.iSup_natCast]; exact lt_top_iff_ne_top.mpr hx.1
  have hs' : S<⨆ n:ℕ,(n:ℝ≥0∞) := by rw [ENNReal.iSup_natCast]; exact lt_top_iff_ne_top.mpr hx.2
  obtain ⟨n,hn⟩ := lt_iSup_iff.1 hw'
  obtain ⟨k,hk⟩ := lt_iSup_iff.1 hs'
  exact ⟨max n k,⟨hk.le.trans (by exact_mod_cast le_max_right n k),hn.le.trans (by exact_mod_cast le_max_left n k)⟩⟩

theorem actual_integrable_weight_on_gate (μ : Measure Ω) [IsFiniteMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m0) (A : Set Ω) (hA : MeasurableSet[m] A)
    (w : Ω→ℝ≥0) (hw : Measurable[m0] w) (N : ℕ)
    (hgate : ∀ x∈A,@positiveCondExp Ω m0 μ m (fun x=>(w x:ℝ≥0∞)) x≤N) :
    Integrable (fun x=>(w x:ℝ)) (μ.restrict A) := by
  refine ⟨hw.coe_nnreal_real.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (fun x=>(w x).coe_nonneg))]
  simp_rw [ENNReal.ofReal_coe_nnreal]
  rw [←@positiveCondExp_setLIntegral Ω m0 μ _ m hm _ hw.coe_nnreal_ennreal A hA]
  calc
    _ ≤ ∫⁻ _ in A,(N:ℝ≥0∞) ∂μ := by
      apply setLIntegral_mono' (hm _ hA)
      exact hgate
    _ < ⊤ := by rw [lintegral_const]; exact ENNReal.mul_lt_top (by simp) (measure_lt_top _ _)

theorem actual_positiveCondExp_restrict (μ : Measure Ω) [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    (hm : m ≤ m0) (A : Set Ω) (hA : MeasurableSet[m] A) (w : Ω→ℝ≥0∞) (hw : Measurable[m0] w) :
    @positiveCondExp Ω m0 (μ.restrict A) m w=ᵐ[μ.restrict A] @positiveCondExp Ω m0 μ m w := by
  have H (n:ℕ) := condExp_restrict_ae_eq_restrict hm hA (@truncWeight_integrable Ω m0 μ _ w hw n)
  filter_upwards [ae_all_iff.mpr H] with x hx
  unfold positiveCondExp
  simp_rw [hx]

theorem actual_Ap_restrict_le (μ : Measure Ω) [IsFiniteMeasure μ] (filt : Filtration ℕ m0)
    (A : Set Ω) (hA : MeasurableSet[filt 0] A) (w : Ω→ℝ≥0∞) (hw : Measurable w)
    (p:ℝ) : actualAp p (μ.restrict A) filt w≤actualAp p μ filt w := by
  unfold actualAp
  apply iSup_le
  intro k
  have hW := actual_positiveCondExp_restrict μ (filt.le k) A ((filt.mono (Nat.zero_le k)) _ hA) w hw
  have hD := actual_positiveCondExp_restrict μ (filt.le k) A ((filt.mono (Nat.zero_le k)) _ hA)
    (dualWeight p w) (hw.pow_const _)
  apply essSup_le_of_ae_le
  have H := ENNReal.ae_le_essSup (μ:=μ) (fun x=>positiveCondExp μ (filt k) w x*
      (positiveCondExp μ (filt k) (dualWeight p w) x)^(p-1))
  filter_upwards [hW,hD,ae_restrict_of_ae H] with x hw' hd' hx
  rw [hw',hd']
  exact hx.trans (le_iSup (fun t=>essSup (fun x=>positiveCondExp μ (filt t) w x*
    (positiveCondExp μ (filt t) (dualWeight p w) x)^(p-1)) μ) k)

end
end R256.Actual
