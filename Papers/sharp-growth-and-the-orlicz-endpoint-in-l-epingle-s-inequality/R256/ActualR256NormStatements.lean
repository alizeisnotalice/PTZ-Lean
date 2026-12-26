import R256.ActualCriticalMain
import R256.ActualNorms

/-! Original weak norm normalization and matching strong/weak
Gaussian growth order, as actual Lp and weak-L1 statements. -/
namespace R256.Actual
open Set MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal BigOperators ProbabilityTheory
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1500000
variable {Ω:Type*} [m0:MeasurableSpace Ω]
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [SeparableSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_critical_weakNorm (μ:Measure Ω) [IsFiniteMeasure μ] (filt:Filtration ℕ m0)
    (f:Ω→H) (hf:Integrable f μ) :
    positiveWeakOne μ (fun x=>variationLux orliczPsi (fun k=>μ[f|filt k] x))≤
      ENNReal.ofReal (actualCriticalWeakC*(∫ x,‖f x‖ ∂μ)) := by
  unfold positiveWeakOne
  apply iSup_le
  intro t
  by_cases ht:0<t
  · rw [if_pos ht]
    apply (mul_le_mul_left' (actual_critical_weak μ filt f hf ht) _).trans_eq
    rw [←ENNReal.ofReal_mul ht.le]
    congr 1
    field_simp [ht.ne']
  · rw [if_neg ht]
    exact bot_le

theorem actual_r_weakNorm (μ:Measure Ω) [IsFiniteMeasure μ] (filt:Filtration ℕ m0)
    (f:Ω→H) (hf:Integrable f μ) {r:ℝ} (hr:2<r) :
    positiveWeakOne μ (fun x=>variationR r (fun k=>μ[f|filt k] x))≤
      ENNReal.ofReal (actualCriticalWeakC*allGrowthC*growthA r*(∫ x,‖f x‖ ∂μ)) := by
  unfold positiveWeakOne
  apply iSup_le
  intro t
  by_cases ht:0<t
  · rw [if_pos ht]
    apply (mul_le_mul_left' (actual_r_weak μ filt f hf hr ht) _).trans_eq
    rw [←ENNReal.ofReal_mul ht.le]
    congr 1
    field_simp [ht.ne']
  · rw [if_neg ht]
    exact bot_le

def gaussianGrowthLowerC (p:ℝ) : ℝ :=
  1/(64*(1+(eLpNorm id (ENNReal.ofReal p) (gaussianReal 0 1)).toReal))

theorem gaussianGrowthLowerC_pos (p:ℝ) : 0<gaussianGrowthLowerC p := by
  unfold gaussianGrowthLowerC
  positivity

theorem actual_gaussian_growth_scaled_input (N:ℕ) (p:ℝ) (r:ℝ) (hr:2<r) :
    ENNReal.ofReal (gaussianGrowthLowerC p*growthA r)*
      eLpNorm (gPartial N N) (ENNReal.ofReal p) (gMeasure N 1)≤
      ENNReal.ofReal (Real.sqrt (N:ℝ)*growthA r/64) := by
  let P:=eLpNorm id (ENNReal.ofReal p) (gaussianReal 0 1)
  let A:=Real.sqrt (N:ℝ)
  have hP:P≠⊤ := (memLp_id_gaussianReal' (μ:=0) (v:=1) _ ENNReal.ofReal_ne_top).2.ne
  have hA:0≤A := Real.sqrt_nonneg _
  have hC:=gaussianGrowthLowerC_pos p
  have hG:=growthA_pos hr
  have he : gaussianGrowthLowerC p*P.toReal≤1/64 := by
    unfold gaussianGrowthLowerC
    change (1/(64*(1+P.toReal)))*P.toReal≤1/64
    have hden : 0<64*(1+P.toReal) := by positivity
    rw [div_mul_eq_mul_div,one_mul]
    apply (div_le_iff₀ hden).mpr
    linarith
  rw [gaussian_terminal_eLpNorm]
  change ENNReal.ofReal (gaussianGrowthLowerC p*growthA r)*(ENNReal.ofReal A*P)≤ENNReal.ofReal (A*growthA r/64)
  rw [←ENNReal.ofReal_toReal hP,←ENNReal.ofReal_mul hA,
    ←ENNReal.ofReal_mul (mul_nonneg hC.le hG.le)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _=(gaussianGrowthLowerC p*P.toReal)*(A*growthA r) := by ring
    _≤(1/64)*(A*growthA r) := mul_le_mul_of_nonneg_right he (mul_nonneg hA hG.le)
    _=_ := by ring

theorem actual_gaussian_growth_norm_lower (r p:ℝ) (hr:2<r) (hp:1≤p)
    (hnear:Real.exp 16+201≤1/(r-2)) :
    let J:=Nat.floor (1/(r-2))
    let N:=2^J
    ENNReal.ofReal (gaussianGrowthLowerC p*growthA r)*
      eLpNorm (gPartial N N) (ENNReal.ofReal p) (gMeasure N 1)≤
        positiveStrongNorm p (gMeasure N 1)
          (fun x=>variationR r (actualConditionalPath (gMeasure N 1) (gFiltration N) (gPartial N N) x)) ∧
    ENNReal.ofReal (gaussianGrowthLowerC 1*growthA r)*
      eLpNorm (gPartial N N) 1 (gMeasure N 1)≤
        positiveWeakOne (gMeasure N 1)
          (fun x=>variationR r (actualConditionalPath (gMeasure N 1) (gFiltration N) (gPartial N N) x)) := by
  dsimp only
  let N:ℕ:=2^(Nat.floor (1/(r-2)))
  let μ:=gMeasure N 1
  let A:=Real.sqrt (N:ℝ)*growthA r/16
  have hA:0<A := by dsimp [A,N]; exact div_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) (growthA_pos hr)) (by norm_num)
  have hprob := actual_gaussian_lower_growth r hr hnear
  let V:=fun x=>variationR r (actualConditionalPath μ (gFiltration N) (gPartial N N) x)
  have hprob' : (1/2:ℝ≥0∞)≤μ {x|ENNReal.ofReal A≤V x} := hprob
  have hS := strong_norm_half_event (measurable_actualVariationR μ (gFiltration N) r (gPartial N N)) p hp hprob'
  have hW := weak_norm_half_event hA hprob'
  constructor
  · apply (actual_gaussian_growth_scaled_input N p r hr).trans
    apply le_trans ?_ hS
    rw [←ENNReal.ofReal_ofNat 2,←ENNReal.ofReal_one,←ENNReal.ofReal_div_of_pos (by norm_num),
      ←ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [A]
    nlinarith [Real.sqrt_nonneg (N:ℝ),growthA_nonneg hr,mul_nonneg (Real.sqrt_nonneg (N:ℝ)) (growthA_nonneg hr)]
  · have H:=actual_gaussian_growth_scaled_input N 1 r hr
    rw [ENNReal.ofReal_one] at H
    have he : ENNReal.ofReal (Real.sqrt (N:ℝ)*growthA r/64)=ENNReal.ofReal (A/4) := by congr 1; dsimp [A]; ring
    rw [he] at H
    exact H.trans hW

end
end R256.Actual
