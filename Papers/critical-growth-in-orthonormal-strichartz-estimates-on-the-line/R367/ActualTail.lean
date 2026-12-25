import R367.ActualPairingBound
import R367.ActualNever
namespace R367
open MeasureTheory Set Filter Finset
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1000000

def tailRatio : ℝ≥0∞ := (2:ℝ≥0∞)^(-(1/2:ℝ))
lemma tailRatio_lt_one : tailRatio < 1 :=
  ENNReal.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)

def tailBudget {w : ℝ→ℝ} (D : ℝ) (m : ℕ) : ℝ≥0∞ :=
  ((blockBound (w:=w) D m)^(1/2:ℝ)) * (1-tailRatio)⁻¹

lemma blockBound_half_shift {w : ℝ→ℝ} (D : ℝ) (m k : ℕ) :
    (blockBound (w:=w) D (m+k))^(1/2:ℝ) =
      (blockBound (w:=w) D m)^(1/2:ℝ) * tailRatio^k := by
  unfold blockBound tailRatio
  rw [pow_add,div_eq_mul_inv (a:=(timeEnergy w) univ),ENNReal.mul_inv (by simp) (by simp),
    div_eq_mul_inv (a:=(timeEnergy w) univ)]
  -- normalize the remaining product grouping before raising to half-power.
  have hh : ENNReal.ofReal (D^2) * ENNReal.ofReal (Real.pi/2) *
       ((timeEnergy w) univ * (((2:ℝ≥0∞)^m)⁻¹ * ((2:ℝ≥0∞)^k)⁻¹)) =
     (ENNReal.ofReal (D^2) * ENNReal.ofReal (Real.pi/2) *
       ((timeEnergy w) univ * ((2:ℝ≥0∞)^m)⁻¹)) * ((2:ℝ≥0∞)^k)⁻¹ := by ac_rfl
  rw [hh,ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  congr 1
  rw [ENNReal.inv_pow,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,
    ← ENNReal.rpow_neg_one,← ENNReal.rpow_mul,← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  congr 1
  ring

universe u
variable {X : Type u} [MeasurableSpace X]
variable (σ : Measure X) [SFinite σ] (T : X→ℝ)
variable {w : ℝ→ℝ} [IsFiniteMeasure (timeEnergy w)]
variable (D : ℝ) (K : X×X→ℂ)

/-- Actual diagonal-cell remainder pairing bound. No Hardy--Littlewood--Sobolev
constant or operator bound is assumed; the sum of subsequent cut interactions
is geometric. -/
theorem tail_pairing_bound (hT : Measurable T) (hw : Measurable w) (hw0 : ∀ t,0≤w t)
    (hMarginal : Measure.map T σ = timeWeight w) (hK : Measurable K)
    (hdom : ∀ z:X×X,T z.1≠T z.2→‖K z‖^2≤D^2*|T z.2-T z.1|⁻¹)
    (g : X→ℂ) (hg : Measurable g) (hg2 : (∫⁻ z,‖g z‖ₑ^2 ∂σ)≠⊤) (m : ℕ) :
    (∫⁻ z in pairSame (timeEnergy w) T m,‖K z‖ₑ*(‖g z.1‖ₑ*‖g z.2‖ₑ) ∂σ.prod σ) ≤
      tailBudget (w:=w) D m * (∫⁻ z,‖g z‖ₑ^2 ∂σ) := by
  let μ := timeEnergy w
  let A (z:X×X) := ‖K z‖ₑ*(‖g z.1‖ₑ*‖g z.2‖ₑ)
  let E := ∫⁻ z,‖g z‖ₑ^2 ∂σ
  change (∫⁻ z in pairSame μ T m,A z ∂σ.prod σ) ≤ tailBudget (w:=w) D m * E
  rw [same_eq_never_or_split]
  have hzero := never_weighted_zero σ T hT hw hw0 hMarginal
  have h0 : (∫⁻ z in pairNever μ T,A z ∂σ.prod σ) = 0 := by
    rw [Measure.restrict_eq_zero.2 hzero,lintegral_zero_measure]
  calc
    _ ≤ (∫⁻ z in pairNever μ T,A z ∂σ.prod σ) +
            (∫⁻ z in ⋃ k, pairSplit μ T (m+k), A z ∂σ.prod σ) :=
      lintegral_union_le A _ _
    _ = _ := by rw [h0,zero_add]
    _ ≤ ∑' k : ℕ, ∫⁻ z in pairSplit μ T (m+k), A z ∂σ.prod σ :=
      lintegral_iUnion_le _ A
    _ ≤ ∑' k : ℕ, ((blockBound (w:=w) D (m+k))^(1/2:ℝ))*E := by
      exact ENNReal.tsum_le_tsum fun k=>level_pair_bound σ T D K hT hw hw0 hMarginal hK hdom g hg hg2 (m+k)
    _ = _ := by
      simp_rw [blockBound_half_shift,mul_assoc]
      rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right,ENNReal.tsum_geometric,tailBudget]
      ac_rfl

end
end R367
