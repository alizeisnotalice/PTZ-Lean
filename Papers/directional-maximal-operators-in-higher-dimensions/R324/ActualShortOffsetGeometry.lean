import R324.ActualOffsetLocalization
import R324.ActualCircularEnergyBudget
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2100000
def shortQReal:ℝ:=(2:ℝ)^(-1/8:ℝ)
lemma shortQReal_pos:0<shortQReal:=by unfold shortQReal;positivity
lemma shortQReal_le_one:shortQReal≤1:=by
  unfold shortQReal
  exact (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)).le
lemma shortQReal_ge_half:(1/2:ℝ)≤shortQReal:=by
  unfold shortQReal
  have h:=Real.rpow_le_rpow_of_exponent_le (by norm_num:1≤(2:ℝ)) (by norm_num:-1≤(-1/8:ℝ))
  simpa [Real.rpow_neg_one] using h

lemma shortQReal_signed_le_distance (j c:ℤ):shortQReal^(j-c)≤(2:ℝ)^dyadicDistance j c:=by
  have hh:=zpow_le_zpow_right_of_le_one₀ shortQReal_pos shortQReal_le_one (dyadicDistance_signed_bounds j c).1
  rw [zpow_neg,zpow_natCast,←inv_pow] at hh
  have hq:shortQReal⁻¹≤2:=by
    have h:=inv_anti₀ (by norm_num:0<(1/2:ℝ)) shortQReal_ge_half
    norm_num at h
    exact h
  exact hh.trans (pow_le_pow_left₀ (inv_nonneg.mpr shortQReal_pos.le) hq _)

def shortOffsetFactor (m:ℕ)(h:ℤ):ℝ≥0∞:=
  if h < 0 then ENNReal.ofReal ((2:ℝ)^h) else
    if h < ((8*m:ℕ):ℤ) then 1 else (2:ℝ≥0∞)^m*ENNReal.ofReal (shortQReal^h)

lemma shortOffsetFactor_nonneg (m:ℕ)(h:ℤ):0≤shortOffsetFactor m h:=bot_le

lemma short_high_envelope_offset_case {h j k:ℤ}(hh:0 ≤ h)(hj:k ≤ j):
    circularEnergyRatio^((j-k).toNat)≤ENNReal.ofReal (shortQReal^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h):=by
  let l:ℕ:=(j-k).toNat
  let d:=dyadicDistance j (k+h)
  have hl:(l:ℤ)=j-k:=Int.toNat_of_nonneg (by omega)
  have hL:shortQReal^l=shortQReal^h*shortQReal^(j-(k+h)):=by
    rw [←zpow_natCast,←zpow_add₀ shortQReal_pos.ne',hl]
    congr 1
    omega
  have hm:shortQReal^l≤shortQReal^h*(2:ℝ)^d:=by
    rw [hL]
    exact mul_le_mul_of_nonneg_left (shortQReal_signed_le_distance j (k+h)) (zpow_nonneg shortQReal_pos.le h)
  have he:=ENNReal.ofReal_le_ofReal hm
  rw [ENNReal.ofReal_pow shortQReal_pos.le,ENNReal.ofReal_mul (zpow_nonneg shortQReal_pos.le h),
    ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat] at he
  exact he

lemma short_high_envelope_offset_other {h j k:ℤ}(hh:0 ≤ h)(hj:j < k):
    1≤ENNReal.ofReal (shortQReal^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h):=by
  let d:=dyadicDistance j (k+h)
  have hd:h ≤ (d:ℤ):=by unfold d dyadicDistance;omega
  have hq:shortQReal^h≥((2:ℝ)⁻¹)^h:=by
    rw [←Int.toNat_of_nonneg hh,zpow_natCast,zpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) (by simpa using shortQReal_ge_half) _
  have hR:1≤shortQReal^h*(2:ℝ)^d:=by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hq (by positivity))
    rw [inv_zpow,←zpow_neg,←zpow_natCast,←zpow_add₀ (by norm_num)]
    exact one_le_zpow₀ (by norm_num) (by omega)
  have he:=ENNReal.ofReal_le_ofReal hR
  rw [ENNReal.ofReal_one,ENNReal.ofReal_mul (zpow_nonneg shortQReal_pos.le h),
    ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat] at he
  exact he

/-- Given true annular low, uniform and high envelopes at center k,
transport to the offset center k+h with at most dyadic linear growth. -/
theorem short_dyadic_envelope_transport (a:ℤ→ℝ≥0∞)(A:ℝ≥0∞)(m:ℕ)(k h j:ℤ)
    (hU:∀j,a j≤A)
    (hL:∀j,j < k→a j≤A*((2:ℝ≥0∞)⁻¹)^((k-j-1).toNat))
    (hR:∀j,k ≤ j→a j≤((2:ℝ≥0∞)^m*A)*circularEnergyRatio^((j-k).toNat)):
    a j≤2*A*shortOffsetFactor m h*(2:ℝ≥0∞)^dyadicDistance j (k+h):=by
  by_cases hNeg:h < 0
  · rw [shortOffsetFactor,if_pos hNeg]
    rw [show 2*A*ENNReal.ofReal ((2:ℝ)^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h)=
      A*(2*ENNReal.ofReal ((2:ℝ)^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h)) by ring]
    by_cases hj:j < k
    · exact (hL j hj).trans (mul_le_mul_left' (low_envelope_offset_case hNeg hj) _)
    · exact (hU j).trans (by simpa only [mul_one] using mul_le_mul_left' (low_envelope_offset_other hNeg (le_of_not_gt hj)) A)
  · have h0:0 ≤ h:=le_of_not_gt hNeg
    rw [shortOffsetFactor,if_neg hNeg]
    by_cases hm:h < ((8*m:ℕ):ℤ)
    · rw [if_pos hm,mul_one]
      refine (hU j).trans ?_
      have h1:1≤(2:ℝ≥0∞)^dyadicDistance j (k+h):=one_le_pow₀ (by norm_num)
      calc
        A≤2*A:=le_mul_of_one_le_left' (by norm_num)
        _≤_:=le_mul_of_one_le_right' h1
    · rw [if_neg hm]
      have hE:2*A*((2:ℝ≥0∞)^m*ENNReal.ofReal (shortQReal^h))*(2:ℝ≥0∞)^dyadicDistance j (k+h)=
        2*(((2:ℝ≥0∞)^m*A)*(ENNReal.ofReal (shortQReal^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h))):=by ring
      rw [hE]
      refine le_trans ?_ (le_mul_of_one_le_left' (by norm_num))
      by_cases hj:k ≤ j
      · exact (hR j hj).trans (mul_le_mul_left' (short_high_envelope_offset_case h0 hj) _)
      · exact (hU j).trans (by
          have hP:1≤(2:ℝ≥0∞)^m:=one_le_pow₀ (by norm_num)
          have hQ:=short_high_envelope_offset_other h0 (lt_of_not_ge hj)
          calc
            A≤(2:ℝ≥0∞)^m*A:=le_mul_of_one_le_left' hP
            _≤_:=le_mul_of_one_le_right' hQ)
end
end R324
