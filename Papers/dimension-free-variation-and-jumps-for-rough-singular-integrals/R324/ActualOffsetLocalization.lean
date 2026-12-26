import R324.ActualOffsetGeometry
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2100000

lemma low_envelope_offset_case {h j k:ℤ}(hh:h < 0)(hj:j < k):
    ((2:ℝ≥0∞)⁻¹)^((k-j-1).toNat)≤2*ENNReal.ofReal ((2:ℝ)^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h):=by
  let l:ℕ:=(k-j-1).toNat
  let d:=dyadicDistance j (k+h)
  have hl:(l:ℤ)=k-j-1:=Int.toNat_of_nonneg (by omega)
  have hL:((2:ℝ)⁻¹)^l=2*(2:ℝ)^h*(2:ℝ)^(j-(k+h)):=by
    rw [inv_pow,←zpow_natCast,←zpow_neg,hl]
    have he:-(k-j-1)=1+h+(j-(k+h)):=by omega
    rw [he,zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_one]
  have hm:((2:ℝ)⁻¹)^l≤2*(2:ℝ)^h*(2:ℝ)^d:=by
    rw [hL]
    exact mul_le_mul_of_nonneg_left (dyadic_signed_le_distance j (k+h)) (by positivity)
  have he:=ENNReal.ofReal_le_ofReal hm
  rw [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat] at he
  exact he

lemma low_envelope_offset_other {h j k:ℤ}(hh:h < 0)(hj:k ≤ j):
    1≤2*ENNReal.ofReal ((2:ℝ)^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h):=by
  let d:=dyadicDistance j (k+h)
  have hd:h+(d:ℤ)≥0:=by unfold d dyadicDistance;omega
  have hR:1≤(2:ℝ)^h*(2:ℝ)^d:=by
    rw [←zpow_natCast,←zpow_add₀ (by norm_num)]
    exact one_le_zpow₀ (by norm_num) hd
  have hm:1≤2*(2:ℝ)^h*(2:ℝ)^d:=by nlinarith only [mul_le_mul_of_nonneg_left hR (by norm_num:0≤(2:ℝ))]
  have he:=ENNReal.ofReal_le_ofReal hm
  rw [ENNReal.ofReal_one,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ)),
    ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat] at he
  exact he

lemma high_envelope_offset_case {h j k:ℤ}(hh:0 ≤ h)(hj:k ≤ j):
    annularHighRatio^((j-k).toNat)≤ENNReal.ofReal (qReal^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h):=by
  let l:ℕ:=(j-k).toNat
  let d:=dyadicDistance j (k+h)
  have hl:(l:ℤ)=j-k:=Int.toNat_of_nonneg (by omega)
  have hL:qReal^l=qReal^h*qReal^(j-(k+h)):=by
    rw [←zpow_natCast,←zpow_add₀ qReal_pos.ne',hl]
    congr 1
    omega
  have hm:qReal^l≤qReal^h*(2:ℝ)^d:=by
    rw [hL]
    exact mul_le_mul_of_nonneg_left (qReal_signed_le_distance j (k+h)) (zpow_nonneg qReal_pos.le h)
  have he:=ENNReal.ofReal_le_ofReal hm
  rw [ENNReal.ofReal_pow qReal_pos.le,ENNReal.ofReal_mul (zpow_nonneg qReal_pos.le h),
    ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat] at he
  exact he

lemma high_envelope_offset_other {h j k:ℤ}(hh:0 ≤ h)(hj:j < k):
    1≤ENNReal.ofReal (qReal^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h):=by
  let d:=dyadicDistance j (k+h)
  have hd:h ≤ (d:ℤ):=by unfold d dyadicDistance;omega
  have hq:qReal^h≥((2:ℝ)⁻¹)^h:=by
    rw [←Int.toNat_of_nonneg hh,zpow_natCast,zpow_natCast]
    exact pow_le_pow_left₀ (by norm_num) (by simpa using qReal_ge_half) _
  have hR:1≤qReal^h*(2:ℝ)^d:=by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hq (by positivity))
    rw [inv_zpow,←zpow_neg,←zpow_natCast,←zpow_add₀ (by norm_num)]
    exact one_le_zpow₀ (by norm_num) (by omega)
  have he:=ENNReal.ofReal_le_ofReal hR
  rw [ENNReal.ofReal_one,ENNReal.ofReal_mul (zpow_nonneg qReal_pos.le h),
    ENNReal.ofReal_pow (by norm_num:0≤(2:ℝ)),ENNReal.ofReal_ofNat] at he
  exact he

/-- Given true annular low, uniform and high envelopes at center k,
transport to the offset center k+h with at most dyadic linear growth. -/
theorem dyadic_envelope_transport (a:ℤ→ℝ≥0∞)(A:ℝ≥0∞)(m:ℕ)(k h j:ℤ)
    (hU:∀j,a j≤A)
    (hL:∀j,j < k→a j≤A*((2:ℝ≥0∞)⁻¹)^((k-j-1).toNat))
    (hR:∀j,k ≤ j→a j≤((2:ℝ≥0∞)^m*A)*annularHighRatio^((j-k).toNat)):
    a j≤2*A*offsetFactor m h*(2:ℝ≥0∞)^dyadicDistance j (k+h):=by
  by_cases hNeg:h < 0
  · rw [offsetFactor,if_pos hNeg]
    rw [show 2*A*ENNReal.ofReal ((2:ℝ)^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h)=
      A*(2*ENNReal.ofReal ((2:ℝ)^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h)) by ring]
    by_cases hj:j < k
    · exact (hL j hj).trans (mul_le_mul_left' (low_envelope_offset_case hNeg hj) _)
    · exact (hU j).trans (by simpa only [mul_one] using mul_le_mul_left' (low_envelope_offset_other hNeg (le_of_not_gt hj)) A)
  · have h0:0 ≤ h:=le_of_not_gt hNeg
    rw [offsetFactor,if_neg hNeg]
    by_cases hm:h < ((3*m:ℕ):ℤ)
    · rw [if_pos hm,mul_one]
      refine (hU j).trans ?_
      have h1:1≤(2:ℝ≥0∞)^dyadicDistance j (k+h):=one_le_pow₀ (by norm_num)
      calc
        A≤2*A:=le_mul_of_one_le_left' (by norm_num)
        _≤_:=le_mul_of_one_le_right' h1
    · rw [if_neg hm]
      have hE:2*A*((2:ℝ≥0∞)^m*ENNReal.ofReal (qReal^h))*(2:ℝ≥0∞)^dyadicDistance j (k+h)=
        2*(((2:ℝ≥0∞)^m*A)*(ENNReal.ofReal (qReal^h)*(2:ℝ≥0∞)^dyadicDistance j (k+h))):=by ring
      rw [hE]
      refine le_trans ?_ (le_mul_of_one_le_left' (by norm_num))
      by_cases hj:k ≤ j
      · exact (hR j hj).trans (mul_le_mul_left' (high_envelope_offset_case h0 hj) _)
      · exact (hU j).trans (by
          have hP:1≤(2:ℝ≥0∞)^m:=one_le_pow₀ (by norm_num)
          have hQ:=high_envelope_offset_other h0 (lt_of_not_ge hj)
          calc
            A≤(2:ℝ≥0∞)^m*A:=le_mul_of_one_le_left' hP
            _≤_:=le_mul_of_one_le_right' hQ)
end
end R324
