import R324.ActualGaussianDyadicSymbol
namespace R324
open MeasureTheory Set Filter Complex Real Finset
open scoped ENNReal NNReal Topology Classical ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 1700000

lemma dyadicDistance_signed_bounds (j c:ℤ):
    -(dyadicDistance j c:ℤ)≤j-c ∧ j-c≤(dyadicDistance j c:ℤ):=by unfold dyadicDistance;omega
lemma dyadic_signed_le_distance (j c:ℤ):(2:ℝ)^(j-c)≤(2:ℝ)^dyadicDistance j c:=by
  rw [←zpow_natCast]
  exact zpow_le_zpow_right₀ (by norm_num) (dyadicDistance_signed_bounds j c).2
lemma dyadic_signed_ge_distance (j c:ℤ):((2:ℝ)^dyadicDistance j c)⁻¹≤(2:ℝ)^(j-c):=by
  rw [←zpow_natCast,←zpow_neg]
  exact zpow_le_zpow_right₀ (by norm_num) (dyadicDistance_signed_bounds j c).1

def qReal:ℝ:=(2:ℝ)^(-1/3:ℝ)
lemma qReal_pos:0<qReal:=by unfold qReal;positivity
lemma qReal_le_one:qReal≤1:=by
  unfold qReal
  exact (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)).le
lemma qReal_ge_half:(1/2:ℝ)≤qReal:=by
  unfold qReal
  have h:=Real.rpow_le_rpow_of_exponent_le (by norm_num:1≤(2:ℝ)) (by norm_num:-1≤(-1/3:ℝ))
  simpa [Real.rpow_neg_one] using h

lemma qReal_signed_le_distance (j c:ℤ):qReal^(j-c)≤(2:ℝ)^dyadicDistance j c:=by
  have hh:=zpow_le_zpow_right_of_le_one₀ qReal_pos qReal_le_one (dyadicDistance_signed_bounds j c).1
  rw [zpow_neg,zpow_natCast,←inv_pow] at hh
  have hq:qReal⁻¹≤2:=by
    have h:=inv_anti₀ (by norm_num:0<(1/2:ℝ)) qReal_ge_half
    norm_num at h
    exact h
  exact hh.trans (pow_le_pow_left₀ (inv_nonneg.mpr qReal_pos.le) hq _)

def offsetFactor (m:ℕ)(h:ℤ):ℝ≥0∞:=
  if h < 0 then ENNReal.ofReal ((2:ℝ)^h) else
    if h < ((3*m:ℕ):ℤ) then 1 else (2:ℝ≥0∞)^m*ENNReal.ofReal (qReal^h)

lemma offsetFactor_nonneg (m:ℕ)(h:ℤ):0≤offsetFactor m h:=bot_le

theorem offsetFactor_sum (m:ℕ)(S:Finset ℤ):
    ∑h∈S,offsetFactor m h≤2+((3*m:ℕ):ℝ≥0∞)+(1-annularHighRatio)⁻¹:=by
  have h:=dyadic_middle_budget (offsetFactor m) S 0 (3*m) 1 annularHighRatio
  simp only [mul_one,one_mul] at h
  apply h
  · intro j hj
    unfold offsetFactor
    rw [if_pos hj]
    have hN:((0-j-1).toNat:ℤ)= -j-1:=by
      have hh:=Int.toNat_of_nonneg (show 0 ≤ 0-j-1 by omega)
      omega
    have hh:(2:ℝ)^j≤((2:ℝ)⁻¹)^((0-j-1).toNat):=by
      rw [inv_pow,←zpow_natCast,←zpow_neg,hN]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hE:=ENNReal.ofReal_le_ofReal hh
    rwa [ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_inv_of_pos (by norm_num:0<(2:ℝ)),ENNReal.ofReal_ofNat] at hE
  · intro j hj hj'
    have hh:j < ((3*m:ℕ):ℤ):=by omega
    rw [offsetFactor,if_neg (not_lt_of_ge hj),if_pos hh]
  · intro j hj
    have h0:0 ≤ j:=by omega
    have hj':((3*m:ℕ):ℤ) ≤ j:=by omega
    unfold offsetFactor
    rw [if_neg (not_lt_of_ge h0),if_neg (not_lt_of_ge hj')]
    let l:ℕ:=(j-0-((3*m:ℕ):ℤ)).toNat
    have hl:(l:ℤ)=j-(3*m:ℕ):=by
      unfold l
      have hh:=Int.toNat_of_nonneg (show 0 ≤ j-0-((3*m:ℕ):ℤ) by omega)
      omega
    have he:j=(3*m:ℕ)+(l:ℤ):=by omega
    rw [he,zpow_add₀ qReal_pos.ne',zpow_natCast,zpow_natCast,ENNReal.ofReal_mul (pow_nonneg qReal_pos.le _),
      ENNReal.ofReal_pow qReal_pos.le,ENNReal.ofReal_pow qReal_pos.le,←mul_assoc]
    rw [show (((3*m:ℕ):ℤ)+(l:ℤ)-0-((3*m:ℕ):ℤ)).toNat=l by omega]
    change (2:ℝ≥0∞)^m*annularHighRatio^(3*m)*annularHighRatio^l≤annularHighRatio^l
    rw [annular_ratio_cancel,one_mul]
end
end R324
