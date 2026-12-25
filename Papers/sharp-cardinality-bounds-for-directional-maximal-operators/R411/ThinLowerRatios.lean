import R411.ThinPointwiseLower
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 500000

def thinInputConst (a b : ℕ) : ℝ := 6^a*4^b
def thinOutputConst (a b : ℕ) : ℝ := (1/(512*(a:ℝ)))^a*2^b
def thinStrongBase (a b : ℕ) (p : ℝ) : ℝ :=
  thinAmp b*(thinOutputConst a b)^(1/p)/(thinInputConst a b)^(1/p)

lemma thinInputConst_pos (a b : ℕ) : 0<thinInputConst a b := by unfold thinInputConst; positivity
lemma thinOutputConst_pos {a : ℕ} (ha : 0<a) (b : ℕ) : 0<thinOutputConst a b := by
  unfold thinOutputConst
  have h : 0<(a:ℝ) := by exact_mod_cast ha
  positivity
lemma thinStrongBase_pos {a : ℕ} (ha : 0<a) (b : ℕ) (p : ℝ) : 0<thinStrongBase a b p := by
  unfold thinStrongBase
  exact div_pos (mul_pos (thinAmp_pos b) (Real.rpow_pos_of_pos (thinOutputConst_pos ha b) _))
    (Real.rpow_pos_of_pos (thinInputConst_pos a b) _)

lemma thinInputBox_volume_real (a b : ℕ) {δ s : ℝ} (hd : 0<δ) (hs : 0<s) :
    volume (thinInputBox a b δ s)=ENNReal.ofReal (thinInputConst a b*δ^a*s^(a+b)) := by
  rw [thinInputBox_volume,← ENNReal.ofReal_pow (by positivity : (0:ℝ)≤6*δ*s),
    ← ENNReal.ofReal_pow (by positivity : (0:ℝ)≤4*s),← ENNReal.ofReal_mul (by positivity : (0:ℝ)≤(6*δ*s)^a)]
  congr 1
  unfold thinInputConst
  simp only [mul_pow,pow_add]
  ring

lemma thinOutputBox_volume_real (a b : ℕ) (ha : 0<a) {s : ℝ} (hs : 0<s) :
    volume (thinOutputBox a b ha s)=ENNReal.ofReal (thinOutputConst a b*s^(a+b)) := by
  have ha' : 0<(a:ℝ) := by exact_mod_cast ha
  rw [thinOutputBox_volume,← ENNReal.ofReal_pow (by positivity : (0:ℝ)≤s/(512*a)),
    ← ENNReal.ofReal_pow (by positivity : (0:ℝ)≤2*s),← ENNReal.ofReal_mul (by positivity : (0:ℝ)≤(s/(512*a))^a)]
  congr 1
  unfold thinOutputConst
  rw [show s/(512*(a:ℝ))=(1/(512*a))*s by ring,mul_pow,mul_pow,pow_add]
  ring

lemma thinBoxTest_input (a b : ℕ) {δ s p : ℝ} (hd : 0<δ) (hs : 0<s) (hp : 0<p) :
    actualInputLp p (thinBoxTest a b δ s)=ENNReal.ofReal ((thinInputConst a b*δ^a*s^(a+b))^(1/p:ℝ)) := by
  have H : (fun x=>‖thinBoxTest a b δ s x‖ₑ^p)=
      (thinInputBox a b δ s).indicator (fun _=>1) := by
    funext x
    by_cases hx : x∈thinInputBox a b δ s
    · rw [thinBoxTest,indicator_of_mem hx,indicator_of_mem hx,enorm_one,ENNReal.one_rpow]
    · rw [thinBoxTest,indicator_of_notMem hx,indicator_of_notMem hx,enorm_zero,ENNReal.zero_rpow_of_pos hp]
  unfold actualInputLp actualOutputLp
  change (∫⁻ x, ‖thinBoxTest a b δ s x‖ₑ^p)^(1/p)=_
  have hB : MeasurableSet (thinInputBox a b δ s) := eucBox_measurable _ _
  rw [H,lintegral_indicator hB,lintegral_const,Measure.restrict_apply MeasurableSet.univ,
    univ_inter,one_mul,thinInputBox_volume_real a b hd hs,ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (mul_nonneg (thinInputConst_pos a b).le (by positivity)) (by positivity)) (by positivity)]

lemma thinBoxTest_nonzero_finite (a b : ℕ) {δ s p : ℝ} (hd : 0<δ) (hs : 0<s) (hp : 0<p) :
    0<actualInputLp p (thinBoxTest a b δ s) ∧ actualInputLp p (thinBoxTest a b δ s)<⊤ := by
  rw [thinBoxTest_input a b hd hs hp]
  exact ⟨ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos
    (mul_pos (mul_pos (thinInputConst_pos _ _) (pow_pos hd _)) (pow_pos hs _)) _),ENNReal.ofReal_lt_top⟩

lemma thinRatio_identity {a : ℕ} (ha : 0<a) (b : ℕ) {δ s p : ℝ} (hd : 0<δ) (hs : 0<s) (hp : 0<p) :
    thinStrongBase a b p*δ^(1-(a:ℝ)/p)*(thinInputConst a b*δ^a*s^(a+b))^(1/p:ℝ)=
      thinAmp b*δ*(thinOutputConst a b*s^(a+b))^(1/p:ℝ) := by
  have hA := thinInputConst_pos a b
  have hB := thinOutputConst_pos ha b
  unfold thinStrongBase
  rw [Real.mul_rpow (by positivity : 0≤thinInputConst a b*δ^a) (by positivity),
    Real.mul_rpow hA.le (by positivity : 0≤δ^a),Real.mul_rpow hB.le (by positivity)]
  have HE : (δ^a)^(1/p:ℝ)=δ^((a:ℝ)/p) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hd.le]
    congr 1
    ring
  rw [HE]
  have hδprod : δ^(1-(a:ℝ)/p)*δ^((a:ℝ)/p)=δ := by
    rw [← Real.rpow_add hd,show 1-(a:ℝ)/p+(a:ℝ)/p=1 by ring,Real.rpow_one]
  let A := (thinInputConst a b)^(1/p:ℝ)
  let B := (thinOutputConst a b)^(1/p:ℝ)
  let C := (s^(a+b))^(1/p:ℝ)
  change thinAmp b*B/A*δ^(1-(a:ℝ)/p)*(A*δ^((a:ℝ)/p)*C)=thinAmp b*δ*(B*C)
  calc
    _ = (thinAmp b*B)*(A/A)*(δ^(1-(a:ℝ)/p)*δ^((a:ℝ)/p))*C := by ring
    _ = _ := by rw [hδprod,div_self (ne_of_gt (Real.rpow_pos_of_pos hA _)),mul_one]; ring

/-- Transfer of the true positive pointwise disk bound to actual strong and
weak norms with exact scale cancellation; no asymptotic-volume assumption. -/
lemma thinRatio_from_level {a : ℕ} (ha : 0<a) (b : ℕ) {δ s p : ℝ} (hd : 0<δ) (hs : 0<s) (hp : 0<p)
    (g : DVec (a+b)→ℝ≥0∞) (hlevel : ∀ x∈thinOutputBox a b ha s, ENNReal.ofReal (thinAmp b*δ)≤g x) :
    ENNReal.ofReal (thinStrongBase a b p*δ^(1-(a:ℝ)/p))*actualInputLp p (thinBoxTest a b δ s)≤
      actualOutputLp p g ∧
    ENNReal.ofReal ((thinStrongBase a b 1/2)*δ^(1-(a:ℝ)))*actualInputLp 1 (thinBoxTest a b δ s)≤actualWeakL1 g := by
  constructor
  · have H := actualOutput_level_strong hp (mul_pos (thinAmp_pos b) hd) (eucBox_measurable _ _) hlevel
    change ENNReal.ofReal (thinAmp b*δ)*(volume (thinOutputBox a b ha s))^(1/p)≤actualOutputLp p g at H
    rw [thinOutputBox_volume_real a b ha hs,ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (thinOutputConst_pos ha b).le (by positivity)) (by positivity),
      ← ENNReal.ofReal_mul (mul_nonneg (thinAmp_pos b).le hd.le)] at H
    rw [thinBoxTest_input a b hd hs hp,← ENNReal.ofReal_mul (by
      exact mul_nonneg (thinStrongBase_pos ha b p).le (Real.rpow_nonneg hd.le _)),
      thinRatio_identity ha b hd hs hp]
    exact H
  · have H := actualOutput_level_weak (mul_pos (thinAmp_pos b) hd) hlevel
    rw [thinOutputBox_volume_real a b ha hs,← ENNReal.ofReal_mul (by have := thinAmp_pos b; positivity)] at H
    rw [thinBoxTest_input a b hd hs (by norm_num : 0<(1:ℝ)), ← ENNReal.ofReal_mul (by
      have := thinStrongBase_pos ha b 1; positivity)]
    have HR := thinRatio_identity ha b hd hs (by norm_num : 0<(1:ℝ))
    simp only [div_one,Real.rpow_one,one_div,inv_one] at HR
    apply (ENNReal.ofReal_le_ofReal ?_).trans H
    simp only [div_one,Real.rpow_one]
    nlinarith only [HR]

end
end R411
