import R324.ActualAdaptiveMoment
namespace R324
open MeasureTheory Set Filter Finset Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2500000

def runningPowerIncrement (a:ℕ→ℝ)(p:ℝ):ℕ→ℝ
  | 0=>|a 0|^(p-1)
  | k+1=>(runningAbsMax a (k+1))^(p-1)-(runningAbsMax a k)^(p-1)
def powerPayCoeff (a:ℕ→ℝ)(p:ℝ)(k:ℕ):ℝ:=runningPowerIncrement a p k*(if 0≤a k then 1 else -1)

lemma runningPowerIncrement_nonneg (a:ℕ→ℝ){p:ℝ}(hp:1<p)(k:ℕ):0≤runningPowerIncrement a p k:=by
  cases k with
  | zero=>exact Real.rpow_nonneg (abs_nonneg _) _
  | succ k=>exact sub_nonneg.mpr (Real.rpow_le_rpow (runningAbsMax_nonneg _ _) (le_max_left _ _) (by linarith))
lemma runningPowerIncrement_le (a:ℕ→ℝ)(p:ℝ)(k:ℕ):runningPowerIncrement a p k≤(runningAbsMax a k)^(p-1):=by
  cases k with
  | zero=>rfl
  | succ k=>exact sub_le_self _ (Real.rpow_nonneg (runningAbsMax_nonneg _ _) _)
lemma powerPayCoeff_abs (a:ℕ→ℝ){p:ℝ}(hp:1<p)(k:ℕ):|powerPayCoeff a p k|=runningPowerIncrement a p k:=by
  unfold powerPayCoeff
  rw [abs_mul,abs_of_nonneg (runningPowerIncrement_nonneg _ hp _)]
  split_ifs <;> simp
lemma powerPayCoeff_mul (a:ℕ→ℝ)(p:ℝ)(k:ℕ):powerPayCoeff a p k*a k=runningPowerIncrement a p k*|a k|:=by
  unfold powerPayCoeff
  split_ifs with h
  · rw [abs_of_nonneg h,mul_one]
  · rw [abs_of_neg (lt_of_not_ge h)];ring
lemma runningPowerIncrement_sum (a:ℕ→ℝ)(p:ℝ)(k:ℕ):
    ∑j∈Finset.range (k+1),runningPowerIncrement a p j=(runningAbsMax a k)^(p-1):=by
  induction k with
  | zero=>simp [runningPowerIncrement,runningAbsMax]
  | succ k ih=>rw [Finset.sum_range_succ,ih,runningPowerIncrement];ring

lemma power_increment_tangent {a b p:ℝ}(ha:0≤a)(hb:a≤b)(hp:1<p):
    b^p-a^p≤(p/(p-1))*b*(b^(p-1)-a^(p-1)):=by
  have hb0:=ha.trans hb
  have hp0:0<p:=by linarith
  have hpp:0<p-1:=by linarith
  have hY:=Real.young_inequality_of_nonneg hb0 (Real.rpow_nonneg ha (p-1)) (Real.HolderConjugate.conjExponent hp)
  rw [←Real.rpow_mul ha,Real.conjExponent,show (p-1)*(p/(p-1))=p by field_simp] at hY
  have hbPow:b*b^(p-1)=b^p:=by
    calc
      _=b^(1:ℝ)*b^(p-1):=by rw [Real.rpow_one]
      _=b^(1+(p-1)):=(Real.rpow_add_of_nonneg hb0 (by norm_num) hpp.le).symm
      _=_:=by congr 1;ring
  have h1:b*a^(p-1)*p≤b^p+(p-1)*a^p:=by
    have hh:=(mul_le_mul_of_nonneg_right hY hp0.le)
    field_simp at hh ⊢
    nlinarith
  calc
    _≤(p*b*(b^(p-1)-a^(p-1)))/(p-1):=by
      apply (le_div_iff₀ hpp).2
      conv_rhs=>rw [mul_sub,show p*b*b^(p-1)=p*(b*b^(p-1)) by ring,hbPow]
      nlinarith only [h1]
    _=_:=by ring

lemma runningAbsMax_power_payment (a:ℕ→ℝ){p:ℝ}(hp:1<p)(k:ℕ):
    (runningAbsMax a k)^p≤(p/(p-1))*∑j∈Finset.range (k+1),runningPowerIncrement a p j*|a j|:=by
  have hC:1≤p/(p-1):=(le_div_iff₀ (by linarith:0<p-1)).mpr (by linarith)
  induction k with
  | zero=>
    simp only [Nat.zero_add,Finset.range_one,Finset.sum_singleton,runningAbsMax,runningPowerIncrement]
    have he:|a 0|^p=|a 0|^(p-1)*|a 0|:=by
      calc
        _=|a 0|^(p-1+1):=by congr 1;ring
        _=|a 0|^(p-1)*|a 0|^(1:ℝ):=Real.rpow_add_of_nonneg (abs_nonneg _) (by linarith) (by norm_num)
        _=_:=by rw [Real.rpow_one]
    rw [he]
    exact le_mul_of_one_le_left (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)) hC
  | succ k ih=>
    rw [Finset.sum_range_succ,mul_add]
    by_cases h:|a (k+1)|≤runningAbsMax a k
    · rw [show runningPowerIncrement a p (k+1)=runningAbsMax a (k+1)^(p-1)-runningAbsMax a k^(p-1) from rfl,
        show runningAbsMax a (k+1)=max (runningAbsMax a k) |a (k+1)| from rfl,max_eq_left h,sub_self,zero_mul,mul_zero,add_zero]
      exact ih
    · have h' := le_of_not_ge h
      rw [show runningPowerIncrement a p (k+1)=runningAbsMax a (k+1)^(p-1)-runningAbsMax a k^(p-1) from rfl,
        show runningAbsMax a (k+1)=max (runningAbsMax a k) |a (k+1)| from rfl,max_eq_right h']
      have hPay:=power_increment_tangent (runningAbsMax_nonneg a k) h' hp
      linarith only [hPay,ih]

lemma powerPayCoeff_prefix_congr {a b:ℕ→ℝ}(p:ℝ)(k:ℕ)(h:∀j≤k,a j=b j):
    powerPayCoeff a p k=powerPayCoeff b p k:=by
  unfold powerPayCoeff
  rw [h k le_rfl]
  cases k with
  | zero=>simp [runningPowerIncrement,h 0 le_rfl]
  | succ k=>rw [runningPowerIncrement,runningPowerIncrement,runningAbsMax_prefix_congr (k+1) h,
      runningAbsMax_prefix_congr k (fun j hj=>h j (hj.trans (Nat.le_succ _)))]

variable {X:Type*}[MeasurableSpace X]{μ:Measure X}{f:ℕ→X→ℝ}
lemma runningPowerIncrement_measurable (hm:∀k,Measurable (f k))(p:ℝ)(k:ℕ):
    Measurable (fun x=>runningPowerIncrement (fun j=>f j x) p k):=by
  cases k with
  | zero=>exact (hm 0).abs.pow_const _
  | succ k=>exact ((runningAbsMax_measurable hm (k+1)).pow_const _).sub ((runningAbsMax_measurable hm k).pow_const _)
lemma powerPayCoeff_measurable (hm:∀k,Measurable (f k))(p:ℝ)(k:ℕ):
    Measurable (fun x=>powerPayCoeff (fun j=>f j x) p k):=
  (runningPowerIncrement_measurable hm p k).mul (Measurable.ite (measurableSet_le measurable_const (hm k)) measurable_const measurable_const)

lemma integrable_power_of_bounded {g:X→ℝ}(hg:Integrable g μ){M p:ℝ}(hM:∀x,|g x|≤M)(hM0:0≤M)(hp:1≤p):
    Integrable (fun x=>|g x|^p) μ:=by
  apply (hg.abs.const_mul (M^(p-1))).mono' ((hg.abs.aemeasurable.pow_const _).aestronglyMeasurable)
  filter_upwards with x
  change ‖|g x|^p‖≤M^(p-1)*|g x|
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc
    _=|g x|^(p-1)*|g x|:=by
      calc
        _=|g x|^(p-1+1):=by congr 1;ring
        _=|g x|^(p-1)*|g x|^(1:ℝ):=Real.rpow_add_of_nonneg (abs_nonneg _) (by linarith) (by norm_num)
        _=_:=by rw [Real.rpow_one]
    _≤_:=mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (hM _) (by linarith)) (abs_nonneg _)
end
end R324
