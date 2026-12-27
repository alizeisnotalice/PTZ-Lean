import R256.ActualBinaryGoodLambda
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-! Unconditional genuine critical strong L² on all finite symmetric
binary Hilbert martingale trees, with actual finite uniform measure.
The terminal square-energy identity is exact. -/
namespace R256.Actual
open Set MeasureTheory Filter
open scoped ENNReal BigOperators InnerProductSpace
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 1800000

theorem binaryAverage_add (n:ℕ) (F G:List Bool→ℝ) :
    binaryAverage n (fun p=>F p+G p)=binaryAverage n F+binaryAverage n G := by
  induction n generalizing F G with
  |zero => rfl
  |succ n ih =>
    simp only [binaryAverage,ih]
    ring

theorem binaryAverage_const_add (n:ℕ) (c:ℝ) (F:List Bool→ℝ) :
    binaryAverage n (fun p=>c+F p)=c+binaryAverage n F := by
  rw [binaryAverage_add n (fun _=>c) F,binaryAverage_const]

theorem binaryLeafMeasure_singleton (n:ℕ) (p:BinaryLeaf n) :
    binaryLeafMeasure n {p}=((2:ℝ≥0∞)^n)⁻¹ := by
  unfold binaryLeafMeasure
  rw [PMF.toMeasure_apply_singleton _ _ (MeasurableSet.singleton _),PMF.uniformOfFintype_apply]
  simp [Fintype.card_congr (Equiv.vectorEquivFin Bool n),Fintype.card_fun]

theorem actual_binaryAverage_lintegral (n:ℕ) (F:List Bool→ℝ)
    (hF:∀ p,0≤F p) :
    (∫⁻ p:BinaryLeaf n,ENNReal.ofReal (F p.val) ∂binaryLeafMeasure n)
      =ENNReal.ofReal (binaryAverage n F) := by
  rw [lintegral_fintype,binaryAverage_eq_sum,ENNReal.ofReal_div_of_pos (by positivity)]
  simp_rw [binaryLeafMeasure_singleton]
  rw [←Finset.sum_mul,←ENNReal.ofReal_sum_of_nonneg (fun p _=>hF p.val),
    ENNReal.ofReal_pow (by norm_num : 0≤(2:ℝ))]
  norm_num [div_eq_mul_inv]

variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem binaryAverage_energy_identity (n:ℕ) (v:List Bool→H) (w:List Bool) (x:H) :
    binaryAverage n (fun p=>‖binaryWalk v w x p‖^2)=
      ‖x‖^2+binaryAverage n (binaryEnergy v w) := by
  induction n generalizing w x with
  |zero => simp [binaryAverage,binaryWalk,binaryEnergy]
  |succ n ih =>
    simp only [binaryAverage,binaryWalk,binaryEnergy,binaryStep,Bool.false_eq_true,if_false,if_true,←sub_eq_add_neg]
    rw [ih (w++[false]) (x - v w),ih (w++[true]) (x+v w),
      binaryAverage_const_add,binaryAverage_const_add]
    linarith [norm_sub_sq_real x (v w),norm_add_sq_real x (v w)]

theorem actual_binary_energy_lintegral (n:ℕ) (v:List Bool→H) (w:List Bool) :
    (∫⁻ p:BinaryLeaf n,ENNReal.ofReal (binaryEnergy v w p.val) ∂binaryLeafMeasure n)=
      ∫⁻ p:BinaryLeaf n,ENNReal.ofReal (‖binaryWalk v w 0 p.val‖^2) ∂binaryLeafMeasure n := by
  rw [actual_binaryAverage_lintegral n (binaryEnergy v w) (binaryEnergy_nonneg v w),
      actual_binaryAverage_lintegral n (fun p=>‖binaryWalk v w 0 p‖^2) (fun _=>sq_nonneg _),
      binaryAverage_energy_identity]
  simp

def binaryGoodDelta : ℝ := 1/(8*(binaryWindowD+1))
def binaryGoodA : ℝ := 4*binaryWindowD*binaryGoodDelta^2
def binaryCriticalD : ℝ := (binaryGoodDelta^2)⁻¹/(1/4-binaryGoodA)

theorem binaryGoodDelta_pos : 0<binaryGoodDelta := by
  unfold binaryGoodDelta
  have H:=binaryWindowD_nonneg
  positivity

theorem binaryGoodDelta_le : binaryGoodDelta≤1/8 := by
  unfold binaryGoodDelta
  have h:=binaryWindowD_nonneg
  apply (div_le_iff₀ (by positivity : 0<8*(binaryWindowD+1))).mpr
  linarith

theorem binaryGoodA_nonneg : 0≤binaryGoodA := by
  unfold binaryGoodA
  have h:=binaryWindowD_nonneg
  positivity

theorem binaryGoodA_small : binaryGoodA≤1/16 := by
  have hD:=binaryWindowD_nonneg
  have hδ:=binaryGoodDelta_pos
  have hδD : binaryWindowD*binaryGoodDelta≤1/8 := by
    unfold binaryGoodDelta
    rw [←mul_div_assoc,mul_one]
    apply (div_le_iff₀ (by positivity : 0<8*(binaryWindowD+1))).mpr
    linarith
  have H := mul_le_mul hδD binaryGoodDelta_le hδ.le (by norm_num : 0≤(1:ℝ)/8)
  unfold binaryGoodA
  nlinarith

theorem binaryCriticalD_nonneg : 0≤binaryCriticalD := by
  unfold binaryCriticalD
  have H:=binaryGoodA_small
  exact div_nonneg (inv_nonneg.mpr (sq_nonneg _)) (by linarith)

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem actual_binary_critical_strong2 (n:ℕ) (v:List Bool→H) (w:List Bool) :
    (∫⁻ p:BinaryLeaf n,(binaryVariation v w p.val)^2 ∂binaryLeafMeasure n)≤
      ENNReal.ofReal binaryCriticalD*
        ∫⁻ p:BinaryLeaf n,ENNReal.ofReal (‖binaryWalk v w 0 p.val‖^2) ∂binaryLeafMeasure n := by
  let U := fun p:BinaryLeaf n=>(binaryVariation v w p.val).toReal
  let V := fun p:BinaryLeaf n=>Real.sqrt (binaryEnergy v w p.val)
  have hU : ∀ p,0≤U p := fun _=>ENNReal.toReal_nonneg
  have hV : ∀ p,0≤V p := fun _=>Real.sqrt_nonneg _
  have hUm : Measurable U := fun _ _=>MeasurableSpace.measurableSet_top
  have hVm : Measurable V := fun _ _=>MeasurableSpace.measurableSet_top
  have hfin : (∫⁻ p,ENNReal.ofReal (U p^(2:ℝ)) ∂binaryLeafMeasure n)≠⊤ := by
    rw [lintegral_fintype]
    apply ENNReal.sum_ne_top.mpr
    intro p hp
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  have hδ2 : binaryGoodDelta≤1/2 := binaryGoodDelta_le.trans (by norm_num)
  have ha : binaryGoodA<((2:ℝ)^(2:ℝ))⁻¹ := by
    rw [Real.rpow_two]
    exact binaryGoodA_small.trans_lt (by norm_num)
  have H := actual_goodLambda_moment (binaryLeafMeasure n) U V hU hV hUm hVm
    (p:=2) (δ:=binaryGoodDelta) (a:=binaryGoodA)
    (by norm_num) binaryGoodDelta_pos binaryGoodA_nonneg ha hfin
    (fun s hs=>actual_binary_goodLambda_distribution n v w hs binaryGoodDelta_pos hδ2)
  simp only [Real.rpow_two] at H
  have heU : (∫⁻ p,ENNReal.ofReal (U p^2) ∂binaryLeafMeasure n)=
      ∫⁻ p:BinaryLeaf n,(binaryVariation v w p.val)^2 ∂binaryLeafMeasure n := by
    apply lintegral_congr
    intro p
    simp only [U,ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (binaryVariation_lt_top v w p.val).ne]
  have heV : (∫⁻ p,ENNReal.ofReal (V p^2) ∂binaryLeafMeasure n)=
      ∫⁻ p:BinaryLeaf n,ENNReal.ofReal (‖binaryWalk v w 0 p.val‖^2) ∂binaryLeafMeasure n := by
    rw [←actual_binary_energy_lintegral]
    apply lintegral_congr
    intro p
    simp [V,Real.sq_sqrt (binaryEnergy_nonneg v w p.val)]
  rw [heU,heV] at H
  convert H using 3
  unfold binaryCriticalD
  norm_num

end
end R256.Actual
