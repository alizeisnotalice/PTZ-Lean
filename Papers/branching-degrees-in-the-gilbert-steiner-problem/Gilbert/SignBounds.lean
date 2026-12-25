import Gilbert.Coherence
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Signs
theorem norm_threshold {k q s : ℕ} (hq:0<q) (s0:0<s) (sk:s≤k) (X:ℝ)
    (H:X^2≤(s:ℝ)*largeCut k q s) :
    X ≤ 4*(Real.sqrt s+(s:ℝ)*Real.sqrt (1+Real.log ((k:ℝ)/s))/Real.sqrt q) := by
  classical
  have sp : (0:ℝ)<s := by exact_mod_cast s0
  have qp : (0:ℝ)<q := by exact_mod_cast hq
  have kp : (0:ℝ)<k := by exact_mod_cast s0.trans_le sk
  have ks : (s:ℝ)≤k := by exact_mod_cast sk
  let L := 1+Real.log ((k:ℝ)/s)
  have log0 : 0≤Real.log ((k:ℝ)/s) := Real.log_nonneg ((one_le_div sp).mpr ks)
  have L0:0≤L := by change 0≤1+_; linarith
  have ln2 : Real.log 2 ≤1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
  have sm : 1+Real.log (2*(k:ℝ)/s) ≤ 2*L := by
    rw [mul_div_assoc,Real.log_mul (by norm_num) (div_pos kp sp).ne']
    dsimp only [L]; linarith
  let b := (s:ℝ)*Real.sqrt L/Real.sqrt q
  have b0 : 0≤b := by positivity
  have b2 : b^2=(s:ℝ)^2*L/q := by
    dsimp only [b]; rw [div_pow,mul_pow,Real.sq_sqrt L0,Real.sq_sqrt qp.le]
  have sq : (s:ℝ)*largeCut k q s ≤ 8*s + 16*b^2 := by
    dsimp only [largeCut,sizeEntropy]; rw [b2]
    have h := mul_le_mul_of_nonneg_left sm (by positivity : 0≤(s:ℝ)^2)
    field_simp [qp.ne']; apply div_le_div_of_nonneg_right _ qp.le; linarith only [h]
  have root := Real.sq_sqrt sp.le
  change X≤4*(Real.sqrt s+b)
  by_contra! bad
  have pos : 0≤4*(Real.sqrt s+b) := by positivity
  have less := mul_self_lt_mul_self pos bad
  nlinarith only [less,H.trans sq,root,mul_nonneg (Real.sqrt_nonneg (s:ℝ)) b0,sp]
end GS.Signs
