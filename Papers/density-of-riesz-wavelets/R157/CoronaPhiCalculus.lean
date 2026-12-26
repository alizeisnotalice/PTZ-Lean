import Mathlib.Analysis.Calculus.FDeriv.Pow
import R157.CoronaWirtingerAlgebra
import R157.CoronaPointwiseBudget
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.Norm
namespace R157
open Set Filter Complex Finset Function
open scoped Topology ComplexConjugate BigOperators
noncomputable section
set_option maxHeartbeats 1500000

variable {ι:Type*}[Fintype ι]
def coronaDenominator (f:ι→ℂ→ℂ)(z:ℂ):ℂ:=∑i,f i z*conj (f i z)
def coronaDenZ (f:ι→ℂ→ℂ)(z:ℂ):ℂ:=∑i,deriv (f i) z*conj (f i z)
def coronaDenBar (f:ι→ℂ→ℂ)(z:ℂ):ℂ:=∑i,f i z*conj (deriv (f i) z)
def coronaDenZBar (f:ι→ℂ→ℂ)(z:ℂ):ℂ:=∑i,deriv (f i) z*conj (deriv (f i) z)
def coronaPhi (f:ι→ℂ→ℂ)(i:ι)(z:ℂ):ℂ:=
  conj (f i z)*(coronaDenominator f z)⁻¹

lemma coronaDenominator_real (f:ι→ℂ→ℂ)(z:ℂ):
    coronaDenominator f z=(∑i,‖f i z‖^2:ℝ):=by
  simp [coronaDenominator,Complex.mul_conj',←Complex.ofReal_pow,Complex.ofReal_sum]

lemma coronaDenominator_diff (f:ι→ℂ→ℂ){z:ℂ}
    (hf:∀i,DifferentiableAt ℂ (f i) z):
    DifferentiableAt ℝ (coronaDenominator f) z:=by
  unfold coronaDenominator
  exact DifferentiableAt.fun_sum fun i _=>
    ((hf i).restrictScalars ℝ).mul (actual_real_conj_diff ((hf i).restrictScalars ℝ))

lemma coronaDenominator_Z (f:ι→ℂ→ℂ){z:ℂ}(hf:∀i,DifferentiableAt ℂ (f i) z):
    wirtingerZ (coronaDenominator f) z=coronaDenZ f z:=by
  unfold coronaDenominator coronaDenZ
  rw [wirtingerZ_sum Finset.univ (fun i w=>f i w*conj (f i w)) (fun i _=>((hf i).restrictScalars ℝ).mul
    (actual_real_conj_diff ((hf i).restrictScalars ℝ)))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [wirtingerZ_mul ((hf i).restrictScalars ℝ) (actual_real_conj_diff ((hf i).restrictScalars ℝ)),
    holomorphic_wirtingerZ (hf i),wirtingerZ_conj ((hf i).restrictScalars ℝ),holomorphic_wirtingerBar (hf i)]
  simp
lemma coronaDenominator_Bar (f:ι→ℂ→ℂ){z:ℂ}(hf:∀i,DifferentiableAt ℂ (f i) z):
    wirtingerBar (coronaDenominator f) z=coronaDenBar f z:=by
  unfold coronaDenominator coronaDenBar
  rw [wirtingerBar_sum Finset.univ (fun i w=>f i w*conj (f i w)) (fun i _=>((hf i).restrictScalars ℝ).mul
    (actual_real_conj_diff ((hf i).restrictScalars ℝ)))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [wirtingerBar_mul ((hf i).restrictScalars ℝ) (actual_real_conj_diff ((hf i).restrictScalars ℝ)),
    holomorphic_wirtingerBar (hf i),wirtingerBar_conj ((hf i).restrictScalars ℝ),holomorphic_wirtingerZ (hf i)]
  simp
lemma coronaDenBar_diff (f:ι→ℂ→ℂ){z:ℂ}(hf:∀i,AnalyticAt ℂ (f i) z):
    DifferentiableAt ℝ (coronaDenBar f) z:=by
  unfold coronaDenBar
  exact DifferentiableAt.fun_sum fun i _=>
    ((hf i).differentiableAt.restrictScalars ℝ).mul
      (actual_real_conj_diff ((hf i).deriv.differentiableAt.restrictScalars ℝ))
lemma coronaDenBar_Z (f:ι→ℂ→ℂ){z:ℂ}(hf:∀i,AnalyticAt ℂ (f i) z):
    wirtingerZ (coronaDenBar f) z=coronaDenZBar f z:=by
  unfold coronaDenBar coronaDenZBar
  rw [wirtingerZ_sum Finset.univ (fun i w=>f i w*conj (deriv (f i) w)) (fun i _=>((hf i).differentiableAt.restrictScalars ℝ).mul
    (actual_real_conj_diff ((hf i).deriv.differentiableAt.restrictScalars ℝ)))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [wirtingerZ_mul ((hf i).differentiableAt.restrictScalars ℝ)
      (actual_real_conj_diff ((hf i).deriv.differentiableAt.restrictScalars ℝ)),
    holomorphic_wirtingerZ (hf i).differentiableAt,
    wirtingerZ_conj ((hf i).deriv.differentiableAt.restrictScalars ℝ),
    holomorphic_wirtingerBar (hf i).deriv.differentiableAt]
  simp

lemma coronaPhi_diff (f:ι→ℂ→ℂ)(i:ι){z:ℂ}(hf:∀i,DifferentiableAt ℂ (f i) z)
    (hD:coronaDenominator f z ≠ 0):DifferentiableAt ℝ (coronaPhi f i) z:=
  (actual_real_conj_diff ((hf i).restrictScalars ℝ)).mul
    (actual_real_inv_diff (coronaDenominator_diff f hf) hD)
lemma coronaPhi_Z (f:ι→ℂ→ℂ)(i:ι){z:ℂ}(hf:∀i,DifferentiableAt ℂ (f i) z)
    (hD:coronaDenominator f z ≠ 0):
    wirtingerZ (coronaPhi f i) z=
      -conj (f i z)*(coronaDenominator f z)⁻¹^2*coronaDenZ f z:=by
  unfold coronaPhi
  rw [wirtingerZ_mul (actual_real_conj_diff ((hf i).restrictScalars ℝ))
      (actual_real_inv_diff (coronaDenominator_diff f hf) hD),
    wirtingerZ_conj ((hf i).restrictScalars ℝ),holomorphic_wirtingerBar (hf i),
    wirtingerZ_inv (coronaDenominator_diff f hf) hD,coronaDenominator_Z f hf]
  simp
  ring
lemma coronaPhi_Bar (f:ι→ℂ→ℂ)(i:ι){z:ℂ}(hf:∀i,DifferentiableAt ℂ (f i) z)
    (hD:coronaDenominator f z ≠ 0):
    wirtingerBar (coronaPhi f i) z=
      conj (deriv (f i) z)*(coronaDenominator f z)⁻¹-
      conj (f i z)*(coronaDenominator f z)⁻¹^2*coronaDenBar f z:=by
  unfold coronaPhi
  rw [wirtingerBar_mul (actual_real_conj_diff ((hf i).restrictScalars ℝ))
      (actual_real_inv_diff (coronaDenominator_diff f hf) hD),
    wirtingerBar_conj ((hf i).restrictScalars ℝ),holomorphic_wirtingerZ (hf i),
    wirtingerBar_inv (coronaDenominator_diff f hf) hD,coronaDenominator_Bar f hf]
  ring

def coronaPhiBarFormula (f:ι→ℂ→ℂ)(i:ι)(z:ℂ):ℂ:=
  conj (deriv (f i) z)*(coronaDenominator f z)⁻¹-
  conj (f i z)*(coronaDenominator f z)⁻¹^2*coronaDenBar f z

lemma coronaPhi_Bar_eventually (f:ι→ℂ→ℂ)(i:ι){U:Set ℂ}(hU:IsOpen U)
    (hf:∀i,AnalyticOnNhd ℂ (f i) U)(hD:∀z∈U,coronaDenominator f z ≠ 0){z:ℂ}(hz:z∈U):
    (fun w=>wirtingerBar (coronaPhi f i) w)=ᶠ[𝓝 z] coronaPhiBarFormula f i:=by
  filter_upwards [hU.mem_nhds hz] with w hw
  exact coronaPhi_Bar f i (fun j=>(hf j w hw).differentiableAt) (hD w hw)

lemma coronaPhiBarFormula_diff (f:ι→ℂ→ℂ)(i:ι){z:ℂ}
    (hf:∀i,AnalyticAt ℂ (f i) z)(hD:coronaDenominator f z ≠ 0):
    DifferentiableAt ℝ (coronaPhiBarFormula f i) z:=by
  have hv:DifferentiableAt ℝ (fun w=>(coronaDenominator f w)⁻¹) z:=actual_real_inv_diff (coronaDenominator_diff f (fun j=>(hf j).differentiableAt)) hD
  exact ((actual_real_conj_diff ((hf i).deriv.differentiableAt.restrictScalars ℝ)).mul hv).sub
    (((actual_real_conj_diff ((hf i).differentiableAt.restrictScalars ℝ)).mul (hv.pow 2)).mul
      (coronaDenBar_diff f hf))

lemma coronaPhi_Bar_diff (f:ι→ℂ→ℂ)(i:ι){U:Set ℂ}(hU:IsOpen U)
    (hf:∀i,AnalyticOnNhd ℂ (f i) U)(hD:∀z∈U,coronaDenominator f z ≠ 0){z:ℂ}(hz:z∈U):
    DifferentiableAt ℝ (fun w=>wirtingerBar (coronaPhi f i) w) z:=
  (coronaPhi_Bar_eventually f i hU hf hD hz).differentiableAt_iff.2
    (coronaPhiBarFormula_diff f i (fun j=>hf j z hz) (hD z hz))

/-- Actual mixed ∂(∂bar φ). Analyticity makes ∂(conj f')=0, so only
the genuine first derivatives of the row and the denominator
survive. It is not a second-derivative bound assumed on φ. -/
lemma coronaPhi_ZBar (f:ι→ℂ→ℂ)(i:ι){U:Set ℂ}(hU:IsOpen U)
    (hf:∀i,AnalyticOnNhd ℂ (f i) U)(hD:∀z∈U,coronaDenominator f z ≠ 0){z:ℂ}(hz:z∈U):
    wirtingerZ (fun w=>wirtingerBar (coronaPhi f i) w) z=
      -conj (deriv (f i) z)*(coronaDenominator f z)⁻¹^2*coronaDenZ f z-
      conj (f i z)*(coronaDenominator f z)⁻¹^2*coronaDenZBar f z+
      2*conj (f i z)*(coronaDenominator f z)⁻¹^3*coronaDenBar f z*coronaDenZ f z:=by
  rw [wirtingerZ_eventuallyEq (coronaPhi_Bar_eventually f i hU hf hD hz)]
  have ha:∀j,AnalyticAt ℂ (f j) z:=fun j=>hf j z hz
  have hdiff:∀j,DifferentiableAt ℂ (f j) z:=fun j=>(ha j).differentiableAt
  have ht:DifferentiableAt ℝ (fun w=>(coronaDenominator f w)⁻¹) z:=actual_real_inv_diff (coronaDenominator_diff f hdiff) (hD z hz)
  have hF:=actual_real_conj_diff ((hdiff i).restrictScalars ℝ)
  have hF':=actual_real_conj_diff ((ha i).deriv.differentiableAt.restrictScalars ℝ)
  have hB:=coronaDenBar_diff f ha
  unfold coronaPhiBarFormula
  rw [wirtingerZ_sub (F:=fun w=>conj (deriv (f i) w)*(coronaDenominator f w)⁻¹)
    (G:=fun w=>conj (f i w)*(coronaDenominator f w)⁻¹^2*coronaDenBar f w)
    (hF'.mul ht) ((hF.mul (ht.pow 2)).mul hB),
    wirtingerZ_mul hF' ht,wirtingerZ_conj ((ha i).deriv.differentiableAt.restrictScalars ℝ),
    holomorphic_wirtingerBar (ha i).deriv.differentiableAt,
    wirtingerZ_mul (F:=fun w=>conj (f i w)*(coronaDenominator f w)⁻¹^2)
      (hF.mul (ht.pow 2)) hB,
    wirtingerZ_mul (G:=fun w=>(coronaDenominator f w)⁻¹^2) hF (ht.pow 2),
    wirtingerZ_conj ((hdiff i).restrictScalars ℝ),holomorphic_wirtingerBar (hdiff i),
    wirtingerZ_square ht,wirtingerZ_inv (coronaDenominator_diff f hdiff) (hD z hz),
    coronaDenominator_Z f hdiff,coronaDenBar_Z f ha]
  simp only [map_zero,mul_zero,zero_mul,zero_add,add_zero]
  ring

lemma coronaPhi_partition (f:ι→ℂ→ℂ){z:ℂ}(hD:coronaDenominator f z ≠ 0):
    ∑i,f i z*coronaPhi f i z=1:=by
  unfold coronaPhi
  simp_rw [←mul_assoc]
  rw [←Finset.sum_mul]
  change coronaDenominator f z*(coronaDenominator f z)⁻¹=1
  exact mul_inv_cancel₀ hD

def coronaRowW (f:ι→ℂ→ℂ)(z:ℂ):ℝ:=∑i,‖deriv (f i) z‖
lemma coronaRowW_nonneg (f:ι→ℂ→ℂ)(z:ℂ):0 ≤ coronaRowW f z:=
  Finset.sum_nonneg (fun i _=>norm_nonneg _)
lemma coronaRowW_one (f:ι→ℂ→ℂ)(z:ℂ)(i:ι):‖deriv (f i) z‖ ≤ coronaRowW f z:=
  Finset.single_le_sum (f:=fun i=>‖deriv (f i) z‖) (fun i _=>norm_nonneg _) (Finset.mem_univ i)

/-- True denominator, first and mixed derivative bounds. -/
lemma corona_den_budget (f:ι→ℂ→ℂ)(z:ℂ)(M:ℝ)(hM:0 ≤ M)(hF:∀i,‖f i z‖ ≤ M):
    ‖coronaDenZ f z‖ ≤ M*coronaRowW f z ∧ ‖coronaDenBar f z‖ ≤ M*coronaRowW f z ∧ ‖coronaDenZBar f z‖ ≤ (coronaRowW f z)^2:=by
  constructor
  · unfold coronaDenZ
    refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_mul,Complex.norm_conj]
    unfold coronaRowW
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _=>by
      rw [mul_comm M];exact mul_le_mul_of_nonneg_left (hF i) (norm_nonneg _))
  constructor
  · unfold coronaDenBar
    refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_mul,Complex.norm_conj]
    unfold coronaRowW
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_right (hF i) (norm_nonneg _))
  · unfold coronaDenZBar
    refine (norm_sum_le _ _).trans ?_
    simp_rw [norm_mul,Complex.norm_conj]
    calc
      _ ≤ ∑i,‖deriv (f i) z‖*coronaRowW f z:=
        Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (coronaRowW_one f z i) (norm_nonneg _))
      _=(coronaRowW f z)^2:=by rw [←Finset.sum_mul];change coronaRowW f z*coronaRowW f z=_;ring

/-- Actual phi calculus budget, inherited from the exact derivative
formulas rather than imposing independent bounds on fictitious jets. -/
theorem corona_true_phi_budget (f:ι→ℂ→ℂ)(i:ι){U:Set ℂ}(hU:IsOpen U)
    (hf:∀i,AnalyticOnNhd ℂ (f i) U)(hD:∀z∈U,coronaDenominator f z ≠ 0)
    {z:ℂ}(hz:z∈U)(M K:ℝ)(hM:0 ≤ M)(hK:0 ≤ K)
    (hF:∀i,‖f i z‖ ≤ M)(hInv:‖(coronaDenominator f z)⁻¹‖ ≤ K):
    ‖coronaPhi f i z‖ ≤ coronaPhiBound0 M K ∧ ‖wirtingerZ (coronaPhi f i) z‖ ≤ coronaPhiBound1 M K*coronaRowW f z ∧ ‖wirtingerBar (coronaPhi f i) z‖ ≤ coronaPhiBound1 M K*coronaRowW f z ∧ ‖wirtingerZ (fun w=>wirtingerBar (coronaPhi f i) w) z‖ ≤ coronaPhiBound2 M K*(coronaRowW f z)^2:=by
  have hdiff:∀j,DifferentiableAt ℂ (f j) z:=fun j=>(hf j z hz).differentiableAt
  have H:=corona_den_budget f z M hM hF
  rw [coronaPhi_Z f i hdiff (hD z hz),coronaPhi_Bar f i hdiff (hD z hz),
    coronaPhi_ZBar f i hU hf hD hz]
  exact corona_actual_phi_budget M K (coronaRowW f z) hM hK (coronaRowW_nonneg f z)
    (f i z) (deriv (f i) z) (coronaDenominator f z)⁻¹
    (coronaDenZ f z) (coronaDenBar f z) (coronaDenZBar f z)
    (hF i) (coronaRowW_one f z i) hInv H.1 H.2.1 H.2.2
end
end R157
