import R427.ScalarFactor
namespace R427
open Set Filter Complex Finset Metric Topology
open scoped BigOperators ComplexInnerProductSpace ENNReal
noncomputable section
open Classical
set_option maxHeartbeats 3000000
local notation "conj" => starRingEnd ℂ
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Actual Taylor evaluation on the Hilbert space H²=ℓ². -/
def hardyEval (u : L2Seq E) (z : ℂ) : E := ∑' n,z^n • u n
lemma hardyEval_norm_summable (u : L2Seq E) (z : unitDisk) :
    Summable (fun n=>‖z.1^n • u n‖) := by
  have H : ‖z.1‖<1 := (mem_unitDisk_iff _).mp z.prop
  apply ((summable_geometric_of_norm_lt_one (show ‖‖z.1‖‖<1 by simpa using H)).mul_right ‖u‖).of_nonneg_of_le
    (fun _=>norm_nonneg _)
  intro n
  rw [norm_smul,norm_pow]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) u n) (pow_nonneg (norm_nonneg _) _)
lemma hardyEval_hasSum (u : L2Seq E) (z : unitDisk) : HasSum (fun n=>z.1^n • u n) (hardyEval u z.1) :=
  (hardyEval_norm_summable u z).of_norm.hasSum

def hardyKernel (z : unitDisk) (a : E) : L2Seq E := l2Seq_ofSummable (fun n=>conj z.1^n • a) <| by
  have hz : ‖z.1‖<1 := (mem_unitDisk_iff _).mp z.prop
  have hsq : ‖‖z.1‖^2‖<1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg z.1]
  have H : Summable (fun n : ℕ=>(‖z.1‖^2)^n * ‖a‖^2) := (summable_geometric_of_norm_lt_one hsq).mul_right (‖a‖^2)
  simpa only [norm_smul,norm_pow,Complex.norm_conj,mul_pow,pow_right_comm] using H
@[simp] lemma hardyKernel_apply (z : unitDisk) (a : E) (n : ℕ) : hardyKernel z a n=conj z.1^n • a := rfl
lemma hardyKernel_eval (z : unitDisk) (a : E) (u : L2Seq E) :
    inner ℂ (hardyKernel z a) u=inner ℂ a (hardyEval u z.1) := by
  rw [lp.inner_eq_tsum]
  have H := (innerSL ℂ a).hasSum (hardyEval_hasSum u z)
  change HasSum (fun n=>inner ℂ a (z.1^n • u n)) (inner ℂ a (hardyEval u z.1)) at H
  rw [← H.tsum_eq]
  apply tsum_congr
  intro n
  simp [hardyKernel_apply,inner_smul_left,map_pow,starRingEnd_self_apply,inner_smul_right]
lemma hardyKernel_pair (z t : unitDisk) (a b : E) :
    inner ℂ (hardyKernel z a) (hardyKernel t b)=inner ℂ a b*(1-diskCross z t)⁻¹ := by
  rw [lp.inner_eq_tsum]
  have H : ∀ n,inner ℂ (hardyKernel z a n) (hardyKernel t b n)=
      inner ℂ a b*diskCross z t^n := by
    intro n
    simp only [hardyKernel_apply,inner_smul_left,inner_smul_right,map_pow,starRingEnd_self_apply,diskCross,mul_pow]
    ring
  simp_rw [H]
  rw [tsum_mul_left,tsum_geometric_of_norm_lt_one (diskCross_norm_lt z t)]

/-- An actual bounded multiplication operator, specified by its action on
all analytic Taylor evaluations; this is an operator identity, not a norm
or positivity hypothesis. -/
def IsHardyRowMultiplier (F : ℂ→(E→L[ℂ] ℂ)) (M : L2Seq E→L[ℂ] L2Seq ℂ) : Prop :=
  ∀ u : L2Seq E,∀ z : unitDisk,hardyEval (M u) z.1=F z.1 (hardyEval u z.1)
lemma hardyRow_adjoint_kernel {F : ℂ→(E→L[ℂ] ℂ)} {M : L2Seq E→L[ℂ] L2Seq ℂ}
    (hM : IsHardyRowMultiplier F M) (z : unitDisk) :
    M.adjoint (hardyKernel z (1:ℂ))=hardyKernel z ((F z.1).adjoint 1) := by
  apply ext_inner_right ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left,hardyKernel_eval,hM,hardyKernel_eval,ContinuousLinearMap.adjoint_inner_left]

/-- A bounded positive diagonal square root on H², with no assumed inverse
at zero weights. -/
def hardyDiagRoot (s : ℕ→ℝ) (hs0 : ∀ n,0≤s n) (hs1 : ∀ n,s n≤1) : L2Seq ℂ→L[ℂ] L2Seq ℂ :=
  l2Diag (fun n=>commonScale (s n)) 1 (by norm_num) (fun n=>commonScale_norm_le (hs1 n))
lemma hardyDiagRoot_apply (s : ℕ→ℝ) (hs0 : ∀ n,0≤s n) (hs1 : ∀ n,s n≤1) (u : L2Seq ℂ) (n : ℕ) :
    hardyDiagRoot s hs0 hs1 u n=(Real.sqrt (s n):ℂ)*u n := rfl
lemma hardyDiagRoot_energy (s : ℕ→ℝ) (hs0 : ∀ n,0≤s n) (hs1 : ∀ n,s n≤1) (u : L2Seq ℂ) :
    ‖hardyDiagRoot s hs0 hs1 u‖^2=∑' n,s n*‖u n‖^2 := by
  rw [l2Seq_norm_sq]
  apply tsum_congr
  intro n
  rw [hardyDiagRoot_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (hs0 _)]
lemma hardyDiagRoot_kernel_pair (s : ℕ→ℝ) (hs0 : ∀ n,0≤s n) (hs1 : ∀ n,s n≤1) (z t : unitDisk) :
    inner ℂ (hardyDiagRoot s hs0 hs1 (hardyKernel z (1:ℂ))) (hardyDiagRoot s hs0 hs1 (hardyKernel t (1:ℂ)))=
      ∑' n,(s n:ℂ)*diskCross z t^n := by
  rw [lp.inner_eq_tsum]
  apply tsum_congr
  intro n
  simp only [hardyDiagRoot_apply,hardyKernel_apply,smul_eq_mul,mul_one,RCLike.inner_apply,map_mul,map_pow,
    Complex.conj_ofReal,starRingEnd_self_apply,diskCross,mul_pow]
  have H : (Real.sqrt (s n):ℂ)*(Real.sqrt (s n):ℂ)=(s n:ℂ) := by
    rw [← Complex.ofReal_mul,← sq,Real.sq_sqrt (hs0 n)]
  linear_combination (z.1^n*(conj t.1)^n)*H

end
end R427
