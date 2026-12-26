import R157.HardyParsevalRows
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Ring
namespace R157
open Set Filter
open scoped ENNReal Topology BigOperators InnerProductSpace ComplexConjugate lp
noncomputable section
set_option maxHeartbeats 1200000
variable {E F:Type*}
variable [NormedAddCommGroup E][InnerProductSpace ℂ E][CompleteSpace E]
variable [NormedAddCommGroup F][InnerProductSpace ℂ F][CompleteSpace F]

lemma hardy_kernel_mem {z:ℂ}(hz:‖z‖<1)(v:E):
    Memℓp (fun n:ℕ=>(conj z)^n•v) 2:=by
  have h:‖(‖z‖^2:ℝ)‖<1:=by rw [Real.norm_of_nonneg (sq_nonneg _)];nlinarith [norm_nonneg z]
  have hS:Summable (fun n:ℕ=>(‖z‖^2)^n*‖v‖^2):=
    Summable.mul_right (‖v‖^2) (summable_geometric_of_norm_lt_one h)
  have hSq:Summable (fun n:ℕ=>‖(conj z)^n•v‖^2):=by
    convert hS using 1
    funext n
    rw [norm_smul,norm_pow,Complex.norm_conj,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm n 2]
  exact memℓp_gen (by simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using hSq)
def hardyKernel (z:ℂ)(hz:‖z‖<1)(v:E):HardySeq E:=⟨fun n:ℕ=>(conj z)^n•v,hardy_kernel_mem hz v⟩
lemma hardyKernel_apply (z:ℂ)(hz:‖z‖<1)(v:E)(n:ℕ):hardyKernel z hz v n=(conj z)^n•v:=rfl
lemma hardyKernel_sq (z:ℂ)(hz:‖z‖<1)(v:E):
    ‖hardyKernel z hz v‖^2=(1-‖z‖^2)⁻¹*‖v‖^2:=by
  rw [hardy_norm_sq]
  have h:‖(‖z‖^2:ℝ)‖<1:=by rw [Real.norm_of_nonneg (sq_nonneg _)];nlinarith [norm_nonneg z]
  calc
    _=∑'n:ℕ,(‖z‖^2)^n*‖v‖^2:=by
      apply tsum_congr
      intro n
      rw [hardyKernel_apply,norm_smul,norm_pow,Complex.norm_conj,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm n 2]
    _=_:=by rw [tsum_mul_right,tsum_geometric_of_norm_lt_one h]

lemma toeplitz_coeff_bounded (P:ℕ→E→L[ℂ]F)(T:HardySeq E→L[ℂ]HardySeq F)
    (hT:ToeplitzColumns P T)(n:ℕ):‖P n‖ ≤ ‖T‖:=by
  apply ContinuousLinearMap.opNorm_le_bound (P n) (norm_nonneg T)
  intro x
  have H:‖T (lp.single 2 0 x) n‖ ≤ ‖T (lp.single 2 0 x)‖:=lp.norm_apply_le_norm (by norm_num) _ _
  rw [hT,if_pos (Nat.zero_le _),Nat.sub_zero] at H
  refine H.trans ?_
  simpa only [lp.norm_single (by norm_num:0<(2:ℝ≥0∞))] using T.le_opNorm (lp.single 2 0 x)

def hardySymbol (P:ℕ→E→L[ℂ]F)(z:ℂ):E→L[ℂ]F:=∑' n:ℕ,z^n•P n

lemma hardySymbol_summable (P:ℕ→E→L[ℂ]F)(T:HardySeq E→L[ℂ]HardySeq F)
    (hT:ToeplitzColumns P T){z:ℂ}(hz:‖z‖<1):Summable (fun n:ℕ=>z^n•P n):=by
  apply Summable.of_norm
  have hG:Summable (fun n:ℕ=>‖z‖^n*‖T‖):=
    Summable.mul_right ‖T‖ (summable_geometric_of_norm_lt_one (show ‖(‖z‖:ℝ)‖<1 by simpa using hz))
  apply Summable.of_nonneg_of_le (fun n=>norm_nonneg (z^n•P n)) (fun n=>?_) hG
  rw [norm_smul,norm_pow]
  exact mul_le_mul_of_nonneg_left (toeplitz_coeff_bounded P T hT n) (by positivity)

lemma hardySymbol_apply (P:ℕ→E→L[ℂ]F)(T:HardySeq E→L[ℂ]HardySeq F)
    (hT:ToeplitzColumns P T){z:ℂ}(hz:‖z‖<1)(x:E):
    hardySymbol P z x=∑' n:ℕ,z^n•P n x:=by
  have H:HasSum (fun n:ℕ=>(z^n•P n) x) (hardySymbol P z x):=
    (hardySymbol_summable P T hT hz).hasSum.mapL (ContinuousLinearMap.apply ℂ F x)
  exact H.tsum_eq.symm

/-- Exact actual reproducing-kernel adjoint equation, derived from the
physical unilateral coefficient column and actual geometric kernel. -/
theorem hardy_toeplitz_kernel_identity (P:ℕ→E→L[ℂ]F)(T:HardySeq E→L[ℂ]HardySeq F)
    (hT:ToeplitzColumns P T){z:ℂ}(hz:‖z‖<1)(v:F):
    T.adjoint (hardyKernel z hz v)=hardyKernel z hz ((hardySymbol P z).adjoint v):=by
  apply lp.ext
  funext j
  change (T.adjoint (hardyKernel z hz v)) j=hardyKernel z hz ((hardySymbol P z).adjoint v) j
  apply ext_inner_left ℂ
  intro x
  have H:=lp.inner_single_left (𝕜:=ℂ) j x (T.adjoint (hardyKernel z hz v))
  rw [←H,ContinuousLinearMap.adjoint_inner_right,lp.inner_eq_tsum]
  have hSum:∀i:ℕ,inner ℂ (T (lp.single 2 j x) i) (hardyKernel z hz v i)=
      if j ≤ i then (conj z)^i*inner ℂ (P (i-j) x) v else 0:=by
    intro i
    rw [hT,hardyKernel_apply]
    split_ifs <;> simp [inner_smul_right]
  simp_rw [hSum]
  rw [hardyKernel_apply,inner_smul_right,ContinuousLinearMap.adjoint_inner_right]
  -- shift the genuine one-sided sum by j; every omitted early term is zero.
  have hShift:(∑' i:ℕ, if j ≤ i then (conj z)^i*inner ℂ (P (i-j) x) v else 0)=
      ∑' n:ℕ,(conj z)^(n+j)*inner ℂ (P n x) v:=by
    have hS:Summable (fun i:ℕ=>if j ≤ i then (conj z)^i*inner ℂ (P (i-j) x) v else 0):=by
      simpa only [hSum] using lp.summable_inner (𝕜:=ℂ) (T (lp.single 2 j x)) (hardyKernel z hz v)
    have h:=hS.sum_add_tsum_nat_add j
    have hZero:(∑ i∈Finset.range j,if j ≤ i then (conj z)^i*inner ℂ (P (i-j) x) v else 0)=0:=by
      apply Finset.sum_eq_zero
      intro i hi
      exact if_neg (not_le_of_gt (Finset.mem_range.mp hi))
    rw [hZero,zero_add] at h
    exact h.symm.trans (tsum_congr fun n=>by rw [if_pos (by omega: j ≤ n+j),Nat.add_sub_cancel])
  rw [hShift]
  have hFact:∀n:ℕ,(conj z)^(n+j)*inner ℂ (P n x) v=
      (conj z)^j*((conj z)^n*inner ℂ (P n x) v):=by
    intro n
    rw [pow_add]
    ring
  simp_rw [hFact]
  rw [tsum_mul_left]
  congr 1
  have hP:=hardySymbol_summable P T hT hz
  have hTen:HasSum (fun n:ℕ=>inner ℂ (z^n•P n x) v) (inner ℂ (hardySymbol P z x) v):=by
    let C:F→L[ℝ]ℂ:=Complex.conjCLE.toContinuousLinearMap.comp ((innerSL ℂ v).restrictScalars ℝ)
    have H:=hP.hasSum.mapL (ContinuousLinearMap.apply ℂ F x)
    have H':HasSum (fun n:ℕ=>(z^n•P n) x) (hardySymbol P z x):=H
    have hC:∀y:F,C y=inner ℂ y v:=by
      intro y
      change conj (inner ℂ v y)=inner ℂ y v
      exact inner_conj_symm _ _
    simpa only [hC,ContinuousLinearMap.smul_apply] using H'.mapL C
  simpa [inner_smul_left,map_pow] using hTen.tsum_eq

/-- Uniform operator-symbol bounds and lower fiber estimate are actual
consequences of boundedness and bounded-below analysis. In finite
dimensions the latter is the stated PP*≥λI condition. -/
theorem hardy_symbol_bounds_actual (P:ℕ→E→L[ℂ]F)(T:HardySeq E→L[ℂ]HardySeq F)
    (hT:ToeplitzColumns P T){c:ℝ}(hc:0 ≤ c)
    (hLower:∀y:HardySeq F,c*‖y‖ ≤ ‖T.adjoint y‖)
    {z:ℂ}(hz:‖z‖<1):
    ∀v:F,c*‖v‖ ≤ ‖(hardySymbol P z).adjoint v‖ ∧ ‖(hardySymbol P z).adjoint v‖ ≤ ‖T‖*‖v‖:=by
  intro v
  have hUpper:=T.adjoint.le_opNorm (hardyKernel z hz v)
  have hLow:=hLower (hardyKernel z hz v)
  rw [hardy_toeplitz_kernel_identity P T hT hz v,LinearIsometryEquiv.norm_map] at hUpper
  rw [hardy_toeplitz_kernel_identity P T hT hz v] at hLow
  have hK:0≤(1-‖z‖^2)⁻¹:=inv_nonneg.mpr (by nlinarith [norm_nonneg z])
  have hSq:∀x:E,‖hardyKernel z hz x‖=√((1-‖z‖^2)⁻¹)*‖x‖:=by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1
    rw [hardyKernel_sq,mul_pow,Real.sq_sqrt hK]
  have hSqF:∀x:F,‖hardyKernel z hz x‖=√((1-‖z‖^2)⁻¹)*‖x‖:=by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1
    rw [hardyKernel_sq,mul_pow,Real.sq_sqrt hK]
  simp only [hSq,hSqF] at hLow hUpper
  have hPos:0<Real.sqrt ((1-‖z‖^2)⁻¹):=Real.sqrt_pos.mpr (inv_pos.mpr (by nlinarith [norm_nonneg z]))
  constructor
  · apply (mul_le_mul_iff_right₀ hPos).mp
    simpa [mul_left_comm,mul_comm,mul_assoc] using hLow
  · apply (mul_le_mul_iff_right₀ hPos).mp
    simpa [mul_left_comm,mul_comm,mul_assoc] using hUpper
end
end R157
