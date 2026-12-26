import R157.HardyScalarGap
import Mathlib.Topology.MetricSpace.HausdorffDistance
namespace R157
open Set Filter Metric Complex
open scoped Topology lp ComplexConjugate
noncomputable section
set_option maxHeartbeats 1000000

lemma hardyZeroFree_norm_pos {a:ScalarHardy}(ha:HardyZeroFree a):0<‖a‖:=by
  apply norm_pos_iff.mpr
  intro hz
  have h:=ha 0 (mem_ball_self zero_lt_one)
  rw [hardyScalar_zero,hz] at h
  exact h rfl

lemma hardy_zeroFree_homogeneous_coefficient (j:ℕ){a:ScalarHardy}(hZ:HardyZeroFree a):
    ‖a j‖ ≤ hardyCoeffSup j*‖a‖:=by
  have hn:=hardyZeroFree_norm_pos hZ
  let c:ℂ:=((‖a‖⁻¹:ℝ):ℂ)
  have hc:c ≠ 0:=by unfold c;exact_mod_cast inv_ne_zero hn.ne'
  let b:=c•a
  have hB:‖b‖=1:=by
    unfold b c
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne']
  have H:=hardyCoeff_le_sup j b hB.le (hardyZeroFree_smul hZ hc)
  change ‖c*a j‖ ≤ hardyCoeffSup j at H
  rw [norm_mul,show ‖c‖=‖a‖⁻¹ by unfold c;rw [Complex.norm_real,Real.norm_of_nonneg (inv_nonneg.mpr hn.le)],
    ←div_eq_inv_mul] at H
  exact (div_le_iff₀ hn).1 H

/-- Exact distance to the honest zero-free scalar Hardy class, using the
actual Hilbert coefficient metric and a sequence approaching the
supremum. This is the coefficient-space half of Corollary 6.4;
identification with the affine Riesz closure is a separate receiver. -/
theorem actual_zeroFree_Hardy_distance (j:ℕ)(hj:0<j):
    infDist (hardyMonomial j) {a:ScalarHardy|HardyZeroFree a}=
      Real.sqrt (1-hardyCoeffSup j^2):=by
  let C:=hardyCoeffSup j
  let S:Set ScalarHardy:={a|HardyZeroFree a}
  have hC:0<C:=hardyCoeffSup_pos j hj
  have hC1:C<1:=hardyCoeffSup_lt_one j hj
  have hRad:0 ≤ 1-C^2:=by nlinarith
  have hS:S.Nonempty:=⟨hardyMonomial 0,by
    intro z hz;simp [hardyMonomial_fun]⟩
  change infDist (hardyMonomial j) S=Real.sqrt (1-C^2)
  apply le_antisymm
  · have hSeq:∀n:ℕ,∃b:ScalarHardy,‖b‖ ≤ 1 ∧ HardyZeroFree b ∧ (b j).re>C*hardyNearOne n:=by
      intro n
      have hLt:C*hardyNearOne n<C:=mul_lt_of_lt_one_right hC (hardyNearOne_lt n)
      obtain ⟨t,⟨a,ha,hZ,ht⟩,hT⟩:=exists_lt_of_lt_csSup (hardyCoeffSet_nonempty j)
        (show C*hardyNearOne n<hardyCoeffSup j from hLt)
      have hJ:0<‖a j‖:=by rw [ht] at hT;exact (mul_pos hC (hardyNearOne_pos n)).trans hT
      obtain ⟨b,hN,hb,hFree⟩:=hardyScalar_phase a j (norm_pos_iff.mp hJ)
      refine ⟨b,hN.trans_le ha,hFree hZ,?_⟩
      rwa [hb,Complex.ofReal_re,←ht]
    choose b hb hBz hB using hSeq
    let a:=fun n=>(C:ℂ)•b n
    have hA:∀n,HardyZeroFree (a n):=fun n=>
      hardyZeroFree_smul (hBz n) (by exact_mod_cast hC.ne')
    have hNorm:∀n,‖a n‖ ≤ C:=by
      intro n
      unfold a
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hC.le]
      exact mul_le_of_le_one_right hC.le (hb n)
    have hReal:∀n,(a n j).re=C*(b n j).re:=by
      intro n
      change ((C:ℂ)*b n j).re=_
      simp [Complex.mul_re]
    have hInf:∀n,infDist (hardyMonomial j) S^2 ≤ 1+C^2-2*C^2*hardyNearOne n:=by
      intro n
      have hD:infDist (hardyMonomial j) S ≤ ‖hardyMonomial j-a n‖:=by
        rw [←dist_eq_norm]
        exact infDist_le_dist_of_mem (hA n)
      refine (pow_le_pow_left₀ infDist_nonneg hD 2).trans ?_
      rw [hardyScalar_distance_sq,hReal]
      nlinarith [hNorm n,norm_nonneg (a n),mul_lt_mul_of_pos_left (hB n) hC]
    have hL:Tendsto (fun n=>1+C^2-2*C^2*hardyNearOne n) atTop (𝓝 (1-C^2)):=by
      convert tendsto_const_nhds.sub (tendsto_const_nhds.mul hardyNearOne_tendsto) using 1 <;> ring
    have hD:=ge_of_tendsto hL (Eventually.of_forall hInf)
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hRad]
    exact hD
  · apply (le_infDist hS).2
    intro a ha
    have hZ:HardyZeroFree a:=ha
    rw [dist_eq_norm]
    have hCoef:=hardy_zeroFree_homogeneous_coefficient j hZ
    have hRe:(a j).re ≤ C*‖a‖:=(Complex.re_le_norm _).trans hCoef
    have hD:1-C^2 ≤ ‖hardyMonomial j-a‖^2:=by
      rw [hardyScalar_distance_sq]
      nlinarith [sq_nonneg (‖a‖-C),hRe]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rwa [Real.sq_sqrt hRad]

theorem actual_zeroFree_Hardy_distance_positive (j:ℕ)(hj:0<j):
    0 < infDist (hardyMonomial j) {a:ScalarHardy|HardyZeroFree a}:=by
  rw [actual_zeroFree_Hardy_distance j hj]
  apply Real.sqrt_pos.2
  nlinarith [hardyCoeffSup_lt_one j hj,hardyCoeffSup_pos j hj]

theorem actual_zeroFree_Hardy_first_distance:
    infDist (hardyMonomial 1) {a:ScalarHardy|HardyZeroFree a}=Real.sqrt (1-2/Real.exp 1):=by
  rw [actual_zeroFree_Hardy_distance 1 (by norm_num),hardyCoeffSup_one_exact,Real.sq_sqrt (by positivity)]
end
end R157
