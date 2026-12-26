import R157.HardyParsevalCompletion
import R157.HardyActualMultiplier
namespace R157
open Set Filter Metric Finset Function
open scoped Topology ENNReal lp BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {d m n:ℕ}{A:Aut (d+1)}
abbrev HardyMatrixCoeffSpace (m n:ℕ):=ℓ²(ℕ×Fin n,VChannel m)

lemma hardyMatrixData_lp_mem (P:HardyMatrixData m n):
    Memℓp (fun v:ℕ×Fin n=>P.coeff v.1 (channelBasis n v.2)) 2:=by
  apply memℓp_gen
  change Summable (fun v:ℕ×Fin n=>‖P.coeff v.1 (channelBasis n v.2)‖^((2:ℝ≥0∞).toReal))
  norm_num
  apply (summable_prod_of_nonneg (fun i:ℕ×Fin n=>sq_nonneg (‖P.coeff i.1 (channelBasis n i.2)‖))).2
  exact ⟨fun _=>(hasSum_fintype _).summable,by simpa only [tsum_fintype] using P.H2⟩
def hardyDataToLp (P:HardyMatrixData m n):HardyMatrixCoeffSpace m n:=
  ⟨fun v=>P.coeff v.1 (channelBasis n v.2),hardyMatrixData_lp_mem P⟩
lemma hardyDataToLp_apply (P:HardyMatrixData m n)(j:ℕ)(β:Fin n):
    hardyDataToLp P (j,β)=P.coeff j (channelBasis n β):=rfl
def hardyDataFromLp (a:HardyMatrixCoeffSpace m n):HardyMatrixData m n where
  coeff j:=finiteRankColumns (fun β=>a (j,β))
  H2:=by
    simp only [finiteRankColumns_basis]
    have H:Summable (fun i:ℕ×Fin n=>‖a i‖^2):=by
      simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using (lp.memℓp a).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
    simpa only [tsum_fintype] using ((summable_prod_of_nonneg (fun i:ℕ×Fin n=>sq_nonneg (‖a i‖))).1 H).2

/-- Matrix Hardy coefficients are exactly a genuine Hilbert ℓ² space
of all columns at all nonnegative levels, not an artificial norm. -/
def hardyDataLpEquiv (m n:ℕ):HardyMatrixData m n≃HardyMatrixCoeffSpace m n where
  toFun:=hardyDataToLp
  invFun:=hardyDataFromLp
  left_inv P:=by
    apply HardyMatrixData_coeff_ext
    funext j
    change finiteRankColumns (fun β=>P.coeff j (channelBasis n β))=_
    exact channel_from_columns (P.coeff j)
  right_inv a:=by
    apply lp.ext
    funext v
    rcases v with ⟨j,β⟩
    change finiteRankColumns (fun i=>a (j,i)) (channelBasis n β)=a (j,β)
    rw [finiteRankColumns_basis]

def hardyMatrixSub (P Q:HardyMatrixData m n):HardyMatrixData m n:=
  hardyDataFromLp (hardyDataToLp P-hardyDataToLp Q)
lemma hardyMatrixSub_coeff (P Q:HardyMatrixData m n)(j:ℕ):
    (hardyMatrixSub P Q).coeff j=P.coeff j-Q.coeff j:=by
  apply channel_ext_of_basis
  intro β
  change finiteRankColumns (fun i=>(hardyDataToLp P-hardyDataToLp Q) (j,i)) (channelBasis n β)=_
  rw [finiteRankColumns_basis,lp.coeFn_sub,Pi.sub_apply,hardyDataToLp_apply,hardyDataToLp_apply,ContinuousLinearMap.sub_apply]

lemma physical_hardy_column_difference_sq (R:ReferenceMultiwavelet A m)(P Q:HardyMatrixData m n)(β:Fin n):
    ‖physicalHardyGenerator R P β-physicalHardyGenerator R Q β‖^2=
      ∑'j:ℕ,‖P.coeff j (channelBasis n β)-Q.coeff j (channelBasis n β)‖^2:=by
  unfold physicalHardyGenerator
  rw [←map_sub,LinearIsometryEquiv.norm_map,←map_sub,LinearIsometryEquiv.norm_map,←map_sub,
    LinearIsometry.norm_map,lp_square_norm]
  rfl

/-- True isometry of the coefficient difference to the source
tuple's product Hilbert norm; this fixes the exact closure topology. -/
theorem actual_Hardy_tuple_difference_energy (R:ReferenceMultiwavelet A m)(P Q:HardyMatrixData m n):
    ∑β:Fin n,‖physicalHardyGenerator R P β-physicalHardyGenerator R Q β‖^2=
      ‖hardyDataToLp P-hardyDataToLp Q‖^2:=by
  let a:=hardyDataToLp P-hardyDataToLp Q
  have hS:Summable (fun i:ℕ×Fin n=>‖a i‖^2):=by
    simpa [ENNReal.toReal_natCast,Real.rpow_natCast] using (lp.memℓp a).summable (by norm_num:0<(2:ℝ≥0∞).toReal)
  have hC:∀j β,a (j,β)=P.coeff j (channelBasis n β)-Q.coeff j (channelBasis n β):=by intro j β;rfl
  simp only [physical_hardy_column_difference_sq,lp_square_norm]
  change (∑β:Fin n,∑'j:ℕ,‖a (j,β)‖^2)=∑'i:ℕ×Fin n,‖a i‖^2
  have hS':Summable (fun i:Fin n×ℕ=>‖a (i.2,i.1)‖^2):=
    (Equiv.prodComm (Fin n) ℕ).summable_iff.mpr hS
  have H:(∑'i:Fin n×ℕ,‖a (i.2,i.1)‖^2)=∑'β:Fin n,∑'j:ℕ,‖a (j,β)‖^2:=
    hS'.tsum_prod' (fun β=>((summable_prod_of_nonneg (fun i:Fin n×ℕ=>sq_nonneg (‖a (i.2,i.1)‖))).1 hS').1 β)
  have HC:(∑'i:Fin n×ℕ,‖a (i.2,i.1)‖^2)=∑'i:ℕ×Fin n,‖a i‖^2:=
    (Equiv.prodComm (Fin n) ℕ).tsum_eq (fun i:ℕ×Fin n=>‖a i‖^2)
  simpa only [tsum_fintype] using H.symm.trans HC

lemma hardy_coeff_difference_bound (P Q:HardyMatrixData m n)(j:ℕ):
    ‖P.coeff j-Q.coeff j‖ ≤ (n:ℝ)*‖hardyDataToLp P-hardyDataToLp Q‖:=by
  refine (hardyMatrix_opNorm_le_sum_columns (P.coeff j-Q.coeff j)).trans ?_
  calc
    _ ≤ ∑β:Fin n,‖hardyDataToLp P-hardyDataToLp Q‖:=by
      apply Finset.sum_le_sum
      intro β hβ
      change ‖(hardyDataToLp P-hardyDataToLp Q) (j,β)‖ ≤ _
      exact lp.norm_apply_le_norm (by norm_num:(2:ℝ≥0∞) ≠ 0) _ _
    _=_:=by simp [Finset.sum_const,nsmul_eq_mul]

lemma hardySymbol_sub (P Q:HardyMatrixData m n){z:ℂ}(hz:‖z‖<1):
    hardySymbol P.coeff z-hardySymbol Q.coeff z=hardySymbol (hardyMatrixSub P Q).coeff z:=by
  have hP:Summable (fun j=>z^j•P.coeff j):=Summable.of_norm
    (by simpa [norm_smul,norm_pow,mul_comm] using hardyMatrix_radial_abs P (norm_nonneg z) hz)
  have hQ:Summable (fun j=>z^j•Q.coeff j):=Summable.of_norm
    (by simpa [norm_smul,norm_pow,mul_comm] using hardyMatrix_radial_abs Q (norm_nonneg z) hz)
  unfold hardySymbol
  rw [←hP.tsum_sub hQ]
  apply tsum_congr
  intro j
  rw [hardyMatrixSub_coeff,smul_sub]

/-- Uniform coefficient-space stability of actual Hardy matrix
symbols on every compact subdisk. This is sufficient for genuine
Hurwitz necessity on determinants. -/
theorem actual_Hardy_symbol_local_uniform_bound (P Q:HardyMatrixData m n){r:ℝ}(hr:0 ≤ r)(hr1:r<1)
    {z:ℂ}(hz:‖z‖ ≤ r):
    ‖hardySymbol P.coeff z-hardySymbol Q.coeff z‖≤
      (n:ℝ)*‖hardyDataToLp P-hardyDataToLp Q‖/(1-r):=by
  let C:ℝ:=(n:ℝ)*‖hardyDataToLp P-hardyDataToLp Q‖
  have hC:0 ≤ C:=by unfold C;positivity
  have hZ:‖z‖<1:=hz.trans_lt hr1
  rw [hardySymbol_sub P Q hZ]
  unfold hardySymbol
  have H:Summable (fun j=>‖z^j•(hardyMatrixSub P Q).coeff j‖):=by
    simpa [norm_smul,norm_pow,mul_comm] using hardyMatrix_radial_abs (hardyMatrixSub P Q) (norm_nonneg z) hZ
  refine (norm_tsum_le_tsum_norm H).trans ?_
  have hS:Summable (fun j=>C*r^j):=
    (Summable.mul_left C (summable_geometric_of_norm_lt_one (show ‖r‖ < 1 by simpa [Real.norm_of_nonneg hr] using hr1)))
  refine (H.tsum_le_tsum (fun j=>?_ ) hS).trans_eq ?_
  · rw [norm_smul,norm_pow,hardyMatrixSub_coeff]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz _) (hardy_coeff_difference_bound P Q j)
      (norm_nonneg _) (pow_nonneg hr _)).trans_eq (mul_comm _ _)
  · rw [tsum_mul_left,tsum_geometric_of_lt_one hr hr1,←div_eq_mul_inv]
end
end R157
