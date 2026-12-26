import R157.HardyVectorRadial
import R157.HardyCauchyAction
import R157.PhysicalHardyTuple
import R157.HardyKernelNecessity
namespace R157
open Real
open MeasureTheory
open Set Filter Metric Complex Finset
open scoped Topology ENNReal lp BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 1400000
variable {m n:ℕ}

lemma hardyMatrix_opNorm_le_sum_columns (P:VChannel n→L[ℂ]VChannel m):
    ‖P‖≤∑β:Fin n,‖P (channelBasis n β)‖:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg (fun _ _=>norm_nonneg _))
  intro v
  have hv:∑β:Fin n,v β•channelBasis n β=v:=(EuclideanSpace.basisFun (Fin n) ℂ).sum_repr _
  conv_lhs=>rw [←hv]
  rw [map_sum]
  refine (norm_sum_le _ _).trans ?_
  simp only [map_smul,norm_smul]
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro β hβ
  rw [mul_comm _ ‖v‖]
  exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v β) (norm_nonneg _)

lemma hardyMatrix_uniform_coeff_bound (P:HardyMatrixData m n):
    ∃B:ℝ,0≤B∧∀j,‖P.coeff j‖≤B:=by
  let S:=∑'j:ℕ,∑β:Fin n,‖P.coeff j (channelBasis n β)‖^2
  have hS:0≤S:=tsum_nonneg (fun _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  refine ⟨(n:ℝ)*Real.sqrt S,by positivity,?_⟩
  intro j
  refine (hardyMatrix_opNorm_le_sum_columns (P.coeff j)).trans ?_
  have hJ:∑β:Fin n,‖P.coeff j (channelBasis n β)‖^2≤S:=by
    simpa only [Finset.sum_singleton,S] using
      P.H2.sum_le_tsum ({j}:Finset ℕ) (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))
  calc
    _≤∑β:Fin n,Real.sqrt S:=Finset.sum_le_sum (fun β _=>by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt hS]
      exact (Finset.single_le_sum (fun β _=>sq_nonneg (‖P.coeff j (channelBasis n β)‖))
        (Finset.mem_univ β)).trans hJ)
    _=_:=by simp [Finset.sum_const]

lemma hardyMatrix_radial_abs (P:HardyMatrixData m n){r:ℝ}(hr:0≤r)(hr1:r<1):
    Summable (fun j=>‖P.coeff j‖*r^j):=by
  obtain ⟨B,hB,hC⟩:=hardyMatrix_uniform_coeff_bound P
  have hG:Summable (fun j:ℕ=>B*r^j):=Summable.mul_left B
    (summable_geometric_of_norm_lt_one (show ‖r‖ < 1 by simpa [Real.norm_of_nonneg hr] using hr1))
  exact Summable.of_nonneg_of_le (fun _=>by positivity)
    (fun j=>mul_le_mul_of_nonneg_right (hC j) (pow_nonneg hr _)) hG

lemma vectorSeries_continuousOn_sphere (a:ℕ→ChannelVector m){r:ℝ}(hr:0<r)
    (hA:Summable (fun j=>‖a j‖*r^j)):
    ContinuousOn (vectorSeries a) (sphere 0 r):=by
  have hU:TendstoUniformlyOn (fun N z=>∑j∈Finset.range N,z^j•a j)
      (vectorSeries a) atTop (sphere 0 r):=
    tendstoUniformlyOn_tsum_nat hA (fun j z hz=>by
      rw [norm_smul,norm_pow,show ‖z‖=r by simpa [Metric.mem_sphere,dist_zero_right] using hz,mul_comm])
  exact hU.continuousOn (Frequently.of_forall (fun N=>
    (show Continuous (fun z:ℂ=>∑j∈Finset.range N,z^j•a j) by fun_prop).continuousOn))

lemma actual_Hardy_product_series (P:HardyMatrixData m n)(a:HardySeq (VChannel n))
    {z:ℂ}(hz:‖z‖<1):
    vectorSeries (actionConvolution P.coeff a) z=hardySymbol P.coeff z (vectorSeries a z):=by
  have hP:Summable (fun j=>‖z^j•P.coeff j‖):=by
    simpa [norm_smul,norm_pow,mul_comm] using hardyMatrix_radial_abs P (norm_nonneg z) hz
  have hA:Summable (fun j=>‖z^j•a j‖):=by
    simpa [norm_smul,norm_pow,mul_comm] using lpVector_abs_radial a (norm_nonneg z) hz
  have H:=(action_cauchy_product (fun j=>z^j•P.coeff j) (fun j=>z^j•a j) hP hA).2
  simp_rw [weighted_actionConvolution] at H
  exact H.symm

/-- Actual bounded Hardy matrix multiplication constructed from the
literal pointwise symbol bound and radial Parseval, with no assumed
multiplier theorem. It works for every complex coefficient input. -/
theorem actual_Hardy_convolution_energy (P:HardyMatrixData m n)(C:ℝ)(hC:0≤C)
    (hBound:∀z:ℂ,‖z‖<1→‖hardySymbol P.coeff z‖≤C)(a:HardySeq (VChannel n)):
    ∃hMem:Memℓp (actionConvolution P.coeff a) 2,
      ‖(⟨actionConvolution P.coeff a,hMem⟩:HardySeq (VChannel m))‖≤C*‖a‖:=by
  let b:=actionConvolution P.coeff a
  have hAbs:∀ r:ℝ,0 < r → r < 1 → Summable (fun j=>‖b j‖*r^j):=
    fun r hr hr1=>weighted_action_absolute P.coeff a hr.le
      (hardyMatrix_radial_abs P hr.le hr1) (lpVector_abs_radial a hr.le hr1)
  apply vector_radial_energy_to_lp b (C*‖a‖) (by positivity) hAbs
  intro r hr hr1
  have hEq:∀z∈sphere (0:ℂ) r,‖vectorSeries b z‖^2≤C^2*‖vectorSeries a z‖^2:=by
    intro z hz
    have hZ:‖z‖<1:=by rw [show ‖z‖=r by simpa [Metric.mem_sphere,dist_zero_right] using hz];exact hr1
    unfold b
    rw [actual_Hardy_product_series P a hZ]
    have H:‖hardySymbol P.coeff z (vectorSeries a z)‖≤C*‖vectorSeries a z‖:=
      ((hardySymbol P.coeff z).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hBound z hZ) (norm_nonneg _))
    exact (pow_le_pow_left₀ (norm_nonneg _) H 2).trans_eq (by ring)
  have h1:=((vectorSeries_continuousOn_sphere b hr (hAbs r hr hr1)).norm.pow (2:ℕ)).circleIntegrable hr.le
  have h2:=((vectorSeries_continuousOn_sphere (fun j=>a j) hr (lpVector_abs_radial a hr.le hr1)).norm.pow (2:ℕ)).circleIntegrable hr.le
  have h2s:CircleIntegrable (fun z=>C^2*‖vectorSeries a z‖^2) 0 r:=
    (continuousOn_const.mul ((vectorSeries_continuousOn_sphere (fun j=>a j) hr (lpVector_abs_radial a hr.le hr1)).norm.pow 2)).circleIntegrable hr.le
  have hMono:circleAverage (fun z=>‖vectorSeries b z‖^2) 0 r≤
      circleAverage (fun z=>C^2*‖vectorSeries a z‖^2) 0 r:=
    circleAverage_mono h1 h2s (fun z hz=>hEq z (by simpa [abs_of_pos hr] using hz))
  rw [show (fun z=>C^2*‖vectorSeries a z‖^2)=(fun z=>C^2•‖vectorSeries a z‖^2) by rfl,
    circleAverage_fun_smul] at hMono
  refine hMono.trans ?_
  have hEn:=lpVector_radial_energy a hr hr1
  rw [smul_eq_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left hEn (sq_nonneg _)

def boundedHardyMultiplier (P:HardyMatrixData m n)(C:ℝ)(hC:0≤C)
    (hBound:∀z:ℂ,‖z‖<1→‖hardySymbol P.coeff z‖≤C):
    HardySeq (VChannel n)→L[ℂ]HardySeq (VChannel m):=
  LinearMap.mkContinuous {
    toFun:=fun a=>⟨actionConvolution P.coeff a,
      Classical.choose (actual_Hardy_convolution_energy P C hC hBound a)⟩
    map_add':=fun a b=>by
      apply lp.ext;funext j
      change actionConvolution P.coeff (a+b) j=actionConvolution P.coeff a j+actionConvolution P.coeff b j
      simp [actionConvolution,map_add,Finset.sum_add_distrib]
    map_smul':=fun c a=>by
      apply lp.ext;funext j
      change actionConvolution P.coeff (c•a) j=_
      simp [actionConvolution,map_smul,Finset.smul_sum]
  } C (fun a=>Classical.choose_spec (actual_Hardy_convolution_energy P C hC hBound a))

lemma boundedHardyMultiplier_columns (P:HardyMatrixData m n)(C:ℝ)(hC:0≤C)
    (hBound:∀z:ℂ,‖z‖<1→‖hardySymbol P.coeff z‖≤C):
    ToeplitzColumns P.coeff (boundedHardyMultiplier P C hC hBound):=by
  classical
  intro i j v
  change actionConvolution P.coeff (lp.single 2 j v) i=_
  unfold actionConvolution
  by_cases hj:j ≤ i
  · rw [if_pos hj,Finset.sum_eq_single (i-j)]
    · rw [show i-(i-j)=j by omega,lp.single_apply_self]
    · intro k hk hne
      rw [lp.single_apply_ne _ _ _ (by have :=Finset.mem_range.mp hk;omega),map_zero]
    · intro hk
      exact False.elim (hk (Finset.mem_range.mpr (by omega)))
  · rw [if_neg hj]
    apply Finset.sum_eq_zero
    intro k hk
    rw [lp.single_apply_ne _ _ _ (by have :=Finset.mem_range.mp hk;omega),map_zero]

/-- Literal operator norm of the constructed one-sided matrix
multiplier equals the supremum of the interior analytic symbol norm. -/
theorem boundedHardyMultiplier_norm_characterization (P:HardyMatrixData m n)(C:ℝ)(hC:0≤C)
    (hBound:∀z:ℂ,‖z‖<1→‖hardySymbol P.coeff z‖≤C):
    ‖boundedHardyMultiplier P C hC hBound‖≤C∧
      ∀z:ℂ,‖z‖<1→‖hardySymbol P.coeff z‖≤‖boundedHardyMultiplier P C hC hBound‖:=by
  let T:=boundedHardyMultiplier P C hC hBound
  have hTOp:‖T‖≤C:=by
    apply ContinuousLinearMap.opNorm_le_bound _ hC
    intro a
    exact Classical.choose_spec (actual_Hardy_convolution_energy P C hC hBound a)
  refine ⟨hTOp,?_⟩
  intro z hz
  rw [←ContinuousLinearMap.adjoint.norm_map (hardySymbol P.coeff z)]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  exact (hardy_symbol_bounds_actual P.coeff T (boundedHardyMultiplier_columns P C hC hBound)
    (by norm_num:0≤(0:ℝ)) (fun y=>by simp) hz v).2

end
end R157
