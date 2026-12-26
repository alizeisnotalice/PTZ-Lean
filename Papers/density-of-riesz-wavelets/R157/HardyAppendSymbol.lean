import R157.HardyCompactFrameReceiver
import Mathlib.Data.Matrix.ColumnRowPartitioned
namespace R157
open Set Function Metric Matrix Finset
open scoped Topology ENNReal lp BigOperators
noncomputable section
set_option maxHeartbeats 1800000
variable {m n q:ℕ}

lemma actual_closed_symbol_abs (P:HardyMatrixData m n)
    (hP:AnalyticOnNhd ℂ (hardySymbol P.coeff) (closedBall 0 1)):
    Summable (fun j=>‖P.coeff j‖):=by
  obtain ⟨B,hB,hEq⟩:=actual_closed_disk_Hardy_data hP
  have hC:B.coeff=P.coeff:=general_power_series_unique B.coeff P.coeff
    (fun r hr hr1=>by
      apply Summable.of_nonneg_of_le (fun _=>by positivity) (fun j=>?_ ) hB
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr hr1.le))
    (fun r hr hr1=>hardyMatrix_radial_abs P hr hr1)
    (fun z hz=>hEq (ball_subset_closedBall hz))
  rwa [hC] at hB

lemma appendChannel_sub_right (B:VChannel n→L[ℂ]VChannel m)
    (C D:VChannel q→L[ℂ]VChannel m):
    appendChannel B C-appendChannel B D=appendChannel 0 (C-D):=by
  apply channel_ext_of_basis
  intro i
  refine Fin.addCases (fun i=>?_) (fun j=>?_) i
  · rw [ContinuousLinearMap.sub_apply,appendChannel_left,appendChannel_left,appendChannel_left,
      ContinuousLinearMap.zero_apply,sub_self]
  · rw [ContinuousLinearMap.sub_apply,appendChannel_right,appendChannel_right,appendChannel_right,
      ContinuousLinearMap.sub_apply]

lemma appendChannel_opNorm (B:VChannel n→L[ℂ]VChannel m)
    (C:VChannel q→L[ℂ]VChannel m):
    ‖appendChannel B C‖≤(n:ℝ)*‖B‖+(q:ℝ)*‖C‖:=by
  refine (hardyMatrix_opNorm_le_sum_columns _).trans ?_
  rw [Fin.sum_univ_add]
  simp only [appendChannel_left,appendChannel_right]
  have h1:(∑i:Fin n,‖B (channelBasis n i)‖)≤(n:ℝ)*‖B‖:=by
    calc
      _≤∑i:Fin n,‖B‖:=Finset.sum_le_sum fun i _=>by
        simpa only [channelBasis,((EuclideanSpace.basisFun (Fin n) ℂ).orthonormal).norm_eq_one i,mul_one] using
          B.le_opNorm (channelBasis n i)
      _=_:=by simp [Finset.sum_const,nsmul_eq_mul]
  have h2:(∑i:Fin q,‖C (channelBasis q i)‖)≤(q:ℝ)*‖C‖:=by
    calc
      _≤∑i:Fin q,‖C‖:=Finset.sum_le_sum fun i _=>by
        simpa only [channelBasis,((EuclideanSpace.basisFun (Fin q) ℂ).orthonormal).norm_eq_one i,mul_one] using
          C.le_opNorm (channelBasis q i)
      _=_:=by simp [Finset.sum_const,nsmul_eq_mul]
  exact add_le_add h1 h2

lemma actual_append_abs (P:HardyMatrixData m n)(Q:HardyMatrixData m q)
    (hP:Summable (fun j=>‖P.coeff j‖))(hQ:Summable (fun j=>‖Q.coeff j‖)):
    Summable (fun j=>‖(appendHardyData P Q).coeff j‖):=by
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun j=>?_ )
    ((Summable.mul_left (n:ℝ) hP).add (Summable.mul_left (q:ℝ) hQ))
  exact appendChannel_opNorm _ _

lemma actual_append_symbol_summable (P:HardyMatrixData m n)(Q:HardyMatrixData m q)
    (z:ℂ)
    (hA:Summable (fun j=>z^j•(appendHardyData P Q).coeff j))
    (hSP:Summable (fun j=>z^j•P.coeff j))
    (hSQ:Summable (fun j=>z^j•Q.coeff j)):
    hardySymbol (appendHardyData P Q).coeff z=appendChannel (hardySymbol P.coeff z) (hardySymbol Q.coeff z):=by
  apply channel_ext_of_basis
  intro i
  refine Fin.addCases (fun i=>?_) (fun j=>?_) i
  · rw [appendChannel_left]
    have hL: (hardySymbol (appendHardyData P Q).coeff z) (channelBasis (n+q) (Fin.castAdd q i))=
        ∑'k:ℕ,z^k•((appendHardyData P Q).coeff k (channelBasis (n+q) (Fin.castAdd q i))):=by
      have H:=hA.hasSum.mapL (ContinuousLinearMap.apply ℂ (VChannel m) (channelBasis (n+q) (i.castAdd q)))
      change HasSum (fun k=>z^k•((appendHardyData P Q).coeff k (channelBasis (n+q) (i.castAdd q))))
        ((hardySymbol (appendHardyData P Q).coeff z) (channelBasis (n+q) (i.castAdd q))) at H
      exact H.tsum_eq.symm
    have hR:(hardySymbol P.coeff z) (channelBasis n i)=∑'k:ℕ,z^k•(P.coeff k (channelBasis n i)):=by
      have H:=hSP.hasSum.mapL (ContinuousLinearMap.apply ℂ (VChannel m) (channelBasis n i))
      change HasSum (fun k=>z^k•(P.coeff k (channelBasis n i)))
        ((hardySymbol P.coeff z) (channelBasis n i)) at H
      exact H.tsum_eq.symm
    rw [hL,hR]
    apply tsum_congr;intro k
    rw [show (appendHardyData P Q).coeff k=appendChannel (P.coeff k) (Q.coeff k) from rfl,appendChannel_left]
  · rw [appendChannel_right]
    have hL: (hardySymbol (appendHardyData P Q).coeff z) (channelBasis (n+q) (Fin.natAdd n j))=
        ∑'k:ℕ,z^k•((appendHardyData P Q).coeff k (channelBasis (n+q) (Fin.natAdd n j))):=by
      have H:=hA.hasSum.mapL (ContinuousLinearMap.apply ℂ (VChannel m) (channelBasis (n+q) (j.natAdd n)))
      change HasSum (fun k=>z^k•((appendHardyData P Q).coeff k (channelBasis (n+q) (j.natAdd n))))
        ((hardySymbol (appendHardyData P Q).coeff z) (channelBasis (n+q) (j.natAdd n))) at H
      exact H.tsum_eq.symm
    have hR:(hardySymbol Q.coeff z) (channelBasis q j)=∑'k:ℕ,z^k•(Q.coeff k (channelBasis q j)):=by
      have H:=hSQ.hasSum.mapL (ContinuousLinearMap.apply ℂ (VChannel m) (channelBasis q j))
      change HasSum (fun k=>z^k•(Q.coeff k (channelBasis q j)))
        ((hardySymbol Q.coeff z) (channelBasis q j)) at H
      exact H.tsum_eq.symm
    rw [hL,hR]
    apply tsum_congr;intro k
    rw [show (appendHardyData P Q).coeff k=appendChannel (P.coeff k) (Q.coeff k) from rfl,appendChannel_right]

lemma actual_append_symbol_closed (P:HardyMatrixData m n)(Q:HardyMatrixData m q)
    (hP:Summable (fun j=>‖P.coeff j‖))(hQ:Summable (fun j=>‖Q.coeff j‖))
    {z:ℂ}(hz:‖z‖≤1):
    hardySymbol (appendHardyData P Q).coeff z=appendChannel (hardySymbol P.coeff z) (hardySymbol Q.coeff z):=by
  have hS:∀k:ℕ,∀B:HardyMatrixData m k,Summable (fun j=>‖B.coeff j‖)→
      Summable (fun j=>z^j•B.coeff j):=by
    intro k B hB
    apply Summable.of_norm
    exact Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun j=>by
      rw [norm_smul,norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)) hB
  have hA:=hS _ (appendHardyData P Q) (actual_append_abs P Q hP hQ)
  have hSP:=hS _ P hP
  have hSQ:=hS _ Q hQ
  exact actual_append_symbol_summable P Q z hA hSP hSQ

lemma actual_append_symbol_inside (P:HardyMatrixData m n)(Q:HardyMatrixData m q)
    {z:ℂ}(hz:‖z‖<1):
    hardySymbol (appendHardyData P Q).coeff z=appendChannel (hardySymbol P.coeff z) (hardySymbol Q.coeff z):=by
  have hS:∀k:ℕ,∀B:HardyMatrixData m k,Summable (fun j=>z^j•B.coeff j):=by
    intro k B
    apply Summable.of_norm
    simpa [norm_smul,norm_pow,mul_comm] using hardyMatrix_radial_abs B (norm_nonneg z) hz
  exact actual_append_symbol_summable P Q z (hS _ _) (hS _ _) (hS _ _)

lemma coronaMatrix_append (B:VChannel n→L[ℂ]VChannel m)(C:VChannel q→L[ℂ]VChannel m):
    (coronaMatrixOfOperator (appendChannel B C)).submatrix (Equiv.refl (Fin m)) (finSumFinEquiv)=
      Matrix.fromCols (coronaMatrixOfOperator B) (coronaMatrixOfOperator C):=by
  ext i j
  rcases j with j|j
  · simp [finSumFinEquiv_apply_left,coronaMatrixOfOperator_apply,appendChannel_left]
  · simp [finSumFinEquiv_apply_right,coronaMatrixOfOperator_apply,appendChannel_right]
lemma coronaMatrix_append_rank (B:VChannel n→L[ℂ]VChannel m)(C:VChannel q→L[ℂ]VChannel m):
    (coronaMatrixOfOperator (appendChannel B C)).rank=
      (Matrix.fromCols (coronaMatrixOfOperator B) (coronaMatrixOfOperator C)).rank:=by
  rw [←coronaMatrix_append]
  exact (Matrix.rank_submatrix _ _ _).symm
lemma appendChannel_analytic {K:Set ℂ}{B:ℂ→VChannel n→L[ℂ]VChannel m}
    {C:ℂ→VChannel q→L[ℂ]VChannel m}(hB:AnalyticOnNhd ℂ B K)
    (hC:AnalyticOnNhd ℂ C K):
    AnalyticOnNhd ℂ (fun z=>appendChannel (B z) (C z)) K:=by
  have hE:(fun z=>appendChannel (B z) (C z))=
    (fun z=>hardyOperatorOfMatrix ((Matrix.fromCols (coronaMatrixOfOperator (B z))
      (coronaMatrixOfOperator (C z))).submatrix (Equiv.refl (Fin m)) finSumFinEquiv.symm)):=by
    funext z
    apply coronaMatrixOfOperator_injective
    rw [hardyOperatorOfMatrix_left,←coronaMatrix_append]
    ext i j
    simp [Matrix.submatrix_apply]
  rw [hE]
  apply hardyOperatorOfMatrix_analytic
  intro i j
  rcases hj:(finSumFinEquiv : Fin n ⊕ Fin q ≃ Fin (n+q)).symm j with k|k
  · simpa [Matrix.submatrix_apply,hj] using coronaMatrixOfOperator_analytic hB i k
  · simpa [Matrix.submatrix_apply,hj] using coronaMatrixOfOperator_analytic hC i k
end
end R157
