import R157.HardyMatrixOperatorChart
import R157.DiskAnalyticRing
import R157.HardyMatrixRadialDensity
import R157.HardySourceSquareInverseScope
namespace R157
open Set Filter Function Matrix Metric Finset
open scoped Topology ENNReal lp
noncomputable section
set_option maxHeartbeats 1800000
variable {d m n:ℕ}{A:Aut (d+1)}

lemma actual_matrix_right_inverse_of_rank {P:Matrix (Fin m) (Fin n) ℂ}(h:P.rank=m):
    ∃Q:Matrix (Fin n) (Fin m) ℂ,P*Q=1:=by
  have hSurj:Surjective P.mulVec:=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using h)
  have hRange:(Matrix.toLin' P).range=⊤:=LinearMap.range_eq_top.mpr hSurj
  obtain ⟨g,hg⟩:=(Matrix.toLin' P).exists_rightInverse_of_surjective hRange
  let Q:=g.toMatrix'
  refine ⟨Q,?_⟩
  rw [←LinearMap.toMatrix'_toLin' P,←LinearMap.toMatrix'_comp,hg,LinearMap.toMatrix'_id]

lemma actual_matrix_rank_of_right_inverse {P:Matrix (Fin m) (Fin n) ℂ}
    {Q:Matrix (Fin n) (Fin m) ℂ}(h:P*Q=1):P.rank=m:=by
  have hEq:(P*Q).rank=m:=by rw [h];simp
  apply le_antisymm P.rank_le_height
  have H:=Matrix.rank_mul_le_left P Q
  rwa [hEq] at H

lemma actual_Hardy_abs_symbol_uniform (P:HardyMatrixData m n)
    (hAbs:Summable (fun j=>‖P.coeff j‖)):
    TendstoUniformlyOn (fun N z=>hardySymbol (hardyMatrixTrunc P N).coeff z)
      (hardySymbol P.coeff) atTop (closedBall (0:ℂ) 1):=by
  simp_rw [hardyMatrixTrunc_symbol]
  change TendstoUniformlyOn (fun N z=>∑j∈Finset.range N,z^j•P.coeff j) (fun z=>∑'j,z^j•P.coeff j) atTop (closedBall (0:ℂ) 1)
  apply tendstoUniformlyOn_tsum_nat hAbs
  intro j z hz
  have hz':‖z‖≤1:=mem_closedBall_zero_iff.mp hz
  rw [norm_smul,norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz')

lemma actual_Hardy_abs_symbol_continuous (P:HardyMatrixData m n)
    (hAbs:Summable (fun j=>‖P.coeff j‖)):
    ContinuousOn (hardySymbol P.coeff) (closedBall (0:ℂ) 1):=
  (actual_Hardy_abs_symbol_uniform P hAbs).continuousOn (Frequently.of_forall (fun N=>by
    simp_rw [hardyMatrixTrunc_symbol]
    exact (show Continuous (fun z:ℂ=>∑j∈Finset.range N,z^j•P.coeff j) by fun_prop).continuousOn))

/-- A genuine compact analytic full-row matrix gives an actual
affine frame, independently of arbitrary open-disk Corona: compact
analytic Bezout proves an analytic right inverse on the closed disk,
then the actual Hardy/mixed-chain multiplier right-inverse theorem.
This is strong enough for all polynomial approximants and ordinary
fixed-original completions. -/
theorem actual_source_compact_analytic_extension_rank_frame (R:SourceReferenceMultiwavelet A m)
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)(hexp:Expansive A)
    (P:HardyMatrixData m n)(Fop:ℂ→VChannel n→L[ℂ]VChannel m)
    (hAna:AnalyticOnNhd ℂ Fop (closedBall 0 1))
    (hEq:EqOn (hardySymbol P.coeff) Fop (closedBall 0 1))
    (hRank:∀z∈closedBall (0:ℂ) 1,(coronaMatrixOfOperator (Fop z)).rank=m):
    SourceHardyFrame R P:=by
  let F:=fun z=>coronaMatrixOfOperator (Fop z)
  have hF:EntryAnalytic ClosedHardyDisk F:=fun i j=>coronaMatrixOfOperator_analytic hAna i j
  obtain ⟨G,hG,hInv⟩:=actual_compact_analytic_matrix_right_inverse ClosedHardyDisk
    (isCompact_closedBall _ _) (convex_closedBall (0:ℂ) 1).isPreconnected F hF
    (fun z hz=>actual_matrix_right_inverse_of_rank (hRank z hz))
  let Gop:=fun z=>hardyOperatorOfMatrix (G z)
  have hGa:AnalyticOnNhd ℂ Gop (closedBall 0 1):=hardyOperatorOfMatrix_analytic hG
  obtain ⟨Q,hAbs,hQEq⟩:=actual_closed_disk_Hardy_data hGa
  obtain ⟨C,hC0⟩:=(isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hAna.continuousOn
  let D:=∑'j:ℕ,‖Q.coeff j‖
  have hD:0≤D:=tsum_nonneg (fun _=>norm_nonneg _)
  have hQ:∀z:ℂ,‖z‖<1→‖hardySymbol Q.coeff z‖≤D:=by
    intro z hz
    have H:Summable (fun j=>‖z^j•Q.coeff j‖):=
      Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun j=>by
        rw [norm_smul,norm_pow]
        exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz.le)) hAbs
    exact (norm_tsum_le_tsum_norm H).trans (H.tsum_le_tsum (fun j=>by
      rw [norm_smul,norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz.le)) hAbs)
  have hR:∀z:ℂ,‖z‖<1→∀v:VChannel m,
      hardySymbol P.coeff z (hardySymbol Q.coeff z v)=v:=by
    intro z hz v
    let hzC:z∈closedBall (0:ℂ) 1:=mem_closedBall_zero_iff.mpr hz.le
    rw [hEq hzC,hQEq hzC]
    have H:=congrArg hardyOperatorOfMatrix (hInv z hzC)
    rw [hardyOperatorOfMatrix_mul,hardyOperatorOfMatrix_one] at H
    change (hardyOperatorOfMatrix (F z)).comp (Gop z)=1 at H
    unfold F at H
    rw [hardyOperatorOfMatrix_right] at H
    exact DFunLike.congr_fun H v
  rw [sourceHardyFrame_iff]
  obtain ⟨S,hS,hSurj,_⟩:=actual_Hardy_frame_from_right_inverse M hA hexp (plusReferenceFromSource R)
    P Q (max 0 C) D (le_max_left _ _) hD
    (fun z hz=>by
      rw [hEq (mem_closedBall_zero_iff.mpr hz.le)]
      exact (hC0 z (mem_closedBall_zero_iff.mpr hz.le)).trans (le_max_right _ _)) hQ hR
  exact ⟨S,hS,hSurj⟩

theorem actual_source_compact_analytic_rank_frame (R:SourceReferenceMultiwavelet A m)
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)(hexp:Expansive A)
    (P:HardyMatrixData m n)
    (hAna:AnalyticOnNhd ℂ (hardySymbol P.coeff) (closedBall 0 1))
    (hRank:∀z∈closedBall (0:ℂ) 1,(coronaMatrixOfOperator (hardySymbol P.coeff z)).rank=m):
    SourceHardyFrame R P:=
  actual_source_compact_analytic_extension_rank_frame R M hA hexp P (hardySymbol P.coeff)
    hAna (fun _ _=>rfl) hRank

lemma hardyMatrixTrunc_analytic {P:HardyMatrixData m n}(N:ℕ):
    AnalyticOnNhd ℂ (hardySymbol (hardyMatrixTrunc P N).coeff) Set.univ:=by
  have H:hardySymbol (hardyMatrixTrunc P N).coeff=(fun z=>∑j∈Finset.range N,z^j•P.coeff j):=funext (hardyMatrixTrunc_symbol P N)
  rw [H]
  apply Finset.analyticOnNhd_fun_sum
  intro j hj
  exact (analyticOnNhd_id.pow j).smul analyticOnNhd_const

/-- Actual uniformly full-row polynomial density for an absolutely
summable Hardy symbol with full rank everywhere on the closed disk.
Retains literal coefficient L² error and true physical frame. -/
theorem actual_source_compact_rank_polynomial_approx (R:SourceReferenceMultiwavelet A m)
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)(hexp:Expansive A)
    (P:HardyMatrixData m n)(hAbs:Summable (fun j=>‖P.coeff j‖))
    (hRank:∀z∈closedBall (0:ℂ) 1,(coronaMatrixOfOperator (hardySymbol P.coeff z)).rank=m)
    {ε:ℝ}(hε:0<ε):
    ∃Q:HardyMatrixData m n,(∃N:ℕ,∀j≥N,Q.coeff j=0)∧
      SourceHardyFrame R Q ∧ ‖hardyDataToLp Q-hardyDataToLp P‖<ε:=by
  obtain ⟨C,c,hC,hc,hB,hL⟩:=actual_compact_Hardy_row_bound (hardySymbol P.coeff)
    (actual_Hardy_abs_symbol_continuous P hAbs) hRank
  have hU:=actual_Hardy_abs_symbol_uniform P hAbs
  have hT:=hardyMatrixTrunc_coeff_tendsto P
  obtain ⟨N,hNU,hNT⟩:=((Metric.tendstoUniformlyOn_iff.mp hU) (c/2) (half_pos hc)).and
    ((Metric.tendsto_nhds.mp hT) ε hε) |>.exists
  let Q:=hardyMatrixTrunc P N
  have hQrank:∀z∈closedBall (0:ℂ) 1,(coronaMatrixOfOperator (hardySymbol Q.coeff z)).rank=m:=by
    intro z hz
    have H:=hNU z hz
    rw [dist_eq_norm] at H
    have hDiff:∀v:VChannel m,‖(hardySymbol P.coeff z).adjoint v-(hardySymbol Q.coeff z).adjoint v‖≤(c/2)*‖v‖:=by
      intro v
      rw [←ContinuousLinearMap.sub_apply,←map_sub]
      refine (((hardySymbol P.coeff z-hardySymbol Q.coeff z).adjoint).le_opNorm v).trans ?_
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul_of_nonneg_right H.le (norm_nonneg _)
    have hRow:∀v:VChannel m,(c/2)*‖v‖≤‖(hardySymbol Q.coeff z).adjoint v‖:=by
      intro v
      have hZ:=norm_sub_norm_le ((hardySymbol P.coeff z).adjoint v) ((hardySymbol Q.coeff z).adjoint v)
      linarith [hDiff v,hL z hz v]
    obtain ⟨B,hRB⟩:=corona_finite_operator_right_inverse (hardySymbol Q.coeff z) (half_pos hc) hRow
    apply actual_matrix_rank_of_right_inverse (Q:=coronaMatrixOfOperator B)
    rw [←coronaMatrixOfOperator_comp,hRB,coronaMatrixOfOperator_one]
  refine ⟨Q,⟨N,?_⟩,actual_source_compact_analytic_rank_frame R M hA hexp Q
    (hardyMatrixTrunc_analytic N |>.mono (Set.subset_univ _)) hQrank,?_⟩
  · intro j hj
    rw [hardyMatrixTrunc_coeff,if_neg (not_lt.mpr hj)]
  · simpa [Q,dist_eq_norm] using hNT
end
end R157
