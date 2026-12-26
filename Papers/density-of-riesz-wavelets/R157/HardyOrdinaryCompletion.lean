import R157.HardyAppendSymbol
import R157.HardyDataPerturbation
import R157.DiskAnalyticPerturbation
import R157.HardyCompletionNecessary
namespace R157
open Set Filter Function Metric Matrix Finset
open scoped Topology ENNReal lp
noncomputable section
set_option maxHeartbeats 2000000
variable {d m n q:ℕ}{A:Aut (d+1)}

lemma hardyScaledData_exists (P:HardyMatrixData m q)
    (hAbs:Summable (fun j=>‖P.coeff j‖))(ε:ℂ):
    ∃Q:HardyMatrixData m q,Summable (fun j=>‖Q.coeff j‖)∧
      hardyDataToLp Q=ε•hardyDataToLp P∧
      ∀z:ℂ,‖z‖≤1→hardySymbol Q.coeff z=ε•hardySymbol P.coeff z:=by
  let a:=fun j=>ε•P.coeff j
  have hA:Summable (fun j=>‖a j‖):=by simpa [a,norm_smul] using (hAbs.mul_left ‖ε‖)
  let Q:=hardyDataOfAbsSummable a hA
  refine ⟨Q,hA,?_ ,?_⟩
  · apply lp.ext;funext v
    rcases v with ⟨j,k⟩
    rfl
  · intro z hz
    have hS:Summable (fun j=>z^j•P.coeff j):=by
      apply Summable.of_norm
      apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun j=>?_ ) hAbs
      rw [norm_smul,norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)
    unfold hardySymbol
    rw [←hS.tsum_const_smul ε]
    apply tsum_congr
    intro j
    change z^j•(ε•P.coeff j)=ε•(z^j•P.coeff j)
    exact smul_comm _ _ _

/-- Exact ordinary-completion necessity even when the added columns
are only inside-disk Hardy. No evaluation of additional columns at a
boundary point is used. -/
theorem actual_source_Hardy_completion_necessary (R:SourceReferenceMultiwavelet A m)
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)(hexp:Expansive A)
    (P:HardyMatrixData m n)(Q:HardyMatrixData m q)
    (hP:AnalyticOnNhd ℂ (hardySymbol P.coeff) (closedBall 0 1))
    (hFrame:SourceHardyFrame R (appendHardyData P Q)):
    ∀z∈closedBall (0:ℂ) 1,m-(coronaMatrixOfOperator (hardySymbol P.coeff z)).rank≤q:=by
  rw [sourceHardyFrame_iff] at hFrame
  obtain ⟨S,hS,hSurj⟩:=hFrame
  obtain ⟨c,hc,hRow⟩:=actual_physical_Hardy_frame_necessary M (plusReferenceFromSource R)
    (appendHardyData P Q) hA hexp S hS hSurj
  have hSum:∀z:ℂ,‖z‖<1→∀v:VChannel m,
      c^2*‖v‖^2≤‖(hardySymbol P.coeff z).adjoint v‖^2+‖(hardySymbol Q.coeff z).adjoint v‖^2:=by
    intro z hz v
    have H:=pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg v)) (hRow z hz v).1 2
    rw [mul_pow,actual_append_symbol_inside P Q hz,appendChannel_adjoint_energy] at H
    exact H
  intro z hz
  rw [coronaMatrixOfOperator_rank]
  exact actual_Hardy_completion_closed_boundary_necessary (hardySymbol P.coeff) (hardySymbol Q.coeff)
    (mem_closedBall_zero_iff.mp hz) (hP z hz).continuousAt hc hSum

/-- Literal ordinary completion sufficiency, for each q at least every
actual closed-disk row deficit. A single analytic completion direction
is first made arbitrarily small in coefficient norm, and only the new
columns are Taylor-truncated. The original source columns stay fixed. -/
theorem actual_source_Hardy_completion_small_polynomial (R:SourceReferenceMultiwavelet A m)
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)(hexp:Expansive A)
    (P:HardyMatrixData m n)
    (hP:AnalyticOnNhd ℂ (hardySymbol P.coeff) (closedBall 0 1))
    (hDef:∀z∈closedBall (0:ℂ) 1,m-(coronaMatrixOfOperator (hardySymbol P.coeff z)).rank≤q)
    {η:ℝ}(hη:0<η):
    ∃Q:HardyMatrixData m q,(∃N:ℕ,∀j≥N,Q.coeff j=0)∧
      ‖hardyDataToLp Q‖<η∧SourceHardyFrame R (appendHardyData P Q):=by
  let F:=fun z=>coronaMatrixOfOperator (hardySymbol P.coeff z)
  have hF:EntryAnalytic ClosedHardyDisk F:=fun i j=>coronaMatrixOfOperator_analytic hP i j
  obtain ⟨T,hT,hTR⟩:=actual_analytic_completion_direction F hF hDef
  obtain ⟨B,hB,hEq⟩:=actual_closed_disk_Hardy_data (hardyOperatorOfMatrix_analytic hT)
  let ρ:ℝ:=(η/2)/(1+‖hardyDataToLp B‖)
  have hρ:0<ρ:=by unfold ρ;positivity
  let ε:ℂ:=ρ
  have hε:ε≠0:=Complex.ofReal_ne_zero.mpr hρ.ne'
  obtain ⟨C,hC,hCLp,hCE⟩:=hardyScaledData_exists B hB ε
  have hCnear:‖hardyDataToLp C‖<η/2:=by
    rw [hCLp,norm_smul]
    change ‖(ρ:ℂ)‖*‖hardyDataToLp B‖<η/2
    rw [Complex.norm_real,Real.norm_of_nonneg hρ.le]
    unfold ρ
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    nlinarith
  have hPS:=actual_closed_symbol_abs P hP
  let App:=appendHardyData P C
  have hAppRank:∀z∈closedBall (0:ℂ) 1,(coronaMatrixOfOperator (hardySymbol App.coeff z)).rank=m:=by
    intro z hz
    change (coronaMatrixOfOperator (hardySymbol (appendHardyData P C).coeff z)).rank=m
    rw [actual_append_symbol_closed P C hPS hC (mem_closedBall_zero_iff.mp hz),
      coronaMatrix_append_rank,hCE z (mem_closedBall_zero_iff.mp hz),
      coronaMatrixOfOperator_smul,hEq hz,hardyOperatorOfMatrix_left]
    exact hTR ε hε z hz
  obtain ⟨K,c,hK,hc,hNorm,hRow⟩:=actual_compact_Hardy_row_bound (hardySymbol App.coeff)
    (actual_Hardy_abs_symbol_continuous App (actual_append_abs P C hPS hC)) hAppRank
  let δ:ℝ:=c/(2*((q:ℝ)+1))
  have hδ:0<δ:=by unfold δ;positivity
  have hU:=actual_Hardy_abs_symbol_uniform C hC
  have hL:=hardyMatrixTrunc_coeff_tendsto C
  obtain ⟨N,hNU,hNL⟩:=((Metric.tendstoUniformlyOn_iff.mp hU) δ hδ).and
    ((Metric.tendsto_nhds.mp hL) (η/2) (by positivity)) |>.exists
  let Q:=hardyMatrixTrunc C N
  have hQabs:Summable (fun j=>‖Q.coeff j‖):=by
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) (fun j=>?_ ) hC
    rw [hardyMatrixTrunc_coeff]
    split <;> simp
  have hQnear:‖hardyDataToLp Q-hardyDataToLp C‖<η/2:=by
    simpa [Q,dist_eq_norm] using hNL
  let AppQ:=appendHardyData P Q
  have hQrank:∀z∈closedBall (0:ℂ) 1,(coronaMatrixOfOperator (hardySymbol AppQ.coeff z)).rank=m:=by
    intro z hz
    have hZ:=mem_closedBall_zero_iff.mp hz
    let X:=hardySymbol App.coeff z
    let Y:=hardySymbol AppQ.coeff z
    have hXY:‖X-Y‖≤c/2:=by
      change ‖hardySymbol App.coeff z-hardySymbol AppQ.coeff z‖≤_
      rw [actual_append_symbol_closed P C hPS hC hZ,actual_append_symbol_closed P Q hPS hQabs hZ,
        appendChannel_sub_right]
      have H:=appendChannel_opNorm (0:VChannel n→L[ℂ]VChannel m)
        (hardySymbol C.coeff z-hardySymbol Q.coeff z)
      rw [norm_zero,mul_zero,zero_add] at H
      have hNU':‖hardySymbol C.coeff z-hardySymbol Q.coeff z‖<δ:=by
        simpa [Q,dist_eq_norm] using hNU z hz
      refine H.trans ((mul_le_mul_of_nonneg_left hNU'.le (by positivity)).trans ?_)
      unfold δ
      rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α:=ℝ) q]
    have hLower:∀v:VChannel m,(c/2)*‖v‖≤‖Y.adjoint v‖:=by
      intro v
      have H:=((X-Y).adjoint.le_opNorm v)
      rw [ContinuousLinearMap.adjoint.norm_map,map_sub,ContinuousLinearMap.sub_apply] at H
      have hDiff:‖X.adjoint v-Y.adjoint v‖≤(c/2)*‖v‖:=
        H.trans (mul_le_mul_of_nonneg_right hXY (norm_nonneg _))
      have hX:=hRow z hz v
      change c*‖v‖≤‖X.adjoint v‖ at hX
      linarith [norm_sub_norm_le (X.adjoint v) (Y.adjoint v),hDiff]
    obtain ⟨D,hD⟩:=corona_finite_operator_right_inverse Y (half_pos hc) hLower
    apply actual_matrix_rank_of_right_inverse (Q:=coronaMatrixOfOperator D)
    rw [←coronaMatrixOfOperator_comp,hD,coronaMatrixOfOperator_one]
  have hQa:AnalyticOnNhd ℂ (hardySymbol Q.coeff) (closedBall 0 1):=
    (hardyMatrixTrunc_analytic N).mono (Set.subset_univ _)
  let Fop:=fun z=>appendChannel (hardySymbol P.coeff z) (hardySymbol Q.coeff z)
  have hFop:AnalyticOnNhd ℂ Fop (closedBall 0 1):=appendChannel_analytic hP hQa
  have hEq:EqOn (hardySymbol AppQ.coeff) Fop (closedBall 0 1):=
    fun z hz=>actual_append_symbol_closed P Q hPS hQabs (mem_closedBall_zero_iff.mp hz)
  have hFopR:∀z∈closedBall (0:ℂ) 1,(coronaMatrixOfOperator (Fop z)).rank=m:=by
    intro z hz;rw [←hEq hz];exact hQrank z hz
  refine ⟨Q,⟨N,fun j hj=>by rw [hardyMatrixTrunc_coeff,if_neg (not_lt.mpr hj)]⟩,?_ ,
    actual_source_compact_analytic_extension_rank_frame R M hA hexp AppQ Fop hFop hEq hFopR⟩
  have H:=norm_add_le (hardyDataToLp Q-hardyDataToLp C) (hardyDataToLp C)
  rw [sub_add_cancel] at H
  linarith

/-- Exact minimal ordinary-completion count as a literal iff:
q works iff it dominates every closed-disk defect. In the latter
case the stronger conclusion of arbitrarily small polynomial
completion holds. The set of defects is a finite subset of [0,m],
so this is precisely q≥max defect and the minimum is the maximum. -/
theorem actual_source_Hardy_completion_iff (R:SourceReferenceMultiwavelet A m)
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)(hexp:Expansive A)
    (P:HardyMatrixData m n)
    (hP:AnalyticOnNhd ℂ (hardySymbol P.coeff) (closedBall 0 1)):
    (∃Q:HardyMatrixData m q,SourceHardyFrame R (appendHardyData P Q))↔
      ∀z∈closedBall (0:ℂ) 1,m-(coronaMatrixOfOperator (hardySymbol P.coeff z)).rank≤q:=by
  constructor
  · rintro ⟨Q,hQ⟩
    exact actual_source_Hardy_completion_necessary R M hA hexp P Q hP hQ
  · intro hDef
    obtain ⟨Q,_,_,hQ⟩:=actual_source_Hardy_completion_small_polynomial R M hA hexp P hP hDef
      (show (0:ℝ)<1 by norm_num)
    exact ⟨Q,hQ⟩
end
end R157
