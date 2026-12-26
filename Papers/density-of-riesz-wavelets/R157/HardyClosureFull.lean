import R157.HardyDataPerturbation
namespace R157
open Set Filter Function Metric
open scoped Topology ENNReal lp BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {d m n:ℕ}{A:Aut (d+1)}

lemma hardyMatrixShrink_analytic_closed (P:HardyMatrixData m n)
    {r:ℝ}(hr:0≤r)(hr1:r<1):
    AnalyticOnNhd ℂ (hardySymbol (hardyMatrixShrink P r hr hr1.le).coeff) (closedBall 0 1):=by
  intro z hz
  have hZ:(r:ℂ)*z∈ball (0:ℂ) 1:=by
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr]
    exact (mul_le_of_le_one_right hr (mem_closedBall_zero_iff.mp hz)).trans_lt hr1
  have hE:hardySymbol (hardyMatrixShrink P r hr hr1.le).coeff=
      (fun z=>hardySymbol P.coeff ((r:ℂ)*z)):=funext (hardyMatrixShrink_symbol P hr hr1.le)
  rw [hE]
  exact (actual_Hardy_symbol_analytic P ((r:ℂ)*z) hZ).comp (by fun_prop)

lemma actual_source_Riesz_det_nonzero (R:SourceReferenceMultiwavelet A m)
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)(hexp:Expansive A)
    (P:HardyMatrixData m m)(hR:SourceRieszMultiwavelet A (sourceHardyGenerator R P)):
    ∀z∈ball (0:ℂ) 1,hardyDet P z≠0:=by
  have hF:SourceHardyFrame R P:=(actual_source_square_Hardy_criterion R M hA hexp P).2.2 hR
  obtain ⟨Q,C,D,hC,hD,hP,hQ,hInv⟩:=(actual_source_square_Hardy_inverse_iff R M hA hexp P).1 hF
  intro z hz
  let Pz:=hardySymbol P.coeff z
  let Qz:=hardySymbol Q.coeff z
  have H:Pz*Qz=1:=(hInv z (mem_ball_zero_iff.mp hz)).1
  have hDet:(coronaMatrixOfOperator Pz).det≠0:=by
    have hC:coronaMatrixOfOperator Pz*coronaMatrixOfOperator Qz=1:=by
      rw [←coronaMatrixOfOperator_comp]
      change coronaMatrixOfOperator (Pz*Qz)=_
      rw [H,coronaMatrixOfOperator_one]
    exact (matrix_right_inverse_isUnit_det hC).ne_zero
  rw [coronaMatrixOfOperator_det] at hDet
  exact hDet

/-- Entire rectangular-density hypothesis n>m. Perturbations are
genuine analytic coefficient vectors after radial shrinking;
finite polynomial approximation preserves the actual full row rank. -/
theorem actual_source_rectangular_Hardy_polynomial_dense (R:SourceReferenceMultiwavelet A m)
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)(hexp:Expansive A)
    (hmn:m<n)(P:HardyMatrixData m n){η:ℝ}(hη:0<η):
    ∃Q:HardyMatrixData m n,(∃N:ℕ,∀j≥N,Q.coeff j=0)∧
      SourceHardyFrame R Q ∧ ‖hardyDataToLp Q-hardyDataToLp P‖<η:=by
  have hT:=hardyMatrixShrink_coeff_tendsto P
  obtain ⟨k,hk⟩:=((Metric.tendsto_nhds.mp hT) (η/3) (by positivity)).exists
  let r:=hardyNearOne k
  have hr:0≤r:=(hardyNearOne_pos k).le
  have hr1:r<1:=hardyNearOne_lt k
  let B:=hardyMatrixShrink P r hr hr1.le
  have hNear:‖hardyDataToLp B-hardyDataToLp P‖<η/3:=by simpa [B,r,dist_eq_norm] using hk
  let F:=fun z=>coronaMatrixOfOperator (hardySymbol B.coeff z)
  have hF:EntryAnalytic ClosedHardyDisk F:=fun i j=>
    coronaMatrixOfOperator_analytic (hardyMatrixShrink_analytic_closed P hr hr1) i j
  obtain ⟨T,hTa,hTR⟩:=actual_analytic_rectangular_direction hmn F hF
  obtain ⟨C,ε,hε,hCnear,hCabs,hCEq⟩:=actual_Hardy_direction_perturb_data B
    (hardyMatrixShrink_abs P hr hr1) T hTa (show 0<η/3 by positivity)
  have hRank:∀z∈ClosedHardyDisk,(coronaMatrixOfOperator (hardySymbol C.coeff z)).rank=m:=by
    intro z hz
    rw [hCEq z hz]
    exact hTR ε hε z hz
  obtain ⟨Q,hQpoly,hQF,hQnear⟩:=actual_source_compact_rank_polynomial_approx R M hA hexp
    C hCabs hRank (show 0<η/3 by positivity)
  refine ⟨Q,hQpoly,hQF,?_⟩
  have h1:=norm_add_le (hardyDataToLp Q-hardyDataToLp C) (hardyDataToLp C-hardyDataToLp B)
  have h2:=norm_add_le (hardyDataToLp Q-hardyDataToLp B) (hardyDataToLp B-hardyDataToLp P)
  rw [sub_add_sub_cancel] at h1 h2
  linarith

/-- Both square branches: identically zero determinant and
interior-zero-free determinant. Every viable matrix is approximated
by genuine polynomial Riesz generators in the original coefficient
metric. -/
theorem actual_source_square_Hardy_polynomial_dense (R:SourceReferenceMultiwavelet A m)
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)(hexp:Expansive A)
    (P:HardyMatrixData m m)
    (hDet:EqOn (hardyDet P) 0 (ball 0 1)∨∀z∈ball (0:ℂ) 1,hardyDet P z≠0)
    {η:ℝ}(hη:0<η):
    ∃Q:HardyMatrixData m m,(∃N:ℕ,∀j≥N,Q.coeff j=0)∧
      SourceRieszMultiwavelet A (sourceHardyGenerator R Q) ∧
      ‖hardyDataToLp Q-hardyDataToLp P‖<η:=by
  have hT:=hardyMatrixShrink_coeff_tendsto P
  obtain ⟨k,hk⟩:=((Metric.tendsto_nhds.mp hT) (η/3) (by positivity)).exists
  let r:=hardyNearOne k
  have hr:0≤r:=(hardyNearOne_pos k).le
  have hr1:r<1:=hardyNearOne_lt k
  let B:=hardyMatrixShrink P r hr hr1.le
  have hNear:‖hardyDataToLp B-hardyDataToLp P‖<η/3:=by simpa [B,r,dist_eq_norm] using hk
  have hInside:∀z∈ClosedHardyDisk,(r:ℂ)*z∈ball (0:ℂ) 1:=by
    intro z hz
    rw [mem_ball_zero_iff,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr]
    exact (mul_le_of_le_one_right hr (mem_closedBall_zero_iff.mp hz)).trans_lt hr1
  let F:=fun z=>coronaMatrixOfOperator (hardySymbol B.coeff z)
  have hF:EntryAnalytic ClosedHardyDisk F:=fun i j=>
    coronaMatrixOfOperator_analytic (hardyMatrixShrink_analytic_closed P hr hr1) i j
  have hFE:∀z:ℂ,(F z).det=hardyDet P ((r:ℂ)*z):=by
    intro z
    unfold F hardyDet
    rw [coronaMatrixOfOperator_det,hardyMatrixShrink_symbol]
  rcases hDet with hSing|hFree
  · obtain ⟨T,hTa,hTR⟩:=actual_analytic_singular_direction F hF
      (fun z hz=>by rw [hFE];exact hSing (hInside z hz))
    obtain ⟨C,ε,hε,hCnear,hCabs,hCEq⟩:=actual_Hardy_direction_perturb_data B
      (hardyMatrixShrink_abs P hr hr1) T hTa (show 0<η/3 by positivity)
    have hRank:∀z∈ClosedHardyDisk,(coronaMatrixOfOperator (hardySymbol C.coeff z)).rank=m:=by
      intro z hz
      rw [hCEq z hz]
      simpa using Matrix.rank_of_det_ne_zero (hTR ε hε z hz)
    obtain ⟨Q,hQpoly,hQF,hQnear⟩:=actual_source_compact_rank_polynomial_approx R M hA hexp
      C hCabs hRank (show 0<η/3 by positivity)
    refine ⟨Q,hQpoly,(actual_source_square_Hardy_criterion R M hA hexp Q).2.1 hQF,?_⟩
    have h1:=norm_add_le (hardyDataToLp Q-hardyDataToLp C) (hardyDataToLp C-hardyDataToLp B)
    have h2:=norm_add_le (hardyDataToLp Q-hardyDataToLp B) (hardyDataToLp B-hardyDataToLp P)
    rw [sub_add_sub_cancel] at h1 h2
    linarith
  · have hRank:∀z∈ClosedHardyDisk,(coronaMatrixOfOperator (hardySymbol B.coeff z)).rank=m:=by
      intro z hz
      have H:(F z).det≠0:=by rw [hFE];exact hFree _ (hInside z hz)
      simpa using Matrix.rank_of_det_ne_zero H
    obtain ⟨Q,hQpoly,hQF,hQnear⟩:=actual_source_compact_rank_polynomial_approx R M hA hexp
      B (hardyMatrixShrink_abs P hr hr1) hRank (show 0<η/3 by positivity)
    refine ⟨Q,hQpoly,(actual_source_square_Hardy_criterion R M hA hexp Q).2.1 hQF,?_⟩
    have h1:=norm_add_le (hardyDataToLp Q-hardyDataToLp B) (hardyDataToLp B-hardyDataToLp P)
    rw [sub_add_sub_cancel] at h1
    linarith

/-- Exact literal square closure in coefficient space, plus polynomial
sufficiency. No artificial replacement of the source Hardy topology. -/
theorem actual_source_square_Hardy_closure (R:SourceReferenceMultiwavelet A m)
    (M:Matrix (Fin (d+1)) (Fin (d+1)) ℤ)(hA:IntegerCompatible A M)(hexp:Expansive A)
    (P:HardyMatrixData m m):
    hardyDataToLp P∈closure {v:HardyMatrixCoeffSpace m m|
        ∃Q:HardyMatrixData m m,hardyDataToLp Q=v∧
          SourceRieszMultiwavelet A (sourceHardyGenerator R Q)}↔
      (EqOn (hardyDet P) 0 (ball 0 1)∨∀z∈ball (0:ℂ) 1,hardyDet P z≠0):=by
  constructor
  · intro hCl
    have hAp:∀k:ℕ,∃Q:HardyMatrixData m m,
        SourceRieszMultiwavelet A (sourceHardyGenerator R Q)∧
        dist (hardyDataToLp Q) (hardyDataToLp P)<((k:ℝ)+1)⁻¹:=by
      intro k
      obtain ⟨v,⟨Q,rfl,hQ⟩,hN⟩:=(Metric.mem_closure_iff.mp hCl) (((k:ℝ)+1)⁻¹) (by positivity)
      exact ⟨Q,hQ,by rwa [dist_comm]⟩
    choose Q hR hN using hAp
    have hBound:Tendsto (fun k:ℕ=>((k:ℝ)+1)⁻¹) atTop (𝓝 0):=by
      have H:Tendsto (fun k:ℕ=>(k:ℝ)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      simpa [Function.comp_def] using H.comp (tendsto_add_atTop_nat 1)
    have hConv:Tendsto (fun k=>hardyDataToLp (Q k)) atTop (𝓝 (hardyDataToLp P)):=by
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hBound.eventually (gt_mem_nhds hε)] with k hk
      exact (hN k).trans hk
    exact actual_Hardy_matrix_Hurwitz P Q hConv
      (fun k=>actual_source_Riesz_det_nonzero R M hA hexp (Q k) (hR k))
  · intro hD
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨Q,_,hR,hN⟩:=actual_source_square_Hardy_polynomial_dense R M hA hexp P hD hε
    exact ⟨hardyDataToLp Q,⟨Q,rfl,hR⟩,by simpa only [dist_eq_norm,norm_sub_rev] using hN⟩
end
end R157
