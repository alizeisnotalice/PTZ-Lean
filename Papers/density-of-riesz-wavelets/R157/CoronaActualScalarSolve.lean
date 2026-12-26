import R157.CoronaSkewMoments
namespace R157
open Real
open Set Filter Metric Complex MeasureTheory
open scoped Topology ENNReal lp BigOperators ComplexConjugate
noncomputable section
set_option maxHeartbeats 700000
local instance coronaScalarPeriodPos:Fact (0<2*Real.pi):=⟨by positivity⟩
variable {n:ℕ}

lemma coronaDiskIntegral_congr {F G:ℂ→ℂ}
    (h:EqOn F G (closedBall 0 1)):coronaDiskIntegral F=coronaDiskIntegral G:=by
  unfold coronaDiskIntegral
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le (by norm_num:(0:ℝ)≤1)] at hr
  change (2*r)•circleAverage F 0 r=(2*r)•circleAverage G 0 r
  rw [circleAverage_congr_sphere (h.mono (coronaSphere_sub_disk hr))]

lemma corona_norm_phi {R:ℝ}(hR:1<R)(f:Fin n→ℂ→ℂ)
    (M K:ℝ)(hF:∀i z,z∈closedBall (0:ℂ) 1→‖f i z‖≤M)
    (hInv:∀z∈closedBall (0:ℂ) 1,‖(coronaDenominator f z)⁻¹‖≤K)
    (i:Fin n)(z:ℂ)(hz:z∈closedBall (0:ℂ) 1):
    ‖coronaPhi f i z‖≤M*K:=by
  unfold coronaPhi
  rw [norm_mul,Complex.norm_conj]
  exact mul_le_mul (hF i z hz) (hInv z hz) (norm_nonneg _) ((norm_nonneg _).trans (hF i z hz))

/-- Actual normalized H² scalar-row Corona preimages. Every skew
correction is obtained from the explicitly derived analytic moment
bound. There is no assumed analytic bounded right inverse, boundary
factorization, or Corona theorem. The L² equations and finite
nonnegative coefficient convolution are both literal. -/
theorem actual_scalar_Hardy_normalized_solve {R:ℝ}(hR:1<R)
    (f:Fin n→ℂ→ℂ)(h:ℂ→ℂ)(H:CoronaL2)
    (hf:∀i,AnalyticOnNhd ℂ (f i) (ball 0 R))
    (hh:AnalyticOnNhd ℂ h (ball 0 R))
    (hD:∀z∈ball (0:ℂ) R,coronaDenominator f z≠0)
    (M K:ℝ)(hM:0≤M)(hK:0≤K)
    (hF:∀i z,z∈closedBall (0:ℂ) 1→‖f i z‖≤M)
    (hInv:∀z∈closedBall (0:ℂ) 1,‖(coronaDenominator f z)⁻¹‖≤K)
    (a:Fin n→ℕ→ℂ)
    (ha:∀i,Summable (fun j=>‖a i j‖))
    (hEq:∀i,EqOn (f i) (fun z=>∑'j,a i j*z^j) (closedBall 0 1))
    (hH:H=ᵐ[coronaHaar] (h∘coronaCirclePoint))
    (hHnorm:‖H‖≤1)(hHenergy:circleAverage (fun z=>‖h z‖^2) 0 1≤1):
    ∃b:Fin n→CoronaHardySeq,
      (∀k:ℕ,∑i:Fin n,∑j∈Finset.range (k+1),a i j*b i (k-j)=
        fourierCoeff H (k:ℤ))∧
      ∀i,‖b i‖≤M*K+(n:ℝ)*M*coronaCorrectionC n M K:=by
  classical
  have hSub:closedBall (0:ℂ) 1⊆ball 0 R:=closedBall_subset_ball hR
  let u:=coronaSkew f h
  have hu:∀i j,ContinuousOn (u i j) (closedBall 0 1):=fun i j=>
    (corona_skew_contDiffOn f h hf hh hD i j).continuousOn.mono hSub
  have hφ:∀i,ContinuousOn (coronaPhi f i) (closedBall 0 1):=fun i=>
    (corona_phi_contDiffOn f hf hD i).continuousOn.mono hSub
  let fB:=fun i=>coronaAnalyticBoundary ((hf i).continuousOn.mono hSub) M hM (hF i)
  let φB:=fun i=>coronaAnalyticBoundary (hφ i) (M*K) (mul_nonneg hM hK)
    (corona_norm_phi hR f M K hF hInv i)
  obtain ⟨c,hc⟩:=Classical.skolem.mp (fun i=>Classical.skolem.mp (fun j=>
    corona_actual_skew_moment_seq hR f h hf hh hD M K hM hK hF hInv hHenergy i j))
  let v:=fun i j=>coronaNegativeBoundary (c i j)
  have hv:∀i j,v j i= -v i j:=by
    intro i j
    have H':c j i= -c i j:=by
      apply lp.ext;funext k
      change c j i k= -(c i j k)
      rw [(hc j i).1 k,(hc i j).1 k]
      have hE:(fun z=>u j i z*z^k)=(fun z=>(-1:ℂ)*(u i j z*z^k)):=by
        funext z
        unfold u
        rw [coronaSkew_antisymm]
        ring
      rw [hE,coronaDiskIntegral_mul_const]
      ring
    exact (congrArg coronaNegativeBoundary H').trans (coronaNegativeBoundary_opposite _)
  let D:=fun i z=>h z*wirtingerBar (coronaPhi f i) z
  let U:=fun i j z=>f j z*u i j z
  have hDc:∀i,ContinuousOn (D i) (closedBall 0 1):=fun i=>
    (hh.continuousOn.mono hSub).mul ((corona_phiBar_contDiffOn f hf hD i).continuousOn.mono hSub)
  have hUc:∀i j,ContinuousOn (U i j) (closedBall 0 1):=fun i j=>
    ((hf j).continuousOn.mono hSub).mul (hu i j)
  have hRow:∀ᵐt∂coronaHaar,∑i:Fin n,(fB i).val t*(φB i).val t=1:=by
    filter_upwards [] with t
    exact coronaPhi_partition f (hD _ (hSub (coronaCirclePoint_mem t)))
  have hKos:∀i z,z∈closedBall (0:ℂ) 1→D i z+∑j:Fin n,U i j z=0:=by
    intro i z hz
    exact coronaSkew_koszul f h isOpen_ball hf hD i (hSub hz)
  have hStokes:∀(i:Fin n)(k:ℕ),
      fourierCoeff (coronaBoundaryCLM (φB i) H) (coronaNegativeIndex k)=
        coronaDiskIntegral (fun z=>D i z*z^k):=by
    intro i k
    have hAE:coronaBoundaryCLM (φB i) H=ᵐ[coronaHaar]
        ((fun z=>coronaPhi f i z*h z)∘coronaCirclePoint):=by
      filter_upwards [coronaBoundaryCLM_ae (φB i) H,hH] with t ht hh'
      rw [ht,hh']
      rfl
    rw [congrFun (fourierCoeff_congr_ae hAE) (coronaNegativeIndex k)]
    have hC:ContDiffOn ℝ 1 (fun z=>coronaPhi f i z*h z) (ball 0 R):=
      (corona_phi_contDiffOn f hf hD i).mul (corona_analytic_real_contDiffOn hh)
    rw [corona_boundary_stokes_moment hR hC]
    apply coronaDiskIntegral_congr
    intro z hz
    have hZ:=hSub hz
    have hFd:∀i,DifferentiableAt ℂ (f i) z:=fun i=>(hf i z hZ).differentiableAt
    change wirtingerBar (fun z=>coronaPhi f i z*h z) z*z^k=D i z*z^k
    rw [wirtingerBar_mul (coronaPhi_diff f i hFd (hD z hZ))
      ((hh z hZ).differentiableAt.restrictScalars ℝ),
      holomorphic_wirtingerBar (hh z hZ).differentiableAt, mul_zero,add_zero]
    unfold D
    ring
  have hMom:∀(i j:Fin n)(k:ℕ),
      fourierCoeff (coronaBoundaryCLM (fB j) (v i j)) (coronaNegativeIndex k)=
        coronaDiskIntegral (fun z=>U i j z*z^k):=by
    intro i j k
    obtain ⟨B,hB⟩:=(isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn (hu i j)
    let L:=max 0 B
    have hL:0≤L:=le_max_left _ _
    have hUbound:∀z∈closedBall (0:ℂ) 1,‖u i j z‖≤L:=
      fun z hz=>(hB z hz).trans (le_max_right _ _)
    exact corona_negative_moment_product ((hf j).continuousOn.mono hSub) (hu i j)
      M L hM hL (hF j) hUbound (a j) (ha j) (hEq j) (c i j) (hc i j).1 k
  obtain ⟨g,hNeg,hIdentity,hBound⟩:=actual_corona_boundary_skew_receiver fB φB H v D U hDc hUc hv
    hRow hKos hStokes hMom
  obtain ⟨b,hb⟩:=Classical.skolem.mp (fun i=>coronaPositiveBoundary_of_negative_zero (g i) (hNeg i))
  refine ⟨b,?_ ,?_⟩
  · intro k
    have hhI:=congrArg (fun G:CoronaL2=>coronaFourierBasis.repr G (k:ℤ)) hIdentity
    rw [map_sum,lp.coeFn_sum,Finset.sum_apply] at hhI
    have hCoef:∀i:Fin n,coronaFourierBasis.repr (coronaBoundaryCLM (fB i) (g i)) (k:ℤ)=
        ∑j∈Finset.range (k+1),a i j*b i (k-j):=by
      intro i
      rw [show coronaFourierBasis.repr (coronaBoundaryCLM (fB i) (g i)) (k:ℤ)=
        fourierCoeff (coronaBoundaryCLM (fB i) (g i)) (k:ℤ) from fourierBasis_repr _ _,
        ←(hb i).1]
      exact corona_positive_product_coefficient ((hf i).continuousOn.mono hSub) M hM (hF i) (a i) (ha i) (hEq i) (b i) k
    rw [Finset.sum_congr rfl (fun i _=>hCoef i)] at hhI
    simpa only [coronaFourierBasis,fourierBasis_repr] using hhI
  · intro i
    rw [(hb i).2]
    refine (hBound i).trans ?_
    change (M*K)*‖H‖+∑j:Fin n,M*‖v i j‖≤_
    have hN:∀j:Fin n,‖v i j‖≤coronaCorrectionC n M K:=fun j=>
      (coronaNegativeBoundary_norm (c i j)).trans_le (hc i j).2
    calc
      _≤M*K+∑j:Fin n,M*coronaCorrectionC n M K:=by
        apply add_le_add (mul_le_of_le_one_right (mul_nonneg hM hK) hHnorm)
        exact Finset.sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (hN j) hM)
      _=_:=by simp [Finset.sum_const,nsmul_eq_mul];ring
end
end R157
