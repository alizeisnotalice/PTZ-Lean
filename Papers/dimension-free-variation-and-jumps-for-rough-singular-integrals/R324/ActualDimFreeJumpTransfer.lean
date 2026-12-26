import R324.ActualPlanarJumpSlice
namespace R324
open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology Classical Matrix BigOperators
noncomputable section
set_option maxHeartbeats 2500000
variable {n N:ℕ}

/-- The actual dimension-free finite jump transfer, conditional solely on
the explicitly stated planar estimate (DHL analytic input). All geometry,
cost, Haar, Fubini, nonlinear averaging, actual count and conjugacy are
kernel-proved in the imports. This is not a declaration of the full paper
until PlanarFiniteJumpAt is discharged. -/
theorem actual_dim_free_finite_jump_transfer {s r C:ℝ}(hs:0<s)(hr:1≤r)(hr2:r<2)
    (hrs:1≤r*s)(hC:0<C)(hPlane:PlanarFiniteJumpAt s C)
    (ε:Time N→ℝ)(R:ℝ)(hε:Monotone ε)(hR:∀i,0<ε i∧ε i<R)
    {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (hZero:(∫z,Ω z ∂sphereLaw n)=0){M:ℝ}(hM:∀x,‖f x‖≤M)
    {A L lam:ℝ}(hA:0<A)(hL:0<L)(hlam:0<lam)(hMod:orliczModular (sphereLaw n) Ω A≤1)
    (hInput:(∫⁻x,ENNReal.ofReal (‖f x‖^(2*s)) ∂volume)≤ENNReal.ofReal (L^(2*s))):
    positiveMoment volume s (fun x=>(finiteJumpCount (fun i=>angularTruncation Ω f (ε i) R x) (4*lam):ℝ≥0∞))≤
      ENNReal.ofReal ((4*C*A*L/lam)^(2*min 1 s))*geometricJumpFactor r s:=by
  have hΩ:Integrable Ω (sphereLaw n):=
    orlicz_g_integrable hmΩ hA (hMod.trans_lt ENNReal.one_lt_top)
  let a:O (n+2)×Vec (n+2)→Time N→ℂ:=fun p i=>planarTruncation Ω f p.1 (ε i) R p.2
  have ha:∀i,Measurable (fun p=>a p i):=fun i=>planarTruncation_joint_measurable hmΩ hmf _ _
  have hai:∀x i,Integrable (fun Q=>a (Q,x) i) (orthoHaar (n+2)):=fun x i=>
    planarTruncation_integrable_frame hmΩ hΩ hmf hM x (hR i).1 (hR i).2
  let w:O (n+2)→ℝ:=fun Q=>C*frameScale Ω A Q*L
  have hw:Measurable w:=(measurable_const.mul (frameScale_measurable hmΩ hA)).mul_const L
  have hwP:∀Q,0<w Q:=fun Q=>mul_pos (mul_pos hC (frameScale_pos Ω hA Q)) hL
  have hwI:Integrable w (orthoHaar (n+2)):=
    ((frameScale_integrable hmΩ hA hMod).const_mul C).mul_const L
  let H:ℝ:=∫Q,w Q ∂orthoHaar (n+2)
  have hH:0<H:=by
    have hLower:∀Q,C*(2*A)*L≤w Q:=by
      intro Q
      unfold w frameScale
      apply mul_le_mul_of_nonneg_right _ hL.le
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact le_mul_of_one_le_right (by positivity) (le_max_left _ _)
    have hh:=integral_mono (integrable_const (C*(2*A)*L)) hwI hLower
    simp only [integral_const,Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul] at hh
    exact (by positivity:0<C*(2*A)*L).trans_le hh
  have hHB:H≤4*C*A*L:=by
    unfold H w
    rw [integral_mul_const,integral_const_mul]
    have hh:∫Q,frameScale Ω A Q ∂orthoHaar (n+2)≤4*A:=(frame_actual_orlicz_budget hmΩ hA hMod).2.2.2
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh hC.le) hL.le).trans_eq (by ring)
  have hInt:(∫⁻Q,ENNReal.ofReal (w Q) ∂orthoHaar (n+2))=ENNReal.ofReal H:=
    (ofReal_integral_eq_lintegral_ofReal hwI (Eventually.of_forall fun Q=>(hwP Q).le)).symm
  have hJ:∀ᵐQ∂orthoHaar (n+2),∀u,0<u→positiveMoment volume s
      (fun x=>(finiteJumpCount (a (Q,x)) u:ℝ≥0∞))≤ENNReal.ofReal ((w Q/u)^(2*min 1 s)):=by
    filter_upwards [actual_frame_kernel_mean_zero hmΩ hΩ,frameScale_admissible_ae hmΩ hA hMod] with Q hQ hS
    intro u hu
    exact actual_planar_jump_slice_budget hs hC hPlane ε R hε hR hmΩ hmf hM Q hQ.2 (frameScale_pos Ω hA Q) hu hL hS hInput
  have hAvg:=actual_weighted_finite_jump_average volume (orthoHaar (n+2)) a ha hai w hw hwP H hH hInt hr hr2 hs hrs hlam hJ
  have hEq:∀x i,angularTruncation Ω f (ε i) R x=∫Q,a (Q,x) i ∂orthoHaar (n+2):=fun x i=>
    actual_radial_annulus_representation hmΩ hΩ hZero hmf hM x (hR i).1 (hR i).2
  simp_rw [hEq]
  have hFac:ENNReal.ofReal ((H/lam)^(2*min 1 s))≤ENNReal.ofReal ((4*C*A*L/lam)^(2*min 1 s)):=ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (div_nonneg hH.le hlam.le) (div_le_div_of_nonneg_right hHB hlam.le) (mul_nonneg (by norm_num) (le_min zero_le_one hs.le)))
  exact hAvg.trans (mul_le_mul_right' hFac (geometricJumpFactor r s))
end
end R324
