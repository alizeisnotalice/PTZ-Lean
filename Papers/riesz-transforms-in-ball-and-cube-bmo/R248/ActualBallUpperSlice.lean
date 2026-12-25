import R248.ActualBallUpperPolar
import R248.ActualSphereBoundedKernel
import R248.ActualShellPolar

/-! Actual measurable spherical source slices for the exterior real
Riesz vector. No measurability of a choice of L² representatives is
needed: all two-parameter integrands below are genuine scalar functions. -/
namespace R248.Actual
open Real MeasureTheory Filter Set Metric Finset
open R248.SphereBetaAlgebra
open scoped ENNReal Topology Classical RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000

def ballVolume (d:ℕ):ℝ:=volume.real (closedBall (0:Space d) 1)

theorem ballVolume_pos {d:ℕ} (hd:0<d):0<ballVolume d:=by
  exact ENNReal.toReal_pos (measure_ball_pos volume (0:Space d) zero_lt_one |>.trans_le (measure_mono ball_subset_closedBall) |>.ne')
    (isCompact_closedBall (0:Space d) 1).measure_lt_top.ne

theorem sphereArea_eq_ballVolume {d:ℕ} (hd:0<d):sphereArea d=(d:ℝ)*ballVolume d:=by
  letI:Nontrivial (Space d):=by
    haveI:Nonempty (Fin d):=Fin.pos_iff_nonempty.mp hd
    infer_instance
  rw [sphereArea_eq,ballVolume,Measure.real,Measure.real,Measure.addHaar_closedBall_eq_addHaar_ball]

def ballVectorKernel {d:ℕ} (x:Space d):Space d:=
  (rieszConstant d / ‖x‖^(d+1)) • x

theorem ballVectorKernel_measurable (d:ℕ):Measurable (@ballVectorKernel d):=
  (measurable_const.div (continuous_norm.measurable.pow_const _)).smul measurable_id

theorem ballVectorKernel_coord {d:ℕ} (x:Space d) (i:Fin d):
    (ballVectorKernel x) i=(classicalKernel i x).re:=by
  unfold ballVectorKernel classicalKernel rieszConstant
  rw [PiLp.smul_apply,smul_eq_mul,Complex.ofReal_re]
  ring

theorem ballVectorKernel_norm_bound {d:ℕ} {δ:ℝ} (hδ:0<δ) (x:Space d) (hx:δ≤‖x‖):
    ‖ballVectorKernel x‖≤rieszConstant d/δ^d:=by
  have hx0:0<‖x‖:=hδ.trans_le hx
  unfold ballVectorKernel
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (rieszConstant_pos d).le (by positivity)),pow_succ]
  have H:rieszConstant d/(‖x‖^d*‖x‖)*‖x‖=rieszConstant d/‖x‖^d:=by field_simp [hx0.ne'] <;> ring
  rw [H]
  exact div_le_div_of_nonneg_left (rieszConstant_pos d).le (pow_pos hδ _) (pow_le_pow_left₀ hδ.le hx _)

def ballPhysical {d:ℕ} (Q:Space d→Space d) (x:Space d):ℝ:=
  ∫ y,⟪Q y,ballVectorKernel (x-y)⟫_ℝ

theorem ballPhysical_measurable {d:ℕ} {Q:Space d→Space d} (hQ:Measurable Q):Measurable (ballPhysical Q):=by
  unfold ballPhysical
  exact ((hQ.comp measurable_snd).inner ((ballVectorKernel_measurable d).comp (measurable_fst.sub measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable

theorem ballPhysical_integrand {d:ℕ} {Q:Space d→Space d} (hQ:Measurable Q) (hI:Integrable Q)
    {δ:ℝ} (hδ:0<δ) (x:Space d) (hsep:∀ y,Q y≠0→δ≤‖x-y‖):
    Integrable (fun y=>⟪Q y,ballVectorKernel (x-y)⟫_ℝ):=by
  apply (hI.norm.mul_const (rieszConstant d/δ^d)).mono'
    (hQ.inner ((ballVectorKernel_measurable d).comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  exact Eventually.of_forall fun y=>by
    by_cases hy:Q y=0
    · simp [hy]
    · rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (ballVectorKernel_norm_bound hδ _ (hsep y hy)) (norm_nonneg _))

def ballAngular {d:ℕ} (Q:Space d→Space d) (s ρ:ℝ) (u:UnitSphere d):ℝ:=
  ∫ v:UnitSphere d,⟪Q (s • v.1),sphereDBoundedMap d ρ (u,v)-sphereDBoundedMap d 0 (u,v)⟫_ℝ ∂sphereProb d

theorem ballAngular_measurable {d:ℕ} (hd:0<d) {Q:Space d→Space d} (hQ:Measurable Q):
    Measurable (fun p:(ℝ×ℝ)×UnitSphere d=>ballAngular Q p.1.1 p.1.2 p.2):=by
  letI:IsProbabilityMeasure (sphereProb d):=sphereProb_probability hd
  letI:IsFiniteMeasure (sphereProb d):=⟨(sphereProb_univ hd).trans_lt ENNReal.one_lt_top⟩
  letI:SFinite (sphereProb d):=inferInstance
  let f:=fun p:((ℝ×ℝ)×UnitSphere d)×UnitSphere d=>Q (p.1.1.1 • p.2.1)
  let K:=fun p:((ℝ×ℝ)×UnitSphere d)×UnitSphere d=>
    sphereDBoundedMap d p.1.1.2 (p.1.2,p.2)-sphereDBoundedMap d 0 (p.1.2,p.2)
  have hF:Measurable f:=hQ.comp ((measurable_fst.comp (measurable_fst.comp measurable_fst)).smul (measurable_subtype_coe.comp measurable_snd))
  have hK:Continuous K:=by
    unfold K
    have hA:Continuous (fun p:((ℝ×ℝ)×UnitSphere d)×UnitSphere d=>p.1.1.2):=continuous_snd.comp (continuous_fst.comp continuous_fst)
    have hB:Continuous (fun p:((ℝ×ℝ)×UnitSphere d)×UnitSphere d=>(p.1.2,p.2)):=(continuous_snd.comp continuous_fst).prodMk continuous_snd
    exact (continuous_eval.comp (((sphereDBoundedMap_cont d).comp hA).prodMk hB)).sub (continuous_eval.comp (continuous_const.prodMk hB))
  exact ((hF.inner hK.measurable).stronglyMeasurable.integral_prod_right' (ν:=sphereProb d)).measurable

def ballAngularAbs {d:ℕ} (Q:Space d→Space d) (s ρ:ℝ):ℝ≥0∞:=
  ∫⁻ u:UnitSphere d,ENNReal.ofReal |ballAngular Q s ρ u| ∂sphereProb d

theorem ballAngularAbs_measurable {d:ℕ} (hd:0<d) {Q:Space d→Space d} (hQ:Measurable Q):
    Measurable (fun p:ℝ×ℝ=>ballAngularAbs Q p.1 p.2):=by
  letI:IsProbabilityMeasure (sphereProb d):=sphereProb_probability hd
  letI:IsFiniteMeasure (sphereProb d):=⟨(sphereProb_univ hd).trans_lt ENNReal.one_lt_top⟩
  letI:SFinite (sphereProb d):=inferInstance
  exact ((ballAngular_measurable hd hQ).abs.ennreal_ofReal).lintegral_prod_right' (ν:=sphereProb d)

theorem sphereLp_norm_sq {d:ℕ} (q:SphereVectorL2 d):‖q‖^2=∫ v,‖q v‖^2 ∂sphereProb d:=by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun v=>real_inner_self_eq_norm_sq (q v)

theorem sphereScalarLp_norm_sq {d:ℕ} (q:SphereL2 d):‖q‖^2=∫ v,‖q v‖^2 ∂sphereProb d:=by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  exact Eventually.of_forall fun v=>real_inner_self_eq_norm_sq (q v)

theorem sphereScalarLp_L1 {d:ℕ} (hd:0<d) (q:SphereL2 d):
    (∫⁻ v,ENNReal.ofReal ‖q v‖ ∂sphereProb d)≤ENNReal.ofReal ‖q‖:=by
  letI:IsProbabilityMeasure (sphereProb d):=sphereProb_probability hd
  letI:IsFiniteMeasure (sphereProb d):=⟨(sphereProb_univ hd).trans_lt ENNReal.one_lt_top⟩
  letI:SFinite (sphereProb d):=inferInstance
  have hI:Integrable (fun v=>q v) (sphereProb d):=(Lp.memLp q).integrable (by norm_num)
  have H:=integral_mul_norm_le_Lp_mul_Lq (μ:=sphereProb d) Real.HolderConjugate.two_two (show MemLp (fun v=>q v) (ENNReal.ofReal 2) (sphereProb d) by simpa only [ENNReal.ofReal_ofNat] using Lp.memLp q)
      (show MemLp (fun _:UnitSphere d=>(1:ℝ)) (ENNReal.ofReal 2) (sphereProb d) from memLp_const _)
  simp only [norm_one,mul_one,Real.one_rpow,integral_const,measureReal_univ_eq_one,smul_eq_mul,one_mul] at H
  simp only [Real.rpow_two,norm_one,one_pow,mul_one,Real.one_rpow] at H
  rw [←sphereScalarLp_norm_sq,←Real.sqrt_eq_rpow,Real.sqrt_sq (norm_nonneg _)] at H
  simp_rw [ofReal_norm_eq_enorm]
  rw [←ofReal_integral_norm_eq_lintegral_enorm hI]
  simpa only [ofReal_norm_eq_enorm] using ENNReal.ofReal_le_ofReal H

theorem ballAngularAbs_L2 {d:ℕ} [Fact (0<d)] {Q:Space d→Space d} {s:ℝ}
    (q:SphereVectorL2 d) (hq:∀ᵐ v∂sphereProb d,q v=Q (s • v.1)) (ρ:ℝ):
    ballAngularAbs Q s ρ≤ENNReal.ofReal ‖sphereKernelLp (sphereDBoundedMap d ρ) q-sphereKernelLp (sphereDBoundedMap d 0) q‖:=by
  letI:IsProbabilityMeasure (sphereProb d):=sphereProb_probability Fact.out
  let A:=sphereKernelLp (sphereDBoundedMap d ρ) q
  let B:=sphereKernelLp (sphereDBoundedMap d 0) q
  have hEq:∀ u:UnitSphere d,ballAngular Q s ρ u=sphereKernelOutput (sphereDBoundedMap d ρ) q u-sphereKernelOutput (sphereDBoundedMap d 0) q u:=by
    intro u
    unfold ballAngular
    rw [sphereKernelOutput_eq,sphereKernelOutput_eq]
    have h1:Integrable (fun v:UnitSphere d=>⟪q v,sphereDBoundedMap d ρ (u,v)⟫_ℝ) (sphereProb d):=by
      have h:=L2.integrable_inner (𝕜:=ℝ) q (sphereKernelMap (sphereDBoundedMap d ρ) u)
      apply h.congr
      filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) (sphereProb d) ((sphereDBoundedMap d ρ).curry u)] with v hv
      change (sphereKernelMap (sphereDBoundedMap d ρ) u) v=(sphereDBoundedMap d ρ) (u,v) at hv
      rw [hv]
    have h0:Integrable (fun v:UnitSphere d=>⟪q v,sphereDBoundedMap d 0 (u,v)⟫_ℝ) (sphereProb d):=by
      have h:=L2.integrable_inner (𝕜:=ℝ) q (sphereKernelMap (sphereDBoundedMap d 0) u)
      apply h.congr
      filter_upwards [ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) (sphereProb d) ((sphereDBoundedMap d 0).curry u)] with v hv
      change (sphereKernelMap (sphereDBoundedMap d 0) u) v=(sphereDBoundedMap d 0) (u,v) at hv
      rw [hv]
    rw [←integral_sub h1 h0]
    apply integral_congr_ae
    filter_upwards [hq] with v hv
    rw [←hv,inner_sub_right]
  have hAE:∀ᵐ u∂sphereProb d,ballAngular Q s ρ u=(A-B) u:=by
    filter_upwards [Lp.coeFn_sub A B,ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) (sphereProb d) (sphereKernelOutput (sphereDBoundedMap d ρ) q),
      ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℝ) (sphereProb d) (sphereKernelOutput (sphereDBoundedMap d 0) q)] with u hu hA hB
    change A u=sphereKernelOutput (sphereDBoundedMap d ρ) q u at hA
    change B u=sphereKernelOutput (sphereDBoundedMap d 0) q u at hB
    rw [hEq,hu,Pi.sub_apply,hA,hB]
  unfold ballAngularAbs
  calc
    _=∫⁻ u:UnitSphere d,ENNReal.ofReal ‖(A-B) u‖ ∂sphereProb d:=lintegral_congr_ae (hAE.mono fun u hu=>by dsimp only;rw [hu,Real.norm_eq_abs])
    _≤_:=sphereScalarLp_L1 Fact.out _

end
end R248.Actual
