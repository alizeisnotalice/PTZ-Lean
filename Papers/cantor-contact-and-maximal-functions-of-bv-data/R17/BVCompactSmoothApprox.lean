import R136.SmoothAnnularCutoff
import R17.HistoryIBPReceiver
import R136.BVApproximation
import R136.BVMollificationEnergy
import R17.ActualGradientGrid
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution Gradient
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)]

/-- A true nonnegative global BV datum's standard Euclidean mollification
is globally integrable, stays nonnegative, and has total first-order
smooth energy no larger than the actual input variation. -/
theorem actual_mollification_energy_and_integrable {u:X d→ℝ}
    (hu:Integrable u volume)(hN:∀x,0≤u x)(G:R136.PolarGradient univ u)(n:ℕ):
    let f:=R136.mollification u n
    ContDiff ℝ 1 f ∧ Integrable f volume ∧ (∀x,0≤f x) ∧
      Integrable (fun x=>‖fderiv ℝ f x‖) volume ∧
      (∫ x,‖fderiv ℝ f x‖ ∂volume)≤(G.mass univ).toReal:=by
  let f:=R136.mollification u n
  let φ:=R136.shrinkingBump d n
  let k:=φ.normed (volume:Measure (X d))
  have hkc:Continuous k:=φ.continuous_normed
  have hkI:Integrable k volume:=hkc.integrable_of_hasCompactSupport φ.hasCompactSupport_normed
  have hfi:Integrable f volume:=hu.integrable_convolution (lsmul ℝ ℝ) hkI
  have hfs:ContDiff ℝ 1 f:=
    φ.hasCompactSupport_normed.contDiff_convolution_right (lsmul ℝ ℝ) hu.locallyIntegrable φ.contDiff_normed
  have hfN:∀ x,0≤f x:=by
    intro x
    change 0≤(u ⋆[lsmul ℝ ℝ,volume] k) x
    rw [convolution_def]
    apply integral_nonneg
    intro y
    exact mul_nonneg (hN y) (φ.nonneg_normed (μ:=volume) _)
  have hE:=R136.mollification_total_energy hu.locallyIntegrable G n
  have hDf:Integrable (fun x=>‖fderiv ℝ f x‖) volume:=by
    refine ⟨(hfs.continuous_fderiv (by norm_num)).norm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x=>norm_nonneg (fderiv ℝ f x))]
    exact hE.trans_lt G.finite
  refine ⟨hfs,hfi,hfN,hDf,?_⟩
  have H:=ofReal_integral_eq_lintegral_ofReal hDf (Eventually.of_forall fun x=>norm_nonneg (fderiv ℝ f x))
  have h:=ENNReal.toReal_mono G.finite.ne (H.trans_le hE)
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _)] at h

/-- There is arbitrarily accurate L¹ mollification, using the proved
actual BV translation budget, not a smooth-density assumption. -/
theorem actual_mollification_approx {u:X d→ℝ}
    (hu:Integrable u volume)(hN:∀x,0≤u x)(G:R136.PolarGradient univ u)
    {ε:ℝ}(hε:0<ε):
    ∃ n:ℕ,(∫x,|R136.mollification u n x-u x| ∂volume)<ε:=by
  have HT:Tendsto (fun n=> (R136.shrinkingBump d n).rOut*(G.mass univ).toReal)
      atTop (𝓝 0):=by simpa using (R136.shrinkingBump_radius_tends d).mul_const ((G.mass univ).toReal)
  obtain ⟨n,hn⟩:∃n:ℕ,(R136.shrinkingBump d n).rOut*(G.mass univ).toReal<ε:=
    (HT.eventually (Iio_mem_nhds hε)).exists
  have hF:Integrable (R136.mollification u n) volume:=(actual_mollification_energy_and_integrable hu hN G n).2.1
  have hI:Integrable (fun x=>|R136.mollification u n x-u x|) volume:=(hF.sub hu).abs
  have H:=R136.bv_mollification_L1_error hu.locallyIntegrable G n
  rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>abs_nonneg _),
    ←ENNReal.ofReal_toReal G.finite.ne,←ENNReal.ofReal_mul (R136.shrinkingBump d n).rOut_pos.le] at H
  exact ⟨n,((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (R136.shrinkingBump d n).rOut_pos.le ENNReal.toReal_nonneg)).mp H).trans_lt hn⟩

/-- True compact smooth cutoffs of a fixed smooth integrable function
converge in L¹, and their derivative error is an explicit inverse-radius
quantity. -/
theorem actual_cutoff_approx {f:X d→ℝ}(hf:Integrable f volume)(hfs:ContDiff ℝ 1 f)
    (hDf:Integrable (fun x=>‖fderiv ℝ f x‖) volume)
    {ε:ℝ}(hε:0<ε):
    ∃ h:X d→ℝ,ContDiff ℝ 1 h ∧ HasCompactSupport h ∧
      (∀x,0≤f x→0≤h x) ∧ (∫x,|h x-f x| ∂volume)<ε ∧
      (∫x,‖fderiv ℝ h x‖ ∂volume)≤(∫x,‖fderiv ℝ f x‖ ∂volume)+ε:=by
  let r:=fun n:ℕ=>(n:ℝ)+1
  have hr(n:ℕ):0<r n:=by unfold r;positivity
  let φ:=fun n=>R136.annularCutoff (0:X d) (r n) (r n)
  let p:=fun n x=>|(φ n x)*f x-f x|
  have hφS(n:ℕ):ContDiff ℝ 1 (φ n):=(R136.annularCutoff_smooth _ _ _).of_le (by norm_num)
  have hφK(n:ℕ):HasCompactSupport (φ n):=R136.annularCutoff_compact _ (hr n) (hr n)
  have hφ(n:ℕ)(x:X d):0≤φ n x∧φ n x≤1:=R136.annularCutoff_range _ _ _ _
  have hp(n:ℕ)(x:X d):‖p n x‖≤|f x|:=by
    change ‖|(φ n x)*f x-f x|‖≤|f x|
    rw [Real.norm_eq_abs,abs_abs,←sub_one_mul,abs_mul]
    have H:|φ n x-1|≤1:=abs_le.mpr ⟨by linarith [(hφ n x).1],by linarith [(hφ n x).2]⟩
    exact (mul_le_mul_of_nonneg_right H (abs_nonneg _)).trans_eq (one_mul _)
  have hMeas(n:ℕ):AEStronglyMeasurable (p n) volume:=
    ((hφS n).continuous.mul hfs.continuous |>.sub hfs.continuous).abs.aestronglyMeasurable
  have hPT:∀ᵐ x ∂(volume:Measure (X d)),Tendsto (fun n=>p n x) atTop (𝓝 0):=by
    apply Eventually.of_forall
    intro x
    apply tendsto_const_nhds.congr'
    obtain ⟨N,hN⟩:=exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have hx:x∈closedBall (0:X d) (r n):=by
      rw [mem_closedBall,dist_zero_right]
      unfold r
      exact hN.le.trans (by exact_mod_cast (show N≤n+1 by omega))
    simp only [p,φ,R136.annularCutoff_one _ (hr n) (hr n) hx,one_mul,sub_self,abs_zero]
  have hT:Tendsto (fun n=>∫x,p n x ∂volume) atTop (𝓝 0):=by
    simpa only [integral_zero] using tendsto_integral_of_dominated_convergence _ hMeas hf.abs
      (fun n=>Eventually.of_forall (hp n)) hPT
  have hCostT:Tendsto (fun n=>R136.annularCutoffC/r n*(∫x,|f x| ∂volume)) atTop (𝓝 0):=by
    have H:Tendsto (fun n:ℕ=>1/r n) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
    have H':Tendsto (fun n=>R136.annularCutoffC*(1/r n)*(∫x,|f x| ∂volume)) atTop (𝓝 0):=by
      simpa using (H.const_mul R136.annularCutoffC).mul_const (∫x,|f x| ∂volume)
    apply H'.congr
    intro n
    ring
  obtain ⟨n,hn1,hn2⟩:=((hT.eventually (Iio_mem_nhds hε)).and
    (hCostT.eventually (Iio_mem_nhds hε))).exists
  let h:=fun x=>φ n x*f x
  have hS:ContDiff ℝ 1 h:=(hφS n).mul hfs
  have hK:HasCompactSupport h:=(hφK n).mul_right
  refine ⟨h,hS,hK,fun x hfx=>mul_nonneg (hφ n x).1 hfx,hn1,?_⟩
  have hDf':Integrable (fun x=>‖fderiv ℝ h x‖) volume:=
    lipschitz_compact_derivative_norm_integrable
      (Classical.choose_spec (ContDiff.lipschitzWith_of_hasCompactSupport hK hS (by norm_num))) hK
  have hBound(x:X d):‖fderiv ℝ h x‖≤‖fderiv ℝ f x‖+(R136.annularCutoffC/r n)*|f x|:=by
    have hP:‖fderiv ℝ (φ n) x‖≤R136.annularCutoffC/r n:=by
      apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg R136.annularCutoffC_pos.le (hr n).le)
      intro v
      rw [Real.norm_eq_abs,mul_comm]
      simpa only [φ,mul_comm] using R136.annularCutoff_deriv_bound (0:X d) (hr n) (hr n) x v
    unfold h
    rw [fderiv_mul ((hφS n).differentiable (by norm_num) x) (hfs.differentiable (by norm_num) x)]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hφ n x).1]
    have H:=mul_le_mul_of_nonneg_right (hφ n x).2 (norm_nonneg (fderiv ℝ f x))
    have H':=mul_le_mul_of_nonneg_left hP (abs_nonneg (f x))
    nlinarith
  calc
    _≤∫x,‖fderiv ℝ f x‖+(R136.annularCutoffC/r n)*|f x| ∂volume:=
      integral_mono hDf' (hDf.add (hf.abs.const_mul _)) hBound
    _=(∫x,‖fderiv ℝ f x‖ ∂volume)+(R136.annularCutoffC/r n)*(∫x,|f x| ∂volume):=by
      rw [integral_add hDf (hf.abs.const_mul _),integral_const_mul]
    _≤_:=add_le_add_left hn2.le _

/-- Actual smooth compact nonnegative approximants with arbitrarily
small L¹ error and variation energy slack. Exact unit leading factor from
the mollification mass identity. -/
theorem actual_BV_smooth_compact_approx {u:X d→ℝ}
    (hu:Integrable u volume)(hN:∀x,0≤u x)(G:R136.PolarGradient univ u)
    {ε:ℝ}(hε:0<ε):
    ∃ f:X d→ℝ,ContDiff ℝ 1 f ∧ HasCompactSupport f ∧ (∀x,0≤f x) ∧
      (∫x,|f x-u x| ∂volume)<ε ∧
      (∫x,‖gradient f x‖ ∂volume)≤(G.mass univ).toReal+ε:=by
  obtain ⟨n,hn⟩:=actual_mollification_approx hu hN G (show 0<ε/2 by positivity)
  let m:=R136.mollification u n
  obtain ⟨hms,hmi,hmN,hmD,hmE⟩:=actual_mollification_energy_and_integrable hu hN G n
  obtain ⟨f,hfs,hfK,hfN,hfE,hfD⟩:=actual_cutoff_approx hmi hms hmD (show 0<ε/2 by positivity)
  have hfi:Integrable f volume:=hfs.continuous.integrable_of_hasCompactSupport hfK
  refine ⟨f,hfs,hfK,fun x=>hfN x (hmN x),?_,?_⟩
  · refine (integral_mono ((hfi.sub hu).abs) (((hfi.sub hmi).abs).add ((hmi.sub hu).abs)) ?_).trans_lt ?_
    · intro x
      have H:=abs_add_le (f x-m x) (m x-u x)
      simpa only [sub_add_sub_cancel] using H
    · have H:=integral_add ((hfi.sub hmi).abs) ((hmi.sub hu).abs)
      change (∫ x,|f x-m x|+|m x-u x| ∂volume)=(∫x,|f x-m x| ∂volume)+(∫x,|m x-u x| ∂volume) at H
      change (∫ x,|f x-m x|+|m x-u x| ∂volume)<ε
      rw [H]
      linarith
  · simp_rw [gradient_norm_eq]
    linarith

end
end R17
