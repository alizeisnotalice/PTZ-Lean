import R17.BVCompactSmoothApprox
import R17.ActualStrongMax
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)]

lemma bvSobolevExponent_gt_one (hd:2≤d):1<R136.bvSobolevExponent d:=by
  rw [R136.bvSobolevExponent_eq hd]
  have H:1<(d:ℝ):=by exact_mod_cast (show 1<d by omega)
  apply (lt_div_iff₀ (sub_pos.mpr H)).mpr
  linarith

/-- The actual nonnegative global BV datum has finite genuine Sobolev
moment in d≥2. This uses compact smooth BV approximation and the smooth
Gagliardo estimate, not an assumed BV embedding. -/
theorem actual_BV_sobolev_moment_finite (hd:2≤d) {u:X d→ℝ}
    (hu:Integrable u volume)(hN:∀x,0≤u x)(G:R136.PolarGradient univ u):
    (∫⁻x,ENNReal.ofReal (u x ^ R136.bvSobolevExponent d) ∂volume)<⊤:=by
  let p:=R136.bvSobolevExponent d
  have hp:0<p:=(zero_lt_one.trans (bvSobolevExponent_gt_one hd))
  let ε:=fun j:ℕ=>1/((j:ℝ)+1)
  have hε(j:ℕ):0<ε j:=by unfold ε;positivity
  have hε1(j:ℕ):ε j≤1:=by
    unfold ε
    simpa only [div_one] using one_div_le_one_div_of_le (by norm_num:0<(1:ℝ)) (show (1:ℝ)≤(j:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) j])
  choose f hfs hfK hfN hfE hfD using (fun j=>actual_BV_smooth_compact_approx hu hN G (hε j))
  have hfi(j:ℕ):Integrable (f j) volume:=(hfs j).continuous.integrable_of_hasCompactSupport (hfK j)
  have hSN:Tendsto (fun j=>eLpNorm (f j-u) 1 volume) atTop (𝓝 0):=by
    have HT:Tendsto (fun j=>ENNReal.ofReal (ε j)) atTop (𝓝 0):=by
      simpa only [ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (show Tendsto ε atTop (𝓝 (0:ℝ)) from tendsto_one_div_add_atTop_nhds_zero_nat)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds HT (fun _=>zero_le _)
    intro j
    have hI:Integrable (fun x=>|f j x-u x|) volume:=((hfi j).sub hu).abs
    change eLpNorm (f j-u) 1 volume≤ENNReal.ofReal (ε j)
    rw [eLpNorm_one_eq_lintegral_enorm]
    simp_rw [←ofReal_norm_eq_enorm,Real.norm_eq_abs,Pi.sub_apply]
    rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hfE j).le
  have hMeasure:=tendstoInMeasure_of_tendsto_eLpNorm (p:=1) (one_ne_zero: (1:ℝ≥0∞)≠0)
    (fun j=>(hfi j).aestronglyMeasurable) hu.aestronglyMeasurable hSN
  obtain ⟨ns,hns,hAe⟩:=hMeasure.exists_seq_tendsto_ae
  have hpC:Real.HolderConjugate (Module.finrank ℝ (X d)) p:=by
    rw [finrank_euclideanSpace_fin]
    exact .conjExponent (by exact_mod_cast (show 1<d by omega))
  let F:=fun j x=>ENNReal.ofReal (f (ns j) x)^p
  let K:=R136.bvSobolevConstant d*(ENNReal.ofReal ((G.mass univ).toReal+1))^p
  have hK:K<⊤:=ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (R136.bvSobolevConstant_finite d))
    (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofReal_ne_top)
  have hMeas(j:ℕ):Measurable (F j):=(hfs (ns j)).continuous.measurable.ennreal_ofReal.pow_const p
  have hF(j:ℕ):(∫⁻x,F j x ∂volume)≤K:=by
    have H:=lintegral_pow_le_pow_lintegral_fderiv (volume:Measure (X d)) (hfs (ns j)) (hfK (ns j)) hpC
    simp_rw [←ofReal_norm_eq_enorm,Real.norm_eq_abs,abs_of_nonneg (hfN (ns j) _)] at H
    have hDi:Integrable (fun x=>‖fderiv ℝ (f (ns j)) x‖) volume:=
      lipschitz_compact_derivative_norm_integrable
        (Classical.choose_spec (ContDiff.lipschitzWith_of_hasCompactSupport (hfK (ns j)) (hfs (ns j)) (by norm_num))) (hfK (ns j))
    have hD: (∫⁻x,ENNReal.ofReal ‖fderiv ℝ (f (ns j)) x‖ ∂volume)≤
        ENNReal.ofReal ((G.mass univ).toReal+1):=by
      rw [←ofReal_integral_eq_lintegral_ofReal hDi (Eventually.of_forall fun _=>norm_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      have HH:=hfD (ns j)
      simp_rw [gradient_norm_eq] at HH
      linarith [hε1 (ns j)]
    change (∫⁻x,F j x)≤K
    refine H.trans ?_
    exact mul_le_mul (le_max_right _ _) (ENNReal.rpow_le_rpow hD hp.le) (zero_le _) (zero_le _)
  have hLim:∀ᵐ x ∂volume,liminf (fun j=>F j x) atTop=ENNReal.ofReal (u x ^ p):=by
    filter_upwards [hAe] with x hx
    have H:=((ENNReal.continuous_rpow_const (y:=p)).continuousAt.tendsto.comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx))
    exact H.liminf_eq.trans (ENNReal.ofReal_rpow_of_nonneg (hN x) hp.le)
  calc
    (∫⁻x,ENNReal.ofReal (u x ^ R136.bvSobolevExponent d))=∫⁻x,liminf (fun j=>F j x) atTop:=
      lintegral_congr_ae (hLim.mono fun _ hx=>hx.symm)
    _≤liminf (fun j=>∫⁻x,F j x) atTop:=lintegral_liminf_le hMeas
    _≤K:=liminf_le_of_le (h:=fun b hb=>by obtain ⟨j,hj⟩:=hb.exists;exact hj.trans (hF j))
    _<⊤:=hK

/-- Positive-aperture true maximal function of actual nonnegative BV
is locally integrable, independently of the endpoint BV estimate:
strong p Hardy–Littlewood plus the actual Sobolev moment above. -/
theorem actual_BV_max_locallyIntegrable (hd:2≤d) {u:X d→ℝ} (hm:Measurable u)
    (hu:Integrable u volume)(hN:∀x,0≤u x)(G:R136.PolarGradient univ u)
    {α:ℝ}(hα:0≤α):LocallyIntegrable (maxReal α u) volume:=by
  let p:=R136.bvSobolevExponent d
  have hp:1<p:=bvSobolevExponent_gt_one hd
  let U:=maxReal α u
  have hUm:Measurable U:=(R136.posMax_measurable hα _).ennreal_toReal
  have hUN(x:X d):0≤U x:=ENNReal.toReal_nonneg
  have hMom:(∫⁻x,ENNReal.ofReal ((U x)^p) ∂volume)<⊤:=
    (actual_maximal_strong_rpow hm hu hN hα hp).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (actual_BV_sobolev_moment_finite hd hu hN G))
  rw [locallyIntegrable_iff]
  intro K hK
  let μ:Measure (X d):=volume.restrict K
  letI:IsFiniteMeasure μ:=⟨by rw [Measure.restrict_apply_univ];exact hK.measure_lt_top⟩
  refine ⟨hUm.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hUN)]
  have HM:(∫⁻x,ENNReal.ofReal ((U x)^p) ∂μ)<⊤:=
    (lintegral_mono' Measure.restrict_le_self (le_refl _)).trans_lt hMom
  calc
    _≤∫⁻x,(1:ℝ≥0∞)+ENNReal.ofReal ((U x)^p) ∂μ:=by
      apply lintegral_mono
      intro x
      by_cases h:U x≤1
      · exact (ENNReal.ofReal_le_ofReal h).trans (by rw [ENNReal.ofReal_one];exact le_self_add)
      · have h1:1≤U x:=(lt_of_not_ge h).le
        have H:U x≤(U x)^p:=by
          conv_lhs=>rw [←Real.rpow_one (U x)]
          exact Real.rpow_le_rpow_of_exponent_le h1 hp.le
        exact (ENNReal.ofReal_le_ofReal H).trans (le_add_of_nonneg_left (zero_le _))
    _=μ univ+(∫⁻x,ENNReal.ofReal ((U x)^p) ∂μ):=by
      rw [lintegral_add_left measurable_const,lintegral_const,one_mul]
    _<⊤:=ENNReal.add_lt_top.mpr ⟨by rw [Measure.restrict_apply_univ];exact hK.measure_lt_top,HM⟩

end
end R17
