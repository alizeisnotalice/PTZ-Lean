import Directional.ActualLineMonotone
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.SchwartzSpace
import Mathlib.Analysis.Convex.Integral
namespace Directional
open Set Filter Metric MeasureTheory ContinuousLinearMap
open scoped ENNReal NNReal BigOperators Topology InnerProductSpace Convolution ContDiff SchwartzMap
noncomputable section
set_option maxHeartbeats 2100000
variable {d:ℕ}

def realCompactSchwartz (g:EVec d→ℝ)(hc:ContDiff ℝ ∞ g)(hs:HasCompactSupport g):SchwartzMap (EVec d) ℝ where
  toFun:=g
  smooth':=hc
  decay':=by
    intro k n
    let w:EVec d→ℝ:=fun x=>‖x‖^k*‖iteratedFDeriv ℝ n g x‖
    have hW:Continuous w:=(continuous_norm.pow _).mul (hc.continuous_iteratedFDeriv (m:=n) (by exact_mod_cast (le_top:(n:ℕ∞)≤⊤))).norm
    have hC:HasCompactSupport w:=(hs.iteratedFDeriv (𝕜:=ℝ) n).norm.mul_left
    obtain ⟨C,hC⟩:=hC.exists_bound_of_continuous hW
    exact ⟨C,fun x=>by simpa only [w,Real.norm_of_nonneg (by positivity:0≤‖x‖^k*‖iteratedFDeriv ℝ n g x‖)] using hC x⟩

def positiveInputBump (d:ℕ)(n:ℕ):ContDiffBump (0:EVec d) where
  rIn:=(1/((n:ℝ)+1))/2
  rOut:=1/((n:ℝ)+1)
  rIn_pos:=by positivity
  rIn_lt_rOut:=half_lt_self (by positivity)

def positiveMollified (g:EVec d→ℝ)(n:ℕ):EVec d→ℝ:=
  (positiveInputBump d n).normed volume ⋆[lsmul ℝ ℝ,volume] g

lemma positiveMollified_locallyIntegrable (g:EVec d→ℝ)(hg:Measurable g){M:ℝ}(hM:∀ x,‖g x‖≤M):
    LocallyIntegrable g volume:=by
  rw [locallyIntegrable_iff]
  intro S hs
  exact (integrableOn_const (C:=M) hs.measure_lt_top.ne).mono' hg.aestronglyMeasurable.restrict (Eventually.of_forall hM)

lemma positiveMollified_smooth (g:EVec d→ℝ)(hLoc:LocallyIntegrable g volume)(n:ℕ):
    ContDiff ℝ ∞ (positiveMollified g n):=
  (positiveInputBump d n).hasCompactSupport_normed.contDiff_convolution_left _
    (positiveInputBump d n).contDiff_normed hLoc
lemma positiveMollified_compact (g:EVec d→ℝ)(hC:HasCompactSupport g)(n:ℕ):
    HasCompactSupport (positiveMollified g n):=
  (positiveInputBump d n).hasCompactSupport_normed.convolution _ hC

def positiveBumpMeasure (d:ℕ)(n:ℕ):Measure (EVec d):=
  volume.withDensity (fun x=>ENNReal.ofReal ((positiveInputBump d n).normed volume x))
instance positiveBumpMeasure_probability (d:ℕ)(n:ℕ):IsProbabilityMeasure (positiveBumpMeasure d n):=by
  constructor
  unfold positiveBumpMeasure
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal ((positiveInputBump d n).integrable_normed (μ:=volume))
      (Eventually.of_forall ((positiveInputBump d n).nonneg_normed (μ:=volume))),
      (positiveInputBump d n).integral_normed (μ:=volume),ENNReal.ofReal_one]

lemma positiveMollified_eq_prob (g:EVec d→ℝ)(n:ℕ)(x:EVec d):
    positiveMollified g n x=∫z,g (x-z) ∂positiveBumpMeasure d n:=by
  unfold positiveMollified positiveBumpMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    ((positiveInputBump d n).continuous_normed.measurable.ennreal_ofReal) (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal ((positiveInputBump d n).nonneg_normed (μ:=volume) _)]
  rfl

lemma positiveMollified_nonneg (g:EVec d→ℝ)(hg0:∀ x,0≤g x)(n:ℕ)(x:EVec d):
    0≤positiveMollified g n x:=by
  rw [positiveMollified_eq_prob]
  exact integral_nonneg (fun z=>hg0 (x-z))

/-- True normalized positive convolution contracts every p≥1 energy
for bounded nonnegative measurable input, with actual Jensen and Tonelli. -/
theorem positiveMollified_energy (g:EVec d→ℝ)(hg:Measurable g)(hg0:∀ x,0≤g x)
    {M:ℝ}(hM:∀ x,g x≤M)(hM0:0≤M){p:ℝ}(hp:1≤p)(n:ℕ):
    (∫⁻ x,ENNReal.ofReal (positiveMollified g n x)^p)≤∫⁻ x,ENNReal.ofReal (g x)^p:=by
  let ν:=positiveBumpMeasure d n
  letI :IsProbabilityMeasure ν:=positiveBumpMeasure_probability d n
  have Hx(x:EVec d):ENNReal.ofReal (positiveMollified g n x)^p ≤
      ∫⁻ z,ENNReal.ofReal (g (x-z))^p ∂ν:=by
    let F:EVec d→ℝ:=fun z=>g (x-z)
    have hF:Measurable F:=hg.comp (measurable_const.sub measurable_id)
    have hF0:∀ z,0≤F z:=fun z=>hg0 _
    have hFm:∀ z,F z≤M:=fun z=>hM _
    have hFi:Integrable F ν:=(integrable_const M).mono' hF.aestronglyMeasurable
      (Eventually.of_forall fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (hF0 z)];exact hFm z)
    have hFpi:Integrable (fun z=>F z^p) ν:=(integrable_const (M^p)).mono'
      (hF.pow_const p).aestronglyMeasurable
      (Eventually.of_forall fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (hF0 z) _)];exact Real.rpow_le_rpow (hF0 z) (hFm z) (by linarith))
    have hJ:((∫ z,F z ∂ν)^p)≤∫ z,F z^p ∂ν:=
      (convexOn_rpow hp).map_integral_le (Real.continuous_rpow_const (by linarith)).continuousOn isClosed_Ici
      (Eventually.of_forall hF0) hFi hFpi
    rw [positiveMollified_eq_prob,ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hF0) (by linarith)]
    apply (ENNReal.ofReal_le_ofReal hJ).trans_eq
    rw [ofReal_integral_eq_lintegral_ofReal hFpi (Eventually.of_forall (fun z=>Real.rpow_nonneg (hF0 z) _))]
    apply lintegral_congr
    intro z
    exact (ENNReal.ofReal_rpow_of_nonneg (hg0 (x-z)) (by linarith :0≤p)).symm
  have hA:(∫⁻ x,ENNReal.ofReal (positiveMollified g n x)^p)≤∫⁻ x,∫⁻ z,ENNReal.ofReal (g (x-z))^p ∂ν:=
    lintegral_mono Hx
  let J:EVec d×EVec d→ℝ≥0∞:=fun z=>ENNReal.ofReal (g (z.1-z.2))^p
  have hJ:Measurable J:=ENNReal.continuous_rpow_const.measurable.comp (hg.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal
  change (∫⁻ x,ENNReal.ofReal (positiveMollified g n x)^p)≤∫⁻ x,∫⁻ z,J (x,z) ∂ν at hA
  rw [←lintegral_prod _ hJ.aemeasurable,lintegral_prod_symm' _ hJ] at hA
  have hT:∀ z,(∫⁻ x,J (x,z))=(∫⁻ x,ENNReal.ofReal (g x)^p):=by
    intro z
    exact (measurePreserving_add_right volume (-z)).lintegral_comp_emb
      (MeasurableEquiv.addRight (-z)).measurableEmbedding (fun x=>ENNReal.ofReal (g x)^p)
  simp_rw [hT,lintegral_const,measure_univ, mul_one] at hA
  exact hA

theorem positiveMollified_ae_tendsto (g:EVec d→ℝ)(hLoc:LocallyIntegrable g volume):
    ∀ᵐ x∂volume,Tendsto (fun n=>positiveMollified g n x) atTop (𝓝 (g x)):=by
  have hr:Tendsto (fun n=>(positiveInputBump d n).rOut) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have hr2:∀ᶠ n in (atTop:Filter ℕ),(positiveInputBump d n).rOut≤2*(positiveInputBump d n).rIn:=
    Eventually.of_forall (fun n=>by unfold positiveInputBump;dsimp;ring_nf;exact le_rfl)
  exact ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ:=volume) hr hr2 hLoc
end
end Directional
