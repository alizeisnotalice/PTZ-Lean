import Caloric.ActualStaticLabelDominance
import Caloric.ActualReleaseError

/-! The literal short-age bound: for each endpoint the actual labelled
release density is bounded a.e. by the Gaussian maximum times the true
sum of the two half-line return densities, hence 1/(π√h√r). The
singular bound is then integrated over actual release residual h. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real intervalIntegral
set_option maxHeartbeats 600000

lemma rayDensity_spatial_half_integral {r:ℝ} (hr:0<r) :
    (∫⁻ z in Ioi (0:ℝ),ENNReal.ofReal (rayDensity z r))=ENNReal.ofReal (1/(√π*√r)) := by
  let f (z:ℝ) := z*exp (-(1/(4*r))*z^2)
  have hp : 0<1/(4*r) := by positivity
  have hfEq : (∫ z in Ioi (0:ℝ),f z)=1/(2*(1/(4*r))) := positive_gaussian_first_moment hp
  have hf : IntegrableOn f (Ioi (0:ℝ)) := by
    by_contra h
    rw [integral_undef h] at hfEq
    have hh:0<1/(2*(1/(4*r))) := by positivity
    linarith
  let C := (√(4*π*r^3))⁻¹
  have hC:0<C := by unfold C;positivity
  have he (z:ℝ) : rayDensity z r=C*f z := by
    unfold rayDensity C f
    rw [if_pos hr]
    ring_nf
  have hI : IntegrableOn (fun z=>rayDensity z r) (Ioi (0:ℝ)) := by
    simp_rw [he]
    exact hf.const_mul C
  rw [←ofReal_integral_eq_lintegral_ofReal hI (by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact rayDensity_nonneg_at hz.le),setIntegral_congr_fun measurableSet_Ioi (fun z _=>he z),MeasureTheory.integral_const_mul,hfEq]
  congr 1
  have hRoot : √(4*π*r^3)=2*√π*(√r)^3 := by
    have hSq : (2*√π*(√r)^3)^2=4*π*r^3 := by
      calc
        _=4*(√π)^2*((√r)^2)^3 := by ring
        _=_ := by rw [sq_sqrt pi_pos.le,sq_sqrt hr.le]
    rw [←hSq,sqrt_sq (by positivity)]
  unfold C
  rw [hRoot]
  field_simp [ne_of_gt (sqrt_pos.2 pi_pos),ne_of_gt (sqrt_pos.2 hr),hr.ne']
  nlinarith [sq_sqrt hr.le]

lemma rayDensity_spatial_absolute_integral {r:ℝ} (hr:0<r) (y:ℝ) :
    (∫⁻ z,ENNReal.ofReal (rayDensity |z-y| r))=ENNReal.ofReal (2/(√π*√r)) := by
  let F (z:ℝ) := ENNReal.ofReal (rayDensity |z-y| r)
  let G (z:ℝ) := ENNReal.ofReal (rayDensity |z| r)
  have hF:Measurable F := joint_rayDensity_measurable.comp
    ((continuous_abs.measurable.comp (measurable_id.sub_const y)).prodMk measurable_const)
  have hP := measurePreserving_add_left (volume:Measure ℝ) y
  change (∫⁻z,F z)=_
  rw [←hP.map_eq,lintegral_map hF hP.measurable]
  have he (z:ℝ) : F (y+z)=G z := by unfold F G;rw [show y+z-y=z by ring]
  simp_rw [he]
  have hN : (∫⁻ z in Iio (0:ℝ),G z)=∫⁻ z in Ioi (0:ℝ),G z := by
    have hNeg := Measure.measurePreserving_neg (volume:Measure ℝ)
    have hpre : (fun z:ℝ=>-z) ⁻¹' Iio 0=Ioi 0 := by ext z;simp
    have hM:Measurable G := by
      unfold G
      exact joint_rayDensity_measurable.comp (continuous_abs.measurable.prodMk measurable_const)
    have hMap:(∫⁻z in Iio (0:ℝ),G z∂Measure.map (fun z:ℝ=>-z) volume)=
        ∫⁻z in Ioi (0:ℝ),G (-z) := by
      rw [Measure.restrict_map hNeg.measurable measurableSet_Iio,hpre,lintegral_map hM hNeg.measurable]
    rw [hNeg.map_eq] at hMap
    have hEven(z:ℝ):G (-z)=G z:=by simp [G]
    simpa only [hEven] using hMap
  have hS : (Ioi (0:ℝ)∪Iio 0)=ᵐ[(volume:Measure ℝ)]univ := by
    have hn:∀ᵐz∂(volume:Measure ℝ),z≠0:=ae_iff.mpr (by simp)
    filter_upwards [hn] with z hz
    simp only [mem_union,mem_Ioi,mem_Iio,mem_univ,iff_true]
    exact lt_or_gt_of_ne hz.symm
  have hU : (∫⁻z,G z)=∫⁻z in Ioi (0:ℝ)∪Iio 0,G z := by
    rw [Measure.restrict_congr_set hS,Measure.restrict_univ]
  rw [hU,lintegral_union measurableSet_Iio (Set.disjoint_left.2 (fun z hz hz'=>lt_asymm hz hz')),hN]
  have hHalf : (∫⁻ z in Ioi (0:ℝ),G z)=ENNReal.ofReal (1/(√π*√r)) := by
    unfold G
    rw [setLIntegral_congr_fun measurableSet_Ioi (fun z hz=>by rw [abs_of_pos hz]),rayDensity_spatial_half_integral hr]
  rw [hHalf,←ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1;ring

def freeReleaseEnvelope (h r:ℝ) : ℝ≥0∞ :=
  if 0<h∧0<r then ENNReal.ofReal (1/(π*√h*√r)) else 0

lemma freeReleaseEnvelope_measurable : Measurable (fun p:ℝ×ℝ=>freeReleaseEnvelope p.1 p.2) := by
  unfold freeReleaseEnvelope
  have hS:MeasurableSet {p:ℝ×ℝ|0<p.1∧0<p.2}:=by
    change MeasurableSet ({p:ℝ×ℝ|0<p.1}∩{p:ℝ×ℝ|0<p.2})
    exact (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const measurable_snd)
  exact Measurable.ite hS (ENNReal.measurable_ofReal.comp (by fun_prop)) measurable_const

lemma free_release_density_integral_bound {h:ℝ≥0} (hh:0<h) {r:ℝ} (hr:0<r) (x y:ℝ) :
    (∫⁻z,releasePDF x h z*ENNReal.ofReal (rayDensity |z-y| r))≤freeReleaseEnvelope (h:ℝ) r := by
  have hhR:0<(h:ℝ):=hh
  unfold releasePDF freeReleaseEnvelope
  rw [if_pos ⟨hhR,hr⟩]
  calc
    _≤∫⁻z,ENNReal.ofReal ((√(4*π*(h:ℝ)))⁻¹)*ENNReal.ofReal (rayDensity |z-y| r) := by
      apply lintegral_mono
      intro z
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (releaseGaussian_uniform_bound hh (z-x))) _
    _=_ := by
      have hMeas:Measurable (fun z:ℝ=>ENNReal.ofReal (rayDensity |z-y| r)):=
        joint_rayDensity_measurable.comp ((continuous_abs.measurable.comp (measurable_id.sub_const y)).prodMk measurable_const)
      rw [lintegral_const_mul _ hMeas,rayDensity_spatial_absolute_integral hr y,←ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [sqrt_mul (by positivity : (0:ℝ)≤4*π),sqrt_mul (by norm_num : (0:ℝ)≤4) π]
      norm_num
      field_simp [ne_of_gt (sqrt_pos.2 pi_pos),ne_of_gt (sqrt_pos.2 hhR),ne_of_gt (sqrt_pos.2 hr),pi_pos.ne']
      nlinarith [sq_sqrt pi_pos.le]

/-- Measurable joint Fubini domination for actual placement mixtures.
Large time-law definitions are kept outside the generic receiver. -/
theorem actual_joint_release_lintegral_domination (F G:ℝ×ℝ→ℝ≥0∞)
    (hF:Measurable F)(hG:Measurable G)(hDom:∀z:ℝ,∀ᵐr∂volume,F (z,r)≤G (z,r))
    (w:ℝ→ℝ≥0∞):
    ∀ᵐr∂volume,(∫⁻z,w z*F (z,r))≤∫⁻z,w z*G (z,r) := by
  have hM:MeasurableSet {p:ℝ×ℝ|F p≤G p}:=measurableSet_le hF hG
  have hAE:∀ᵐr∂volume,∀ᵐz∂volume,F (z,r)≤G (z,r):=(Measure.ae_ae_comm hM).mp (ae_of_all _ hDom)
  filter_upwards [hAE] with r hr
  exact lintegral_mono_ae (hr.mono (fun z h=>mul_le_mul_right h _))

theorem actual_release_right_small_age {a b:ℝ} (hab:a<b) (x:ℝ) {h:ℝ≥0} (hh:0<h) :
    ∀ᵐ r ∂volume,0<r → releaseRightDensityLeb a b x h r≤freeReleaseEnvelope (h:ℝ) r := by
  let Q:ℝ×ℝ→SpaceTime 1×ℝ:=fun p=>(lineSpaceTime p.1,p.2)
  have hQ:Measurable Q:=(lineSpaceTime_measurable.comp measurable_fst).prodMk measurable_snd
  let R:ℝ×ℝ→ℝ×ℝ:=fun p=>(|p.1-b|,p.2)
  have hR:Measurable R:=(continuous_abs.measurable.comp (measurable_fst.sub_const b)).prodMk measurable_snd
  let F:ℝ×ℝ→ℝ≥0∞:=(fun p:SpaceTime 1×ℝ=>staticPairRightDensity a b p.1 p.2)∘Q
  let G:ℝ×ℝ→ℝ≥0∞:=(fun p:ℝ×ℝ=>ENNReal.ofReal (rayDensity p.1 p.2))∘R
  have hF:Measurable F:=(staticPairRightDensity_measurable a b).comp hQ
  have hG:Measurable G:=joint_rayDensity_measurable.comp hR
  have hDom:∀z:ℝ,∀ᵐr∂volume,F (z,r)≤G (z,r):=by
    intro z
    exact actual_staticRight_density_le_ray hab z
  filter_upwards [actual_joint_release_lintegral_domination F G hF hG hDom (releasePDF x h)] with r hr
  intro hpos
  unfold releaseRightDensityLeb
  exact hr.trans (free_release_density_integral_bound hh hpos x b)

theorem actual_release_left_small_age {a b:ℝ} (hab:a<b) (x:ℝ) {h:ℝ≥0} (hh:0<h) :
    ∀ᵐ r ∂volume,0<r → releaseLeftDensityLeb a b x h r≤freeReleaseEnvelope (h:ℝ) r := by
  let Q:ℝ×ℝ→SpaceTime 1×ℝ:=fun p=>(lineSpaceTime p.1,p.2)
  have hQ:Measurable Q:=(lineSpaceTime_measurable.comp measurable_fst).prodMk measurable_snd
  let R:ℝ×ℝ→ℝ×ℝ:=fun p=>(|p.1-a|,p.2)
  have hR:Measurable R:=(continuous_abs.measurable.comp (measurable_fst.sub_const a)).prodMk measurable_snd
  let F:ℝ×ℝ→ℝ≥0∞:=(fun p:SpaceTime 1×ℝ=>staticPairLeftDensity a b p.1 p.2)∘Q
  let G:ℝ×ℝ→ℝ≥0∞:=(fun p:ℝ×ℝ=>ENNReal.ofReal (rayDensity p.1 p.2))∘R
  have hF:Measurable F:=(staticPairLeftDensity_measurable a b).comp hQ
  have hG:Measurable G:=joint_rayDensity_measurable.comp hR
  have hDom:∀z:ℝ,∀ᵐr∂volume,F (z,r)≤G (z,r):=by
    intro z
    exact actual_staticLeft_density_le_ray hab z
  filter_upwards [actual_joint_release_lintegral_domination F G hF hG hDom (releasePDF x h)] with r hr
  intro hpos
  unfold releaseLeftDensityLeb
  exact hr.trans (free_release_density_integral_bound hh hpos x a)

end Caloric.Actual
