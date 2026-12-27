import Caloric.ActualDisplacedFirstMoment
import Caloric.ActualExteriorJitter

/-! Actual displaced exterior flux and the source far-age comparison.
The Gaussian difference estimate uses the true first moment loss d/2.
The next receiver applies these actual integrated exterior bounds to
each source window, preserving its physical gap and bounded weights. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real intervalIntegral Finset

lemma rayDensity_linear_upper {r z:ℝ} (hr:0<r) (hz:0≤z) :
    rayDensity z r≤z/(2*√π*r^(3/2:ℝ)) := by
  have hSqrt:√(r^3)=r^(3/2:ℝ):=by
    rw [sqrt_eq_rpow,←rpow_natCast,←rpow_mul hr.le]
    norm_num
  have hR : √(4*π*r^3)=2*√π*r^(3/2:ℝ) := by
    rw [sqrt_mul (by positivity :0≤4*π),sqrt_mul (by norm_num :0≤(4:ℝ)) π,hSqrt]
    norm_num
  unfold rayDensity
  rw [if_pos hr,hR]
  exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg z)) (by positivity)))

theorem actual_exterior_displacement_pointwise {h:ℝ≥0} (hh:0<h) {r d:ℝ} (hr:0<r) (hd:0≤d) :
    exteriorReleaseFlux (h:ℝ) r 0-exteriorReleaseFlux (h:ℝ) r d≤
      ENNReal.ofReal (d/(4*√π*r^(3/2:ℝ))) := by
  let g := releaseGaussian (h:ℝ)
  let μ := volume.restrict (Ioi (0:ℝ))
  let P (z:ℝ) := ENNReal.ofReal (g z)*ENNReal.ofReal (rayDensity z r)
  let Q (z:ℝ) := ENNReal.ofReal (g (z+d))*ENNReal.ofReal (rayDensity z r)
  have hQ:Measurable Q := by
    have hG : Measurable (fun z:ℝ=>releaseGaussian (h:ℝ) (z+d)) := by unfold releaseGaussian;fun_prop
    exact (ENNReal.measurable_ofReal.comp hG).mul
      (joint_rayDensity_measurable.comp (measurable_id.prodMk measurable_const))
  have hLe : Q≤ᵐ[μ] P := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (releaseGaussian_displace_mono hh hz.le hd)) _
  have hFin : (∫⁻z,Q z ∂μ)≠⊤ := by
    change exteriorReleaseFlux (h:ℝ) r d≠⊤
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (exteriorReleaseFlux_bound hh hr hd)
  unfold exteriorReleaseFlux
  simp only [add_zero]
  change (∫⁻z,P z ∂μ)-(∫⁻z,Q z ∂μ)≤_
  rw [←lintegral_sub hQ hFin hLe]
  have hD (z:ℝ) (hz:0<z) : P z-Q z=ENNReal.ofReal ((g z-g (z+d))*rayDensity z r) := by
    unfold P Q
    have hG := releaseGaussian_displace_mono hh hz.le hd
    have hp := rayDensity_nonneg_at hz.le (r:=r)
    rw [←ENNReal.ofReal_mul (releaseGaussian_nonneg _ _),←ENNReal.ofReal_mul (releaseGaussian_nonneg _ _),
      ←ENNReal.ofReal_sub _ (mul_nonneg (releaseGaussian_nonneg _ _) hp),←sub_mul]
  have hEq : (∫⁻z,P z-Q z∂μ)=(∫⁻z in Ioi (0:ℝ),ENNReal.ofReal ((g z-g (z+d))*rayDensity z r)) :=
    setLIntegral_congr_fun measurableSet_Ioi (fun z hz=>hD z (show 0<z from hz))
  rw [hEq]
  let C := 1/(2*√π*r^(3/2:ℝ))
  have hC:0<C := by unfold C;positivity
  let F (z:ℝ) := C*(z*(g z-g (z+d)))
  have hI : IntegrableOn F (Ioi (0:ℝ)) := by
    have hi := (actual_releaseGaussian_positive_moment_integrable hh).sub (actual_displaced_moment_integrable hh hd)
    have hEqF : F=(fun z:ℝ=>C*(z*releaseGaussian (h:ℝ) z-z*releaseGaussian (h:ℝ) (z+d))) := by
      funext z;unfold F g;ring
    rw [hEqF]
    exact hi.const_mul _
  have hNonneg : ∀ᵐ z ∂μ,0≤F z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    unfold F
    exact mul_nonneg hC.le (mul_nonneg hz.le (sub_nonneg.2 (releaseGaussian_displace_mono hh hz.le hd)))
  calc
    _≤∫⁻ z in Ioi (0:ℝ),ENNReal.ofReal (F z) := by
      apply setLIntegral_mono' measurableSet_Ioi
      intro z hz
      apply ENNReal.ofReal_le_ofReal
      have hp:=sub_nonneg.2 (releaseGaussian_displace_mono hh hz.le hd)
      have hU:=mul_le_mul_of_nonneg_left (rayDensity_linear_upper hr hz.le) hp
      apply hU.trans_eq
      change (g z-g (z+d))*(z/(2*√π*r^(3/2:ℝ)))=F z
      unfold F C
      ring
    _≤_ := by
      rw [←ofReal_integral_eq_lintegral_ofReal hI hNonneg]
      unfold F
      rw [MeasureTheory.integral_const_mul]
      apply ENNReal.ofReal_le_ofReal
      apply (mul_le_mul_of_nonneg_left (actual_displaced_gaussian_moment_bound hh hd) hC.le).trans_eq
      unfold C;ring

def displacedExteriorJ (d r:ℝ) : ℝ≥0∞ := ∫⁻h in Ioo (0:ℝ) 1,exteriorReleaseFlux h r d

lemma adjacentExteriorJ_eq {r:ℝ} (hr:0<r) : displacedExteriorJ 0 r=ENNReal.ofReal (exteriorJ r) := by
  unfold displacedExteriorJ
  have hE (h:ℝ) (hh:h∈Ioo (0:ℝ) 1) : exteriorReleaseFlux h r 0=ENNReal.ofReal (exteriorB h r) := by
    have h0:=Real.toNNReal_pos.2 hh.1
    have he := exteriorReleaseFlux_adjacent h0 hr
    rw [Real.coe_toNNReal _ hh.1.le] at he
    exact he
  rw [setLIntegral_congr_fun measurableSet_Ioo hE]
  have hI : IntegrableOn (fun h=>exteriorB h r) (Ioo 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp (exteriorB_integrable_unit hr)
  rw [←ofReal_integral_eq_lintegral_ofReal hI (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with h hh;have h0:0≤h:=hh.1.le;unfold exteriorB;positivity),
    setIntegral_congr_set (Ioo_ae_eq_Ioc : (Ioo (0:ℝ) 1:Set ℝ)=ᵐ[volume] Ioc 0 1),←intervalIntegral.integral_of_le (by norm_num),exteriorB_integral_eq_J hr]

lemma displacedExteriorJ_le {r d:ℝ} (hr:0<r) (hd:0≤d) :
    displacedExteriorJ d r≤displacedExteriorJ 0 r := by
  unfold displacedExteriorJ
  apply setLIntegral_mono' measurableSet_Ioo
  intro h hh
  have he := exteriorReleaseFlux_displaced_le (Real.toNNReal_pos.2 hh.1) hd r
  rw [Real.coe_toNNReal _ hh.1.le] at he
  exact he

theorem actual_displacedExteriorJ_deficit {r d:ℝ} (hr:0<r) (hd:0≤d) :
    displacedExteriorJ 0 r-displacedExteriorJ d r≤ENNReal.ofReal (d/(4*√π*r^(3/2:ℝ))) := by
  have hfin : displacedExteriorJ d r≠⊤ := ne_top_of_le_ne_top (by rw [adjacentExteriorJ_eq hr];exact ENNReal.ofReal_ne_top) (displacedExteriorJ_le hr hd)
  unfold displacedExteriorJ at *
  rw [←lintegral_sub _ hfin (by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with h hh
    have he:=exteriorReleaseFlux_displaced_le (Real.toNNReal_pos.2 hh.1) hd r
    simpa [Real.coe_toNNReal _ hh.1.le] using he)]
  · calc
      _≤∫⁻ h in Ioo (0:ℝ) 1,ENNReal.ofReal (d/(4*√π*r^(3/2:ℝ))) := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro h hh
        have he:=actual_exterior_displacement_pointwise (Real.toNNReal_pos.2 hh.1) hr hd
        simpa [Real.coe_toNNReal _ hh.1.le] using he
      _=_ := by rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioo];norm_num
  · -- joint measurability in h at fixed physical displacement
    let F (p:ℝ×ℝ) := ENNReal.ofReal (releaseGaussian p.1 (p.2+d))*ENNReal.ofReal (rayDensity p.2 r)
    have hF : Measurable F := by
      unfold F
      exact (ENNReal.measurable_ofReal.comp (by unfold releaseGaussian;fun_prop)).mul
        (joint_rayDensity_measurable.comp (measurable_snd.prodMk measurable_const))
    exact hF.lintegral_prod_right'

lemma exteriorJ_far_lower {r:ℝ} (hr:25≤r) : pairPower r/(6*π)≤exteriorJ r := by
  have hh:0<r := by linarith
  have he : ∀h∈Icc (0:ℝ) 1,√h/(4*π*r^(3/2:ℝ))≤exteriorB h r := by
    intro h hH
    have hh0:0≤h:=hH.1
    have hh1:h≤1:=hH.2
    unfold exteriorB
    have hrpow : r^(3/2:ℝ)=r*√r := by
      rw [show (3/2:ℝ)=1+1/2 by ring,rpow_add hh,rpow_one,←sqrt_eq_rpow]
    rw [hrpow]
    apply div_le_div_of_nonneg_left (sqrt_nonneg h) (by positivity)
    nlinarith [mul_nonneg (show 0≤r-h by linarith) (show 0≤π*√r by positivity)]
  have hI : IntervalIntegrable (fun h:ℝ=>√h/(4*π*r^(3/2:ℝ))) volume 0 1 :=
    (continuous_sqrt.div_const _).intervalIntegrable _ _
  have h:=intervalIntegral.integral_mono_on (by norm_num) hI (exteriorB_integrable_unit hh) he
  rw [intervalIntegral.integral_div,sqrt_integral_unit,exteriorB_integral_eq_J hh] at h
  apply le_trans _ h
  rw [pairPower_rpow hh,show (-3/2:ℝ)= -(3/2) by ring,Real.rpow_neg hh.le]
  ring_nf
  exact le_rfl

/-- Literal far-age comparison after integrating over release residuals,
regardless of which endpoint supplies the release. -/
theorem actual_displacedExteriorJ_far_lower {r:ℝ} (hr:25≤r) :
    ENNReal.ofReal ((1-3*pairWidth)*exteriorJ r)≤displacedExteriorJ pairWidth r := by
  have hh:0<r := by linarith
  have hW:0<pairWidth := by norm_num [pairWidth]
  have hJ:=exteriorJ_pos hh
  have hd:=actual_displacedExteriorJ_deficit hh hW.le
  rw [adjacentExteriorJ_eq hh] at hd
  have hL:=exteriorJ_far_lower hr
  have hp:0<π := pi_pos
  have hs:√π≤2 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num;exact Real.pi_lt_four.le)
  have hD : pairWidth/(4*√π*r^(3/2:ℝ))≤3*pairWidth*exteriorJ r := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hL (by positivity :0≤3*pairWidth))
    rw [pairPower_rpow hh,show (-3/2:ℝ)= -(3/2) by ring,Real.rpow_neg hh.le]
    have hs0:0<√π:=sqrt_pos.2 hp
    have hBase:(1:ℝ)/(4*√π)≤1/(2*π) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      nlinarith [sq_sqrt hp.le,mul_le_mul_of_nonneg_right hs hs0.le]
    have hMul:=mul_le_mul_of_nonneg_right hBase (show 0≤pairWidth*(r^(3/2:ℝ))⁻¹ by positivity)
    convert hMul using 1 <;> ring
  have hU := hd.trans (ENNReal.ofReal_le_ofReal hD)
  rw [tsub_le_iff_right] at hU
  have hNonneg:0≤(1-3*pairWidth)*exteriorJ r := by unfold pairWidth;positivity
  have he : ENNReal.ofReal (exteriorJ r)=ENNReal.ofReal (3*pairWidth*exteriorJ r)+
      ENNReal.ofReal ((1-3*pairWidth)*exteriorJ r) := by
    rw [←ENNReal.ofReal_add (by positivity) hNonneg];congr 1;ring
  rw [he] at hU
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hU

end Caloric.Actual
