import AcuteSets.HeatUpperLiteral
import AcuteSets.ThresholdAlgebra

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric
open scoped ENNReal

def betaZ (f : ℝ) := (L1 f)^2/(6*(1+f+1/2000)^2)
def betaV (f : ℝ) := max (L2 f) 0/(2403/100)
def apertureBeta (f : ℝ) := max (2*betaZ f/(4+betaZ f)) (betaV f/2+3*(betaV f)^2/8)

theorem betaZ_nonneg (f : ℝ) : 0≤betaZ f := by unfold betaZ; positivity
theorem betaV_nonneg (f : ℝ) : 0≤betaV f := by unfold betaV; positivity
theorem apertureBeta_nonneg (f : ℝ) : 0≤apertureBeta f := by have hz := betaZ_nonneg f; have hv := betaV_nonneg f; unfold apertureBeta; positivity

theorem laplaceQuantileSq_mono {x y : ℝ} (hx : x∈Ioo 0 1) (hy : y∈Ioo 0 1) (hxy : x≤y) :
    laplaceQuantileSq x≤laplaceQuantileSq y := by
  have hlog := Real.log_le_log (sub_pos.mpr hy.2) (sub_le_sub_left hxy 1)
  have hlogx := Real.log_neg (sub_pos.mpr hx.2) (by linarith [hx.1])
  have h := pow_le_pow_left₀ (neg_nonneg.mpr hlogx.le) (neg_le_neg hlog) 2
  unfold laplaceQuantileSq
  simpa only [neg_sq] using div_le_div_of_nonneg_right h (by norm_num : (0:ℝ)≤2)

theorem laplaceQuantileSq_interval_integrable {a b : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    IntervalIntegrable laplaceQuantileSq volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab,integrableOn_Ioc_iff_integrableOn_Ioo]
  exact laplaceQuantileSq_integrable.mono_set (Ioo_subset_Ioo ha hb)

theorem L2_pos_mono {f g : ℝ} (hf : 1/2≤f) (hfg : f≤g) (hg : g≤1) :
    max (L2 f) 0≤max (L2 g) 0 := by
  by_cases hfpos : 0<L2 f
  · rcases eq_or_lt_of_le hfg with he|hlt
    · rw [he]
    have hf0 : 0≤f := by linarith
    have hf1 : f<1 := hlt.trans_le hg
    have hprefix : (∫ u in Ioo 0 f,laplaceQuantileSq u)≤f*laplaceQuantileSq f := by
      have hi := laplaceQuantileSq_integrable.mono_set (Ioo_subset_Ioo (le_refl 0) hf1.le)
      have h := setIntegral_mono_on hi (integrableOn_const (measure_ne_top_of_subset (Ioo_subset_Icc_self) isCompact_Icc.measure_ne_top)) measurableSet_Ioo
        (fun u hu=>laplaceQuantileSq_mono ⟨hu.1,hu.2.trans hf1⟩ ⟨by linarith,hf1⟩ hu.2.le)
      rw [setIntegral_const,smul_eq_mul,measureReal_def,Real.volume_Ioo,ENNReal.toReal_ofReal (by linarith : 0≤f-0),sub_zero] at h
      exact h
    have hfl : 1/4<laplaceQuantileSq f := by
      unfold L2 at hfpos
      by_contra! h
      have hh := mul_le_mul_of_nonneg_left h hf0
      linarith
    have htail : (g-f)*laplaceQuantileSq f≤∫ u in Ioo f g,laplaceQuantileSq u := by
      have hi := laplaceQuantileSq_integrable.mono_set (Ioo_subset_Ioo hf0 hg)
      have h := setIntegral_mono_on (integrableOn_const (measure_ne_top_of_subset (Ioo_subset_Icc_self) isCompact_Icc.measure_ne_top)) hi measurableSet_Ioo
        (fun u hu=>laplaceQuantileSq_mono ⟨by linarith,hf1⟩ ⟨(by linarith [hu.1] : 0<u),hu.2.trans_le hg⟩ hu.1.le)
      rw [setIntegral_const,smul_eq_mul,measureReal_def,Real.volume_Ioo,ENNReal.toReal_ofReal (sub_nonneg.mpr hfg)] at h
      exact h
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (laplaceQuantileSq_interval_integrable le_rfl hf0 hf1.le)
      (laplaceQuantileSq_interval_integrable hf0 hfg hg)
    rw [intervalIntegral.integral_of_le hf0,intervalIntegral.integral_of_le hfg,intervalIntegral.integral_of_le (hf0.trans hfg),
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at hsplit
    have hmul := mul_le_mul_of_nonneg_left hfl.le (sub_nonneg.mpr hfg)
    have hh : L2 f≤L2 g := by unfold L2; linarith
    rw [max_eq_left hfpos.le,max_eq_left (hfpos.le.trans hh)]
    exact hh
  · rw [max_eq_right (le_of_not_gt hfpos)]
    exact le_max_right _ _

theorem L2_one : L2 1=3 := by rw [L2,laplaceQuantileSq_integral];norm_num

theorem L2_pos_upper {f : ℝ} (hf : 1/2≤f) (hf1 : f≤1) : max (L2 f) 0≤3 := by
  have h := L2_pos_mono hf hf1 le_rfl
  rw [L2_one,max_eq_left (by norm_num : (0:ℝ)≤3)] at h
  exact h

theorem affine_ratio_mono {a b f g : ℝ} (ha : 0≤a*(1+1/2000)+b) (hf : 1/2≤f) (hfg : f≤g) :
    (a*f-b)/(1+f+1/2000)≤(a*g-b)/(1+g+1/2000) := by
  have h1 : 0<1+f+1/2000 := by linarith
  have h2 : 0<1+g+1/2000 := by linarith
  apply (div_le_div_iff₀ h1 h2).mpr
  have h := mul_nonneg ha (sub_nonneg.mpr hfg)
  nlinarith

theorem L1_ratio_mono {f g : ℝ} (hf : 1/2≤f) (hfg : f≤g) :
    L1 f/(1+f+1/2000)≤L1 g/(1+g+1/2000) := by
  have h1 : 0<1+f+1/2000 := by linarith
  have h2 : 0<1+g+1/2000 := by linarith
  unfold L1
  rw [←max_div_div_right h1.le,←max_div_div_right h1.le,←max_div_div_right h2.le,←max_div_div_right h2.le]
  apply max_le_max _ _
  · apply max_le_max _ _
    · simpa only [one_mul] using affine_ratio_mono (a:=1) (b:=1/2) (by norm_num) hf hfg
    · convert affine_ratio_mono (a:=6/5) (b:=611/1000) (by norm_num) hf hfg using 1 <;> ring
  · convert affine_ratio_mono (a:=7/5) (b:=373/500) (by norm_num) hf hfg using 1 <;> ring

theorem L1_nonneg {f : ℝ} (hf : 1/2≤f) : 0≤L1 f := by
  unfold L1
  exact (sub_nonneg.mpr hf).trans ((le_max_left _ _).trans (le_max_left _ _))

theorem betaZ_mono {f g : ℝ} (hf : 1/2≤f) (hfg : f≤g) : betaZ f≤betaZ g := by
  have h := pow_le_pow_left₀ (div_nonneg (L1_nonneg hf) (by linarith)) (L1_ratio_mono hf hfg) 2
  have he (x : ℝ) : betaZ x=(L1 x/(1+x+1/2000))^2/6 := by
    unfold betaZ
    rw [div_pow,div_div,mul_comm ((1+x+1/2000)^2) 6]
  rw [he,he]
  exact div_le_div_of_nonneg_right h (by norm_num : (0:ℝ)≤6)

theorem betaV_mono {f g : ℝ} (hf : 1/2≤f) (hfg : f≤g) (hg : g≤1) : betaV f≤betaV g :=
  div_le_div_of_nonneg_right (L2_pos_mono hf hfg hg) (by norm_num)

theorem betaV_upper {f : ℝ} (hf : 1/2≤f) (hf1 : f≤1) : betaV f≤3/(2403/100) :=
  div_le_div_of_nonneg_right (L2_pos_upper hf hf1) (by norm_num)

theorem apertureBeta_mono {f g : ℝ} (hf : 1/2≤f) (hfg : f≤g) (hg : g≤1) :
    apertureBeta f≤apertureBeta g := by
  have hz := betaZ_mono hf hfg
  have hv := betaV_mono hf hfg hg
  unfold apertureBeta
  apply max_le_max
  · apply (div_le_div_iff₀ (by have h := betaZ_nonneg f; positivity) (by have h := betaZ_nonneg g; positivity)).mpr
    nlinarith
  · have hsq := pow_le_pow_left₀ (betaV_nonneg f) hv 2
    linarith

end AcuteSets
