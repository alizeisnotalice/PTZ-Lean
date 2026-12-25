import R263.ActualNormFinite
import R263.RadialRotation
namespace R263
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

def annulusProfile (d:ℕ) (p A:ℝ) (r:ℝ):ℝ :=
  (Icc (1-A) (1+A)).indicator (fun r=>r^(-(d:ℝ)/p)) r
def annulusInput (d:ℕ) (p A:ℝ) (x:Space d):ℂ := (annulusProfile d p A (radius x):ℂ)
def annulusProfileE (d:ℕ) (p A:ℝ) (r:ℝ):ℝ≥0∞:=ENNReal.ofReal (annulusProfile d p A r)

lemma annulusProfile_measurable (d:ℕ) (p A:ℝ):Measurable (annulusProfile d p A) :=
  (measurable_id.pow_const _).indicator measurableSet_Icc
lemma annulusProfile_nonneg (d:ℕ) (p A:ℝ) (hA:A<1) (r:ℝ):
    0≤annulusProfile d p A r := by
  unfold annulusProfile
  by_cases hr:r∈Icc (1-A) (1+A)
  · rw [indicator_of_mem hr]
    exact Real.rpow_nonneg (by linarith [hr.1]) _
  · simp [hr]
lemma annulusInput_measurable (d:ℕ) (p A:ℝ):Measurable (annulusInput d p A) :=
  Complex.continuous_ofReal.measurable.comp ((annulusProfile_measurable d p A).comp radius_measurable)
lemma annulusProfile_bound (d:ℕ) {p A:ℝ} (hp:0<p) (hA:A<1) (r:ℝ):
    annulusProfile d p A r≤(1-A)^(-(d:ℝ)/p) := by
  unfold annulusProfile
  have h0:0<1-A:=by linarith
  by_cases hr:r∈Icc (1-A) (1+A)
  · rw [indicator_of_mem hr]
    exact Real.rpow_le_rpow_of_exponent_nonpos h0 hr.1 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hp.le)
  · rw [indicator_of_notMem hr]
    exact Real.rpow_nonneg h0.le _

lemma annulusInput_enorm (d:ℕ) (p A:ℝ) (hA:A<1) (x:Space d):
    ‖annulusInput d p A x‖ₑ=annulusProfileE d p A (radius x) := by
  unfold annulusInput annulusProfileE
  rw [← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (annulusProfile_nonneg d p A hA _)]

lemma annulus_energy_exact {d:ℕ} (hd:0<d) {p A:ℝ} (hp:0<p) (hA:0<A) (hA1:A<1):
    inputEnergy p (annulusInput d p A) =
     (d:ℝ≥0∞)*ballVolume d*(∫⁻ r in Icc (1-A) (1+A),ENNReal.ofReal r⁻¹) := by
  unfold inputEnergy
  simp_rw [annulusInput_enorm d p A hA1]
  have hm:Measurable (fun r:ℝ=>annulusProfileE d p A r^p):=(annulusProfile_measurable d p A).ennreal_ofReal.pow_const _
  rw [radial_integral hd _ hm]
  congr 1
  have hpt (r:ℝ) (hr:0<r):
      ENNReal.ofReal (r^(d-1))*(annulusProfileE d p A r)^p =
      (Icc (1-A) (1+A)).indicator (fun r=>ENNReal.ofReal r⁻¹) r := by
    by_cases hrI:r∈Icc (1-A) (1+A)
    · unfold annulusProfileE annulusProfile
      rw [indicator_of_mem hrI,indicator_of_mem hrI,ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr _),
        ← Real.rpow_mul hr.le,show -(d:ℝ)/p*p=-(d:ℝ) by field_simp,
        ← ENNReal.ofReal_mul (pow_nonneg hr.le _),
        ← Real.rpow_natCast,← Real.rpow_add hr]
      rw [Nat.cast_sub (by omega:1≤d),Nat.cast_one,show (d:ℝ)-1 + -(d:ℝ)=-(1:ℝ) by ring,Real.rpow_neg hr.le,Real.rpow_one]
    · simp [annulusProfileE,annulusProfile,hrI,ENNReal.zero_rpow_of_pos hp]
  rw [setLIntegral_congr_fun measurableSet_Ioi (Eventually.of_forall fun r hr=>hpt r hr),
    lintegral_indicator measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc]
  have he:Icc (1-A) (1+A)∩Ioi (0:ℝ)=Icc (1-A) (1+A):=inter_eq_left.mpr
    (fun x hx=>by change 0<x; linarith [hx.1])
  rw [he]

lemma annulus_energy_bounds {d:ℕ} (hd:0<d) {p A:ℝ} (hp:0<p) (hA:0<A) (hA2:A≤1/2):
    (d:ℝ≥0∞)*ballVolume d*ENNReal.ofReal A ≤ inputEnergy p (annulusInput d p A) ∧
    inputEnergy p (annulusInput d p A) ≤ (d:ℝ≥0∞)*ballVolume d*ENNReal.ofReal (4*A) := by
  have hA1:A<1:=by linarith
  rw [annulus_energy_exact hd hp hA hA1]
  have hvol:volume (Icc (1-A) (1+A))=ENNReal.ofReal (2*A):=by
    rw [Real.volume_Icc]
    congr 1;ring
  have hlo:ENNReal.ofReal A≤∫⁻ r in Icc (1-A) (1+A),ENNReal.ofReal r⁻¹ := by
    calc
      _ = ∫⁻ _ in Icc (1-A) (1+A),ENNReal.ofReal (1/2:ℝ) := by
        rw [setLIntegral_const,hvol,← ENNReal.ofReal_mul (by norm_num:0≤(1/2:ℝ))]
        congr 1;ring
      _≤_ := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
        apply ENNReal.ofReal_le_ofReal
        have hr0:0<r:=by linarith [hr.1]
        rw [← one_div,le_div_iff₀ hr0]
        linarith [hr.2]
  have hhi:(∫⁻ r in Icc (1-A) (1+A),ENNReal.ofReal r⁻¹)≤ENNReal.ofReal (4*A) := by
    calc
      _≤∫⁻ _ in Icc (1-A) (1+A),ENNReal.ofReal 2 := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
        apply ENNReal.ofReal_le_ofReal
        have hr0:0<r:=by linarith [hr.1]
        rw [← one_div,div_le_iff₀ hr0]
        linarith [hr.1]
      _ = _ := by rw [setLIntegral_const,hvol,← ENNReal.ofReal_mul (by norm_num:0≤(2:ℝ))];congr 1;ring
  exact ⟨mul_le_mul_left' hlo _,mul_le_mul_left' hhi _⟩

lemma annulus_energy_pos_finite {d:ℕ} (hd:0<d) {p A:ℝ} (hp:0<p) (hA:0<A) (hA2:A≤1/2):
    inputEnergy p (annulusInput d p A)≠0 ∧ inputEnergy p (annulusInput d p A)≠⊤ := by
  obtain ⟨hl,hu⟩:=annulus_energy_bounds hd hp hA hA2
  refine ⟨ne_of_gt (lt_of_lt_of_le ?_ hl),ne_top_of_le_ne_top ?_ hu⟩
  · exact ENNReal.mul_pos (ENNReal.mul_pos (by positivity) (ballVolume_pos hd).ne').ne'
      (ENNReal.ofReal_pos.mpr hA).ne'
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ballVolume_ne_top _)) ENNReal.ofReal_ne_top

lemma annulusInput_memLp {d:ℕ} (hd:0<d) {p A:ℝ} (hp:0<p) (hA:0<A) (hA2:A≤1/2):
    MemLp (annulusInput d p A) (ENNReal.ofReal p) volume := by
  refine ⟨(annulusInput_measurable d p A).aestronglyMeasurable,?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm (by simp [hp]) ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hp.le]
  exact (ENNReal.rpow_ne_top_of_nonneg (by positivity) (annulus_energy_pos_finite hd hp hA hA2).2).lt_top

lemma annulus_poisson_positive {d:ℕ} {p A t:ℝ} (hp:0<p) (hA:A<1) (ht:0<t) (y:Space d):
    ‖poissonP t (annulusInput d p A) y‖ₑ =
      poissonPos t (fun z=>annulusProfileE d p A (radius z)) y := by
  let F:Space d→ℝ:=fun z=>poissonKernel d t y z*annulusProfile d p A (radius z)
  have hF0(z:Space d):0≤F z:=mul_nonneg (poissonKernel_pos ht y z).le (annulusProfile_nonneg _ _ _ hA _)
  have hFm:Measurable F:=
    (poissonKernel_measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))).mul
      ((annulusProfile_measurable _ _ _).comp radius_measurable)
  have hInt:Integrable F := by
    refine ⟨hFm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    let B:=ENNReal.ofReal ((1-A)^(-(d:ℝ)/p))
    have hB:∀z,‖F z‖ₑ≤poissonDensity t y z*B := by
      intro z
      rw [Real.enorm_of_nonneg (hF0 z)]
      unfold F poissonDensity B
      rw [ENNReal.ofReal_mul (poissonKernel_pos ht y z).le]
      exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal (annulusProfile_bound d hp hA _)) _
    refine lt_of_le_of_lt (lintegral_mono hB) ?_
    have hK:Measurable (poissonDensity t y):=
      poissonDensity_measurable.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    rw [lintegral_mul_const _ hK,poissonDensity_mass ht,one_mul]
    exact ENNReal.ofReal_lt_top
  have he:poissonP t (annulusInput d p A) y=Complex.ofReal (∫z,F z) := by
    unfold poissonP annulusInput F
    simp only [← Complex.ofReal_mul]
    exact integral_ofReal
  rw [he,← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (integral_nonneg hF0),
    ofReal_integral_eq_lintegral_ofReal hInt (Eventually.of_forall hF0)]
  unfold poissonPos
  apply lintegral_congr
  intro z
  exact ENNReal.ofReal_mul (poissonKernel_pos ht y z).le

end
end R263
