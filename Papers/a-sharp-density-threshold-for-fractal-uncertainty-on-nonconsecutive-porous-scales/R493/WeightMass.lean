import R493.SharpAnalytic
namespace R493
open MeasureTheory Set Filter Metric
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1800000

def distanceWeight {d : ℕ} (X : Set (DVec d)) (t : ℝ) (x : DVec d) : ℝ :=
  (1+Metric.infDist x X/t)⁻¹

lemma distanceWeight_pos {d : ℕ} (X : Set (DVec d)) {t : ℝ} (ht : 0 < t) (x : DVec d) :
    0 < distanceWeight X t x := by
  unfold distanceWeight
  have hh : 0 ≤ Metric.infDist x X/t := div_nonneg Metric.infDist_nonneg ht.le
  positivity

lemma distanceWeight_le_one {d : ℕ} (X : Set (DVec d)) {t : ℝ} (ht : 0 < t) (x : DVec d) :
    distanceWeight X t x ≤ 1 := by
  unfold distanceWeight
  have hh : 0 ≤ Metric.infDist x X/t := div_nonneg Metric.infDist_nonneg ht.le
  exact inv_le_one_of_one_le₀ (by linarith)

lemma distanceWeight_measurable {d : ℕ} (X : Set (DVec d)) (t : ℝ) :
    Measurable (distanceWeight X t) := by
  unfold distanceWeight
  exact (measurable_const.add ((Metric.continuous_infDist_pt X).measurable.div_const t)).inv

def weightedDensity {d : ℕ} (X : Set (DVec d)) (t : ℝ) (f : ActualL2 d) (x : DVec d) : ℝ :=
  distanceWeight X t x*‖f x‖^2

def weightedMass {d : ℕ} (X : Set (DVec d)) (t : ℝ) (f : ActualL2 d) : ℝ :=
  ∫ x, weightedDensity X t f x

lemma normSq_integrable {d : ℕ} (f : ActualL2 d) :
    Integrable (fun x=>‖f x‖^2) volume := by
  have hh := (Lp.memLp f).integrable_norm_rpow (by norm_num : (2:ℝ≥0∞)≠0) (by norm_num)
  simpa using hh

lemma normSq_integral_eq {d : ℕ} (f : ActualL2 d) :
    (∫ x,‖f x‖^2)=‖f‖^2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x=>sq_nonneg ‖f x‖) (normSq_integrable f).aestronglyMeasurable]
  have he : (∫⁻ x,ENNReal.ofReal (‖f x‖^2))=∫⁻ x,‖f x‖ₑ^2 := by
    congr 1
    funext x
    rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]
  rw [he,←actualL2_norm_sq_energy f,ENNReal.toReal_ofReal (sq_nonneg _)]

lemma weightedDensity_nonneg {d : ℕ} (X : Set (DVec d)) {t : ℝ} (ht : 0 < t)
    (f : ActualL2 d) (x : DVec d) : 0 ≤ weightedDensity X t f x :=
  mul_nonneg (distanceWeight_pos X ht x).le (sq_nonneg _)

lemma weightedDensity_le_normSq {d : ℕ} (X : Set (DVec d)) {t : ℝ} (ht : 0 < t)
    (f : ActualL2 d) (x : DVec d) : weightedDensity X t f x ≤ ‖f x‖^2 := by
  unfold weightedDensity
  exact mul_le_of_le_one_left (sq_nonneg _) (distanceWeight_le_one X ht x)

lemma weightedDensity_measurable {d : ℕ} (X : Set (DVec d)) (t : ℝ) (f : ActualL2 d) :
    Measurable (weightedDensity X t f) :=
  (distanceWeight_measurable X t).mul ((Lp.stronglyMeasurable f).measurable.norm.pow_const 2)

lemma weightedDensity_integrable {d : ℕ} (X : Set (DVec d)) {t : ℝ} (ht : 0 < t) (f : ActualL2 d) :
    Integrable (weightedDensity X t f) volume := by
  apply (normSq_integrable f).mono' (weightedDensity_measurable X t f).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (weightedDensity_nonneg X ht f x)]
  exact weightedDensity_le_normSq X ht f x

lemma weightedMass_nonneg {d : ℕ} (X : Set (DVec d)) {t : ℝ} (ht : 0 < t) (f : ActualL2 d) :
    0 ≤ weightedMass X t f := integral_nonneg (weightedDensity_nonneg X ht f)

lemma weightedMass_le_normSq {d : ℕ} (X : Set (DVec d)) {t : ℝ} (ht : 0 < t) (f : ActualL2 d) :
    weightedMass X t f ≤ ‖f‖^2 := by
  unfold weightedMass
  rw [←normSq_integral_eq f]
  exact integral_mono (weightedDensity_integrable X ht f) (normSq_integrable f) (weightedDensity_le_normSq X ht f)

lemma regionNorm_sq_integral {d : ℕ} (X : Set (DVec d)) (f : ActualL2 d) :
    (regionNorm X f)^2=∫ x in X,‖f x‖^2 := by
  unfold regionNorm
  rw [Real.sq_sqrt ENNReal.toReal_nonneg]
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x=>sq_nonneg ‖f x‖)
      (normSq_integrable f).restrict.aestronglyMeasurable]
  have he : (∫⁻ x in X,ENNReal.ofReal (‖f x‖^2))=∫⁻ x in X,‖f x‖ₑ^2 := by
    congr 1
    funext x
    rw [ENNReal.ofReal_pow (norm_nonneg _),ofReal_norm_eq_enorm]
  rw [he]
  rfl

lemma regionNorm_sq_le_weightedMass {d : ℕ} {X : Set (DVec d)} (hX : MeasurableSet X)
    {t : ℝ} (ht : 0 < t) (f : ActualL2 d) :
    (regionNorm X f)^2 ≤ weightedMass X t f := by
  rw [regionNorm_sq_integral]
  have hEq : (∫ x in X,‖f x‖^2)= ∫ x in X,weightedDensity X t f x := by
    apply setIntegral_congr_fun hX
    intro x hx
    simp [weightedDensity,distanceWeight,Metric.infDist_zero_of_mem hx]
  rw [hEq]
  unfold weightedMass
  exact setIntegral_le_integral (weightedDensity_integrable X ht f) (Filter.Eventually.of_forall fun x=>weightedDensity_nonneg X ht f x)

lemma distanceWeight_mono {d : ℕ} (X : Set (DVec d)) {t t' : ℝ}
    (ht : 0 < t) (hle : t ≤ t') (x : DVec d) :
    distanceWeight X t x ≤ distanceWeight X t' x := by
  have ht' : 0 < t' := ht.trans_le hle
  have hh := div_le_div_of_nonneg_left (Metric.infDist_nonneg (x:=x) (s:=X)) ht hle
  unfold distanceWeight
  exact inv_anti₀ (by have := div_nonneg (Metric.infDist_nonneg (x:=x) (s:=X)) ht'.le; positivity)
    (by linarith)

lemma weightedMass_mono {d : ℕ} (X : Set (DVec d)) {t t' : ℝ}
    (ht : 0 < t) (hle : t ≤ t') (f : ActualL2 d) :
    weightedMass X t f ≤ weightedMass X t' f := by
  unfold weightedMass
  apply integral_mono (weightedDensity_integrable X ht f) (weightedDensity_integrable X (ht.trans_le hle) f)
  intro x
  exact mul_le_mul_of_nonneg_right (distanceWeight_mono X ht hle x) (sq_nonneg _)

def farFrom {d : ℕ} (X : Set (DVec d)) (r t : ℝ) : Set (DVec d) :=
  {x|r*t ≤ Metric.infDist x X}

lemma farFrom_measurable {d : ℕ} (X : Set (DVec d)) (r t : ℝ) :
    MeasurableSet (farFrom X r t) := measurableSet_le measurable_const (Metric.continuous_infDist_pt X).measurable

lemma weightDifference_lower (s r : ℝ) (hs : 0 ≤ s) (hr : 0 ≤ r) (hle : r ≤ s) :
    r/(1+2*r)*(1+s)⁻¹ ≤ (1+s)⁻¹-(1+2*s)⁻¹ := by
  have h1 : 0 < 1+s := by linarith
  have h2 : 0 < 1+2*s := by linarith
  have h3 : 0 < 1+2*r := by linarith
  have heq : (1+s)⁻¹-(1+2*s)⁻¹=s/(1+2*s)*(1+s)⁻¹ := by field_simp <;> ring
  rw [heq]
  apply mul_le_mul_of_nonneg_right _ (inv_nonneg.mpr h1.le)
  exact (div_le_div_iff₀ h3 h2).2 (by nlinarith)

/-- Actual changing-weight subtraction, valid for every L² input, no re-cutoffs. -/
theorem weightedMass_difference {d : ℕ} (X : Set (DVec d)) {t r : ℝ}
    (ht : 0 < t) (hr : 0 ≤ r) (f : ActualL2 d) :
    r/(1+2*r)*(∫ x in farFrom X r t,weightedDensity X t f x) ≤ weightedMass X t f-weightedMass X (t/2) f := by
  let H := farFrom X r t
  have hH := farFrom_measurable X r t
  have ht2 : 0 < t/2 := by positivity
  have hInt := weightedDensity_integrable X ht f
  have hInt2 := weightedDensity_integrable X ht2 f
  unfold weightedMass
  rw [←integral_sub hInt hInt2,←integral_const_mul,←integral_indicator hH]
  have hmul : Integrable (fun x=>r/(1+2*r)*weightedDensity X t f x) volume := hInt.const_mul _
  apply integral_mono (hmul.indicator hH) (hInt.sub hInt2)
  intro x
  by_cases hx : x ∈ farFrom X r t
  · rw [Set.indicator_of_mem hx]
    dsimp [weightedDensity,distanceWeight]
    have hx' : r*t ≤ Metric.infDist x X := hx
    have hle : r ≤ Metric.infDist x X/t := (le_div_iff₀ ht).2 hx'
    have Hdiff := weightDifference_lower _ r (div_nonneg Metric.infDist_nonneg ht.le) hr hle
    have hmul := mul_le_mul_of_nonneg_right Hdiff (sq_nonneg ‖f x‖)
    have heq : Metric.infDist x X/(t/2)=2*(Metric.infDist x X/t) := by ring
    rw [heq]
    convert hmul using 1 <;> ring
  · rw [Set.indicator_of_not_mem hx]
    apply sub_nonneg.mpr
    exact mul_le_mul_of_nonneg_right (distanceWeight_mono X ht2 (by linarith) x) (sq_nonneg _)

/-- Geometry of a true open porosity hole: inner half is far from X,
even if X not closed. -/
lemma innerHole_far {d : ℕ} (X : Set (DVec d)) (z : DVec d) (r t : ℝ)
    (hr : 0 ≤ r) (ht : 0 < t) (hne : X.Nonempty)
    (hdisj : Disjoint (Metric.ball z (2*r*t)) X) :
    Metric.ball z (r*t) ⊆ farFrom X r t := by
  intro x hx
  change r*t ≤ Metric.infDist x X
  apply (Metric.le_infDist hne).2
  intro y hy
  have hyb : y∉Metric.ball z (2*r*t) := fun hh=>Set.disjoint_left.mp hdisj hh hy
  rw [Metric.mem_ball] at hx hyb
  have hh := dist_triangle y x z
  rw [dist_comm y x] at hh
  linarith [not_lt.mp hyb]

end
end R493
