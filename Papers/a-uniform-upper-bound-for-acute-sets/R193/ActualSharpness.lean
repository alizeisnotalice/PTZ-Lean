import R193.ActualMeasureIneq
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! True scalar model sharpness: polynomial test, probability, integrable
moments, dominated convergence, and the actual optimality implication.
This does not identify the full geometric class of log-concave measures. -/
namespace R193.Actual
open MeasureTheory Set Real Filter Polynomial Topology
open scoped ENNReal

noncomputable def testPoly (k : ℕ) (t : ℝ) : Polynomial ℝ :=
  (chebT k).comp (C (2/t) * X - C 1)

lemma testPoly_eval (k : ℕ) (t w : ℝ) :
    (testPoly k t).eval w = (chebT k).eval (2*w/t-1) := by
  unfold testPoly
  simp only [eval_comp, eval_sub, eval_mul, eval_C, eval_X]
  congr 1
  ring

lemma testPoly_natDegree_le {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    (testPoly k t).natDegree ≤ k := by
  have hdeg : (C (2/t) * X - C (1:ℝ)).natDegree ≤ 1 := by
    apply le_trans (Polynomial.natDegree_sub_le _ _)
    have h : (C (2/t) * (X : Polynomial ℝ)).natDegree ≤
        (C (2/t)).natDegree + (X : Polynomial ℝ).natDegree := Polynomial.natDegree_mul_le
    simp only [natDegree_C, natDegree_X, zero_add] at h
    exact max_le h (by simp)
  unfold testPoly
  calc
    _ ≤ (chebT k).natDegree * (C (2/t)*X-C 1).natDegree :=
      Polynomial.natDegree_comp_le
    _ ≤ k * 1 := by rw [chebT_natDegree hk]; gcongr
    _ = k := by simp

noncomputable def testSize (k : ℕ) (t w : ℝ) : ℝ := |(testPoly k t).eval w|

lemma testSize_meas (k : ℕ) (t : ℝ) : Measurable (testSize k t) :=
  (testPoly k t).continuous.abs.measurable

lemma testSize_sublevel {k : ℕ} (hk : 1 ≤ k) {t w : ℝ} (ht : 0 < t) (hw : 0 ≤ w) :
    testSize k t w ≤ 1 ↔ w ≤ t := by
  unfold testSize
  rw [testPoly_eval]
  have hen := envelope_eq_max_abs (k:=k) ht hw
  have hgt := envelope_gt_iff hk (t:=t) (a:=1) (w:=w) ht le_rfl
  rw [chebT_eval_one] at hgt
  norm_num at hgt
  rw [hen] at hgt
  constructor
  · intro habs
    by_contra hn
    have h := hgt.mpr (lt_of_not_ge hn)
    rw [max_eq_left habs] at h
    linarith
  · intro hwt
    by_contra hn
    have he : (1:ℝ) < max 1 |(chebT k).eval (2*w/t-1)| :=
      lt_of_lt_of_le (lt_of_not_ge hn) (le_max_right _ _)
    exact (not_lt_of_ge hwt) (hgt.mp he)

lemma testSize_le_envelope {k : ℕ} {t w : ℝ} (ht : 0 < t) (hw : 0 ≤ w) :
    testSize k t w ≤ envelope k t w := by
  unfold testSize
  rw [testPoly_eval, envelope_eq_max_abs ht hw]
  exact le_max_right _ _

lemma testSize_integrable {k : ℕ} (hk : 1 ≤ k) {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν0 : ∀ᵐ w ∂ν, 0 ≤ w)
    (hνi : Integrable (fun w : ℝ => w ^ ((k:ℝ)*r)) ν) :
    Integrable (fun w => testSize k t w ^ r) ν := by
  have hi := envelope_integrable hk ht hr ν hν0 hνi
  refine hi.mono' ((testSize_meas k t).pow_const r).aestronglyMeasurable ?_
  filter_upwards [hν0] with w hw
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (show 0 ≤ testSize k t w from abs_nonneg _) r)]
  exact Real.rpow_le_rpow (abs_nonneg _) (testSize_le_envelope ht hw) hr.le

noncomputable def scaleEnergy (ν : Measure ℝ) (k : ℕ) (r t : ℝ) : ℝ :=
  ∫ w, |t^k * (testPoly k t).eval w| ^ r ∂ν

lemma scaleEnergy_integrand_eq {k : ℕ} {r t w : ℝ} (ht : 0 < t) :
    |t^k * (testPoly k t).eval w| ^ r = t^((k:ℝ)*r) * testSize k t w ^ r := by
  rw [abs_mul, abs_of_nonneg (pow_nonneg ht.le _), Real.mul_rpow (pow_nonneg ht.le _) (abs_nonneg _),
    ← Real.rpow_natCast t k, ← Real.rpow_mul ht.le]
  rfl

lemma scaleEnergy_eq {k : ℕ} {r t : ℝ} (ν : Measure ℝ) (ht : 0 < t) :
    scaleEnergy ν k r t = t^((k:ℝ)*r) * (∫ w, testSize k t w ^ r ∂ν) := by
  unfold scaleEnergy
  simp_rw [scaleEnergy_integrand_eq ht]
  exact integral_const_mul _ _

lemma scaleEnergy_domination {k : ℕ} (hk : 1 ≤ k) {r t w : ℝ}
    (hr : 0 < r) (ht : 0 < t) (ht1 : t ≤ 1) (hw : 0 ≤ w) :
    |t^k * (testPoly k t).eval w| ^ r ≤
      1 + (2:ℝ)^((2*(k:ℝ)-1)*r) * w^((k:ℝ)*r) := by
  have hh : 0 < (k:ℝ)*r := mul_pos (by exact_mod_cast (show 0 < k by omega)) hr
  have ht_nn : 0 ≤ t^((k:ℝ)*r) := Real.rpow_nonneg ht.le _
  have h1 := Real.rpow_le_rpow (abs_nonneg _) (testSize_le_envelope (k:=k) ht hw) hr.le
  rw [scaleEnergy_integrand_eq ht]
  apply le_trans (mul_le_mul_of_nonneg_left h1 ht_nn)
  by_cases hwt : w ≤ t
  · simp only [envelope, if_pos hwt, Real.one_rpow, mul_one]
    have ht_le := Real.rpow_le_one ht.le ht1 hh.le
    have hnn : 0 ≤ (2:ℝ)^((2*(k:ℝ)-1)*r) * w^((k:ℝ)*r) := by positivity
    linarith
  · have h := envelope_rpow_le hk ht (lt_of_not_ge hwt) hr
    have hh' := mul_le_mul_of_nonneg_left h ht_nn
    rw [Real.div_rpow hw ht.le] at hh'
    have heq : t^((k:ℝ)*r) * ((2:ℝ)^((2*(k:ℝ)-1)*r) *
      (w^((k:ℝ)*r)/t^((k:ℝ)*r))) = (2:ℝ)^((2*(k:ℝ)-1)*r)*w^((k:ℝ)*r) := by
      field_simp
    rw [heq] at hh'
    linarith

theorem scaleEnergy_limit {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 < r)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν0 : ∀ᵐ w ∂ν, 0 ≤ w)
    (hνi : Integrable (fun w : ℝ => w ^ ((k:ℝ)*r)) ν) :
    Tendsto (scaleEnergy ν k r) (𝓝[>] (0:ℝ))
      (𝓝 ((2:ℝ)^((2*(k:ℝ)-1)*r) * ∫ w, w^((k:ℝ)*r) ∂ν)) := by
  let A : ℝ := (2:ℝ)^((2*(k:ℝ)-1)*r)
  let B : ℝ → ℝ := fun w => 1+A*w^((k:ℝ)*r)
  have hBi : Integrable B ν := (integrable_const (1:ℝ)).add (hνi.const_mul A)
  have hi := tendsto_integral_filter_of_dominated_convergence (μ:=ν)
    (l:=𝓝[>] (0:ℝ)) (F:=fun t w => |t^k*(testPoly k t).eval w|^r)
    (f:=fun w => |(2:ℝ)^(2*k-1)*w^k|^r) B
    (Eventually.of_forall (fun t =>
      ((by fun_prop : Continuous (fun w : ℝ => t^k*(testPoly k t).eval w)).abs.measurable.pow_const r).aestronglyMeasurable))
    ?_ hBi ?_
  · have heq : (∫ w, |(2:ℝ)^(2*k-1)*w^k|^r ∂ν) = A*(∫ w, w^((k:ℝ)*r) ∂ν) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hν0] with w hw
      rw [abs_of_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (pow_nonneg hw _)),
        Real.mul_rpow (by positivity) (pow_nonneg hw _),
        ← Real.rpow_natCast (2:ℝ) (2*k-1), ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
        ← Real.rpow_natCast w k, ← Real.rpow_mul hw]
      dsimp [A]
      rw [Nat.cast_sub (by omega : 1 ≤ 2*k)]
      push_cast
      rfl
    rw [heq] at hi
    exact hi
  · have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
      (eventually_lt_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin, hsmall] with t ht ht1
    filter_upwards [hν0] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact scaleEnergy_domination hk hr ht ht1.le hw
  · apply Eventually.of_forall
    intro w
    have hc := (Real.continuous_rpow_const hr.le).comp continuous_abs
    have hf := chebT_scaling_tendsto hk w
    have h := hc.continuousAt.tendsto.comp hf
    simpa [Function.comp_def, testPoly_eval] using h



/-- The original scalar polynomial inequality, on one fixed genuine measure.
No optimality or moment assumptions are embedded here. -/
def UniformScalarBound (ν : Measure ℝ) (k : ℕ) (r C : ℝ) : Prop :=
  ∀ P : Polynomial ℝ, P.natDegree ≤ k → ∀ u > 0,
    Integrable (fun w => |P.eval w|^r) ν →
    0 < momentNorm ν (fun w => |P.eval w|) r →
    ν.real {w | |P.eval w| ≤ u} ≤ C *
      (u / momentNorm ν (fun w => |P.eval w|) r)^(1/(k:ℝ))

lemma uniformScalarBound_const {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {k : ℕ} {r C : ℝ} (h : UniformScalarBound ν k r C) : 1 ≤ C := by
  have h1 : momentNorm ν (fun w : ℝ => |(1 : Polynomial ℝ).eval w|) r = 1 := by
    simp [momentNorm]
  have h2 := h 1 (by simp) 1 zero_lt_one
    (by simpa using (integrable_const (μ:=ν) (1:ℝ)))
    (by rw [h1]; norm_num)
  simpa [momentNorm] using h2

lemma testSize_sublevel_measure {ν : Measure ℝ} {k : ℕ} (hk : 1 ≤ k)
    {t : ℝ} (ht : 0 < t) (hν0 : ∀ᵐ w ∂ν, 0 ≤ w) :
    ν.real {w | testSize k t w ≤ 1} = ν.real (Iic t) := by
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [hν0] with w hw
  exact propext (testSize_sublevel hk ht hw)

theorem actual_scalar_least_constant
    (ν : Measure ℝ) [IsProbabilityMeasure ν] {k : ℕ} (hk : 1 ≤ k)
    {r C : ℝ} (hr : 0 < r)
    (hν0 : ∀ᵐ w ∂ν, 0 ≤ w)
    (hνi : Integrable (fun w : ℝ => w ^ ((k:ℝ)*r)) ν)
    (hm : 0 < ∫ w, w^((k:ℝ)*r) ∂ν)
    (hp : Tendsto (fun t : ℝ => ν.real (Iic t)/t) (𝓝[>] (0:ℝ)) (𝓝 1))
    (hC : UniformScalarBound ν k r C) :
    C_kr k r (∫ w, w^((k:ℝ)*r) ∂ν) ≤ C := by
  let m := ∫ w, w^((k:ℝ)*r) ∂ν
  have hkR : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hh : 0 < (k:ℝ)*r := mul_pos hkR hr
  have hlim := scaleEnergy_limit hk hr ν hν0 hνi
  have hlimPos : 0 < (2:ℝ)^((2*(k:ℝ)-1)*r) * m := by dsimp [m]; positivity
  have hEpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < scaleEnergy ν k r t :=
    hlim.eventually (eventually_gt_nhds hlimPos)
  apply theorem_1_1_least_constant hk hr hm (uniformScalarBound_const hC) hp hlim
  filter_upwards [self_mem_nhdsWithin,hEpos] with t ht hEt
  have ht0 : 0 < t := ht
  have hi := testSize_integrable hk ht0 hr ν hν0 hνi
  let D := ∫ w, testSize k t w ^ r ∂ν
  have hD : 0 < D := by
    rw [scaleEnergy_eq ν ht0] at hEt
    exact pos_of_mul_pos_right hEt (Real.rpow_nonneg ht0.le _)
  have hN : 0 < momentNorm ν (testSize k t) r :=
    Real.rpow_pos_of_pos hD _
  have hb := hC (testPoly k t) (testPoly_natDegree_le hk t) 1 zero_lt_one hi hN
  change ν.real {w | testSize k t w ≤ 1} ≤ C *
      (1 / momentNorm ν (testSize k t) r)^(1/(k:ℝ)) at hb
  rw [testSize_sublevel_measure hk ht0 hν0] at hb
  have hprod : ν.real (Iic t) * (momentNorm ν (testSize k t) r)^(1/(k:ℝ)) ≤ C := by
    have hh0 : 0 < (momentNorm ν (testSize k t) r)^(1/(k:ℝ)) := Real.rpow_pos_of_pos hN _
    rw [Real.div_rpow zero_le_one hN.le, Real.one_rpow] at hb
    have hmul := mul_le_mul_of_nonneg_right hb hh0.le
    have heq : C * (1 / (momentNorm ν (testSize k t) r)^(1/(k:ℝ))) *
        (momentNorm ν (testSize k t) r)^(1/(k:ℝ)) = C := by field_simp
    rwa [heq] at hmul
  calc
    _ = (ν.real (Iic t) / t) * (t^((k:ℝ)*r)*D)^(1/((k:ℝ)*r)) := by
      rw [scaleEnergy_eq ν ht0]
    _ = ν.real (Iic t) * D^(1/((k:ℝ)*r)) := by
      rw [Real.mul_rpow (Real.rpow_nonneg ht0.le _) hD.le,
        ← Real.rpow_mul ht0.le, show (k:ℝ)*r*(1/((k:ℝ)*r))=1 by field_simp,
        Real.rpow_one, ← mul_assoc, div_mul_cancel₀ _ ht0.ne']
    _ = ν.real (Iic t) * (momentNorm ν (testSize k t) r)^(1/(k:ℝ)) := by
      congr 1
      unfold momentNorm
      rw [← Real.rpow_mul hD.le, show 1/r*(1/(k:ℝ)) = 1/((k:ℝ)*r) by field_simp <;> ring]
    _ ≤ C := hprod

theorem actual_exponential_least_constant {k : ℕ} (hk : 1 ≤ k) {r C : ℝ}
    (hr : 0 < r) (hC : UniformScalarBound exponentialLaw k r C) :
    C_kr k r (expMoment ((k:ℝ)*r)) ≤ C := by
  have hh : 0 < (k:ℝ)*r := mul_pos (by exact_mod_cast (show 0 < k by omega)) hr
  rw [← exponentialLaw_moment (show -1 < (k:ℝ)*r by linarith)]
  exact actual_scalar_least_constant exponentialLaw hk hr
    (exponentialLaw_supported.mono fun _ h => h.le)
    (exponentialLaw_moment_integrable (by linarith))
    (by rw [exponentialLaw_moment (by linarith)]; exact expMoment_pos hh)
    (by simp_rw [measureReal_Iic_of_survival, exponentialLaw_survival]; exact exp_sublevel_ratio_tendsto_one)
    hC

theorem actual_simplex_least_constant {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) {r C : ℝ}
    (hr : 0 < r) (hC : UniformScalarBound (simplexLaw n) k r C) :
    C_kr k r (simplexMoment n ((k:ℝ)*r)) ≤ C := by
  letI := simplexLaw_probability hn
  have hh : 0 < (k:ℝ)*r := mul_pos (by exact_mod_cast (show 0 < k by omega)) hr
  rw [← simplexLaw_moment hn hh]
  exact actual_scalar_least_constant (simplexLaw n) hk hr
    ((simplexLaw_supported n).mono fun _ h => h.1.le)
    (simplexLaw_moment_integrable hh)
    (by rw [simplexLaw_moment hn hh]; exact simplexMoment_pos hn hh)
    (by simp_rw [measureReal_Iic_of_survival, simplexLaw_survival hn];
        exact simplex_sublevel_ratio_tendsto_one hn)
    hC

end R193.Actual
