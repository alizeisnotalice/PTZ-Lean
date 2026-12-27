import Caloric.ActualMollifierBand

/-! Genuine source/mollifier integration for all signed measurable
weights with actual weighted-source integrability. This permits
log f at f=0 without an inappropriate bound on log f itself. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory

def sourceKernel {n : ℕ} (ε : ℝ) (y : SpaceTime n) (z : Spatial n×ℝ) :=
  actualMollifier n ε (z-paraValue y)

def sourceAverage {n : ℕ} (ε : ℝ) (q : Spatial n×ℝ→ℝ) (y : SpaceTime n) :=
  ∫ z,sourceKernel ε y z*q z

theorem sourceKernel_joint_measurable {n : ℕ} (ε : ℝ) :
    Measurable (fun p : SpaceTime n×(Spatial n×ℝ)=>sourceKernel ε p.1 p.2) :=
  (actualMollifier_contDiff n ε).continuous.measurable.comp
    (measurable_snd.sub (continuous_paraValue.measurable.comp measurable_fst))

theorem sourceKernel_nonneg {n : ℕ} {ε : ℝ} (hε : 0<ε) (y : SpaceTime n) (z : Spatial n×ℝ) :
    0≤sourceKernel ε y z := actualMollifier_nonneg hε _

theorem sourceKernel_integrable {n : ℕ} {ε : ℝ} (hε : 0<ε) (y : SpaceTime n) :
    Integrable (sourceKernel ε y) := by
  have h : Continuous (sourceKernel ε y) := by
    unfold sourceKernel
    exact (actualMollifier_contDiff n ε).continuous.comp (continuous_id.sub continuous_const)
  have hc := (actualMollifier_compact hε).comp_homeomorph
    (Homeomorph.subRight (paraValue y))
  exact h.integrable_of_hasCompactSupport hc

theorem sourceKernel_integral_one {n : ℕ} {ε : ℝ} (hε : 0<ε) (y : SpaceTime n) :
    (∫ z,sourceKernel ε y z)=1 := actualMollifier_reverse_shift_mass hε (paraValue y)

theorem sourceKernel_lintegral_eq {n : ℕ} (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0<ε) (z : Spatial n×ℝ) :
    (∫⁻ y,ENNReal.ofReal (sourceKernel ε y z) ∂μ)=ENNReal.ofReal (actualSmoothF μ ε z) :=
  (ofReal_integral_eq_lintegral_ofReal (actualSmoothF_integrable μ hε z)
    (ae_of_all _ (fun y=>sourceKernel_nonneg hε y z))).symm

theorem actualSmoothF_measurable {n : ℕ} (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0<ε) : Measurable (actualSmoothF μ ε) := by
  have h := ENNReal.measurable_ofReal.comp (sourceKernel_joint_measurable (n:=n) ε)
  have hL : Measurable (fun z : Spatial n×ℝ=>∫⁻ y,ENNReal.ofReal (sourceKernel ε y z) ∂μ) :=
    h.lintegral_prod_left'
  have he : actualSmoothF μ ε=(fun z=>(∫⁻ y,ENNReal.ofReal (sourceKernel ε y z) ∂μ).toReal) := by
    funext z
    rw [sourceKernel_lintegral_eq μ hε z,ENNReal.toReal_ofReal (actualSmoothF_nonneg μ hε z)]
  rw [he]
  exact ENNReal.measurable_toReal.comp hL

set_option maxHeartbeats 500000 in
/-- Fubini against arbitrary signed test weight. Only actual product
integrability is used, which includes the case t log t at zero. -/
theorem actual_mollifier_weight_fubini {n : ℕ} (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ]
    {ε : ℝ} (hε : 0<ε) {q : Spatial n×ℝ→ℝ} (hq : Measurable q)
    (hI : Integrable (fun z=>actualSmoothF μ ε z*q z)) :
    (∀ᵐ y ∂μ,Integrable (fun z=>sourceKernel ε y z*q z)) ∧
      Integrable (sourceAverage ε q) μ ∧
      (∫ z,actualSmoothF μ ε z*q z)=(∫ y,sourceAverage ε q y ∂μ) := by
  let F (p : SpaceTime n×(Spatial n×ℝ)) := sourceKernel ε p.1 p.2*q p.2
  have hF : Measurable F := (sourceKernel_joint_measurable ε).mul (hq.comp measurable_snd)
  have hFi : Integrable F (μ.prod volume) := by
    refine ⟨hF.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hm : Measurable (fun p=>ENNReal.ofReal ‖F p‖) := ENNReal.measurable_ofReal.comp hF.norm
    rw [lintegral_prod_symm _ hm.aemeasurable]
    have he (z : Spatial n×ℝ) :
        (∫⁻ y,ENNReal.ofReal ‖F (y,z)‖ ∂μ)=ENNReal.ofReal ‖actualSmoothF μ ε z*q z‖ := by
      let K (y : SpaceTime n) := sourceKernel ε y z
      have hk : Measurable K := by
        unfold K sourceKernel
        exact (actualMollifier_contDiff n ε).continuous.measurable.comp (measurable_const.sub continuous_paraValue.measurable)
      have hqM : Measurable (fun y:SpaceTime n=>ENNReal.ofReal (K y)) := ENNReal.measurable_ofReal.comp hk
      calc
        _=∫⁻ y,ENNReal.ofReal (sourceKernel ε y z)*ENNReal.ofReal ‖q z‖ ∂μ := by
          apply lintegral_congr
          intro y
          simp only [F,norm_mul,Real.norm_of_nonneg (sourceKernel_nonneg hε _ _)]
          rw [ENNReal.ofReal_mul (sourceKernel_nonneg hε _ _)]
        _=(∫⁻ y,ENNReal.ofReal (sourceKernel ε y z) ∂μ)*ENNReal.ofReal ‖q z‖ :=
          lintegral_mul_const _ hqM
        _=_ := by rw [sourceKernel_lintegral_eq μ hε z,←ENNReal.ofReal_mul (actualSmoothF_nonneg μ hε z),
          norm_mul,Real.norm_of_nonneg (actualSmoothF_nonneg μ hε z)]
    have heq : (fun z : Spatial n×ℝ=>∫⁻ y,ENNReal.ofReal ‖F (y,z)‖ ∂μ)=(fun z=>ENNReal.ofReal ‖actualSmoothF μ ε z*q z‖) := funext he
    rw [heq]
    exact (hasFiniteIntegral_iff_norm _).1 hI.hasFiniteIntegral
  have hInner (z : Spatial n×ℝ) : (∫ y,F (y,z) ∂μ)=actualSmoothF μ ε z*q z := by
    change (∫ y,sourceKernel ε y z*q z ∂μ)=(∫ y,sourceKernel ε y z ∂μ)*q z
    rw [integral_mul_const]
  have h₁ := integral_prod_symm F hFi
  have h₂ := integral_prod F hFi
  refine ⟨hFi.prod_right_ae,hFi.integral_prod_left,?_⟩
  simpa only [hInner,sourceAverage,F] using h₁.symm.trans h₂

theorem sourceAverage_mono {n : ℕ} {ε : ℝ} (hε : 0<ε)
    (y : SpaceTime n) {q g : Spatial n×ℝ→ℝ}
    (hq : Integrable (fun z=>sourceKernel ε y z*q z))
    (hg : Integrable (fun z=>sourceKernel ε y z*g z))
    (h : ∀ z,sourceKernel ε y z≠0 → q z≤g z) :
    sourceAverage ε q y≤sourceAverage ε g y := by
  apply integral_mono hq hg
  intro z
  by_cases hz:sourceKernel ε y z=0
  · simp [hz]
  · exact mul_le_mul_of_nonneg_left (h z hz) (sourceKernel_nonneg hε _ _)

theorem sourceAverage_const {n : ℕ} {ε : ℝ} (hε : 0<ε) (y : SpaceTime n) (A : ℝ) :
    sourceAverage ε (fun _=>A) y=A := by
  unfold sourceAverage
  rw [integral_mul_const,sourceKernel_integral_one hε,one_mul]

end Caloric.Actual
