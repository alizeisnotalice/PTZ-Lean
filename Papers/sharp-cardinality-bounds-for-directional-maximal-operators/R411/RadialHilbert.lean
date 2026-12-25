import R411.ActualDirectional
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal Classical Topology
noncomputable section
set_option maxHeartbeats 2500000

def radialFiberSupport {n : ℕ} (δ : ℝ) (x v : DVec n) : Set ℝ :=
  {t | x-t • v ∈ Metric.ball 0 (3*δ)}
lemma radialFiberSupport_measurable {n : ℕ} (δ : ℝ) (x v : DVec n) :
    MeasurableSet (radialFiberSupport δ x v) :=
  measurable_const.sub (measurable_id.smul measurable_const) (Metric.isOpen_ball.measurableSet)
lemma radialFiberSupport_contains {n : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {x v : DVec n} (hx0 : 0 < ‖x‖) (hx1 : ‖x‖ ≤ 1/2)
    (hv : ‖v‖=1) (hnear : ‖v-‖x‖⁻¹ • x‖≤δ) :
    Icc (‖x‖-δ) (‖x‖+δ)⊆radialFiberSupport δ x v := by
  intro t ht
  have ht' : |t-‖x‖|≤δ := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have H := radial_lower_dist_le hx0 hx1 hnear ht' hv
  change x-t • v∈Metric.ball 0 (3*δ)
  rw [Metric.mem_ball,dist_zero_right]
  linarith

lemma radialFiberSupport_bounded {n : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ≤1/32)
    {x v : DVec n} (hx0 : (1/4:ℝ)≤‖x‖) (hx1 : ‖x‖≤1/2)
    (hv : ‖v‖=1) (hnear : ‖v-‖x‖⁻¹ • x‖≤δ) :
    radialFiberSupport δ x v⊆Icc (1/8:ℝ) 1 := by
  intro t ht
  have ht' : ‖x-t • v‖<3*δ := by
    simpa [radialFiberSupport,Metric.mem_ball,dist_zero_right] using ht
  have hxpos : 0<‖x‖ := by linarith
  have he : x-‖x‖ • v = -(‖x‖ • (v-‖x‖⁻¹ • x)) := by
    rw [smul_sub,smul_smul,mul_inv_cancel₀ (ne_of_gt hxpos),one_smul,neg_sub]
  have hb : ‖x-‖x‖ • v‖≤‖x‖*δ := by
    rw [he,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg x)]
    exact mul_le_mul_of_nonneg_left hnear (norm_nonneg _)
  have H : |‖x‖-t|≤‖x-t • v‖+‖x-‖x‖ • v‖ := by
    have he' : (‖x‖-t) • v=(x-t • v)-(x-‖x‖ • v) := by rw [sub_smul]; abel
    rw [← show ‖(‖x‖-t) • v‖=|‖x‖-t| by rw [norm_smul,hv,mul_one,Real.norm_eq_abs],he']
    exact norm_sub_le _ _
  have hh : |‖x‖-t|<7*δ/2 := by
    have H' := mul_le_mul_of_nonneg_right hx1 hδ0.le
    linarith
  have hleft := (abs_lt.mp hh).1
  have hright := (abs_lt.mp hh).2
  exact ⟨by linarith,by linarith⟩

def radialFiberRealIntegrand {n : ℕ} (δ : ℝ) (x v : DVec n) : ℝ→ℝ :=
  (radialFiberSupport δ x v).indicator (fun t=>t⁻¹)
def radialFiberComplexIntegrand {n : ℕ} (δ : ℝ) (x v : DVec n) : ℝ→ℂ :=
  fun t=>(t:ℂ)⁻¹*radialTest δ (x-t • v)
lemma radialFiber_integrand_eq {n : ℕ} (δ : ℝ) (x v : DVec n) (t : ℝ) :
    radialFiberComplexIntegrand δ x v t=(radialFiberRealIntegrand δ x v t:ℂ) := by
  by_cases ht : t∈radialFiberSupport δ x v
  · have ht' : x-t • v∈Metric.ball 0 (3*δ) := ht
    rw [radialFiberComplexIntegrand,radialTest,indicator_of_mem ht',radialFiberRealIntegrand,indicator_of_mem ht,mul_one,Complex.ofReal_inv]
  · have ht' : x-t • v∉Metric.ball 0 (3*δ) := ht
    simp [radialFiberComplexIntegrand,radialFiberRealIntegrand,radialTest,ht,ht']
lemma radialFiberRealIntegrand_measurable {n : ℕ} (δ : ℝ) (x v : DVec n) :
    Measurable (radialFiberRealIntegrand δ x v) :=
  (measurable_id.inv).indicator (radialFiberSupport_measurable δ x v)
lemma radialFiberRealIntegrand_integrable {n : ℕ} {δ : ℝ} {x v : DVec n}
    (hS : radialFiberSupport δ x v⊆Icc (1/8:ℝ) 1) :
    Integrable (radialFiberRealIntegrand δ x v) := by
  have hB : Integrable ((Icc (1/8:ℝ) 1).indicator (fun _=>8:ℝ→ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp [Real.volume_Icc]))
  apply hB.mono' (radialFiberRealIntegrand_measurable δ x v).aestronglyMeasurable
  filter_upwards with t
  by_cases ht : t∈radialFiberSupport δ x v
  · rw [radialFiberRealIntegrand,indicator_of_mem ht,indicator_of_mem (hS ht),Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (by linarith [(hS ht).1]))]
    exact (inv_le_comm₀ (by linarith [(hS ht).1]) (by norm_num : (0:ℝ)<8)).2 (by norm_num; exact (hS ht).1)
  · rw [radialFiberRealIntegrand,indicator_of_notMem ht,norm_zero]
    exact indicator_nonneg (fun _ _=>by norm_num) _
lemma radialFiberRealIntegrand_lower {n : ℕ} {δ : ℝ} {x v : DVec n}
    (hδ0 : 0<δ) (hS : radialFiberSupport δ x v⊆Icc (1/8:ℝ) 1)
    (hin : Icc (‖x‖-δ) (‖x‖+δ)⊆radialFiberSupport δ x v) :
    2*δ≤∫ t : ℝ,radialFiberRealIntegrand δ x v t := by
  let I := Icc (‖x‖-δ) (‖x‖+δ)
  have hB : Integrable (I.indicator (fun _=>1:ℝ→ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp [I,Real.volume_Icc]))
  have H := integral_mono hB (radialFiberRealIntegrand_integrable hS) (show I.indicator (fun _=>1:ℝ→ℝ)≤radialFiberRealIntegrand δ x v by
    intro t
    by_cases ht : t∈I
    · rw [indicator_of_mem ht,radialFiberRealIntegrand,indicator_of_mem (hin ht)]
      have ht' := hS (hin ht)
      exact one_le_inv₀ (by linarith [ht'.1]) |>.mpr ht'.2
    · rw [indicator_of_notMem ht,radialFiberRealIntegrand]
      exact indicator_nonneg (fun y hy=>inv_nonneg.mpr (by linarith [(hS hy).1])) _)
  rw [integral_indicator measurableSet_Icc,integral_const,Measure.real,Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith),smul_eq_mul,mul_one] at H
  linarith

/-- For every sufficiently small truncation the *actual* complex integral
is the same nonnegative real number: no cancellation or fictitious PV. -/
lemma radialFiber_trunc_constant {n : ℕ} {δ : ℝ} {x v : DVec n}
    (hS : radialFiberSupport δ x v⊆Icc (1/8:ℝ) 1) {r : ℝ} (hr : r<1/8) :
    actualHilbertTrunc v r (radialTest δ) x=
      ((Real.pi⁻¹*(∫ t : ℝ,radialFiberRealIntegrand δ x v t)):ℝ) := by
  unfold actualHilbertTrunc
  change (Real.pi:ℂ)⁻¹*(∫ t : ℝ in {t | r < |t|},radialFiberComplexIntegrand δ x v t)=_
  have hmeas : MeasurableSet {t : ℝ | r < |t|} := measurableSet_lt measurable_const measurable_abs
  rw [← integral_indicator hmeas]
  have he : ({t : ℝ | r < |t|}).indicator (radialFiberComplexIntegrand δ x v)=radialFiberComplexIntegrand δ x v := by
    funext t
    by_cases ht : t∈radialFiberSupport δ x v
    · rw [indicator_of_mem]
      change r < |t|
      exact hr.trans_le (by rw [abs_of_nonneg (by linarith [(hS ht).1])]; exact (hS ht).1)
    · have hzero : radialFiberComplexIntegrand δ x v t=0 := by
        rw [radialFiber_integrand_eq,radialFiberRealIntegrand,indicator_of_notMem ht,Complex.ofReal_zero]
      simp [Set.indicator_apply,hzero]
  rw [he]
  have H := (Complex.ofRealCLM).integral_comp_comm (radialFiberRealIntegrand_integrable hS)
  have H' : ∫ t : ℝ,radialFiberComplexIntegrand δ x v t=(∫ t : ℝ,radialFiberRealIntegrand δ x v t:ℝ) := by
    exact (integral_congr_ae (Filter.Eventually.of_forall (radialFiber_integrand_eq δ x v))).trans H
  rw [H',Complex.ofReal_mul,Complex.ofReal_inv]
lemma radialFiber_PV_eq {n : ℕ} {δ : ℝ} {x v : DVec n}
    (hS : radialFiberSupport δ x v⊆Icc (1/8:ℝ) 1) :
    actualHilbertPV v (radialTest δ) x=((Real.pi⁻¹*(∫ t : ℝ,radialFiberRealIntegrand δ x v t)):ℝ) := by
  let H : ℂ := ((Real.pi⁻¹*(∫ t : ℝ,radialFiberRealIntegrand δ x v t)):ℝ)
  have he : (fun r:ℝ=>H)=ᶠ[nhdsWithin (0:ℝ) (Ioi 0)] (fun r=>actualHilbertTrunc v r (radialTest δ) x) := by
    filter_upwards [(eventually_lt_nhds (show (0:ℝ)<1/8 by norm_num)).filter_mono nhdsWithin_le_nhds] with r hr
    exact (radialFiber_trunc_constant hS hr).symm
  have hh : HasActualHilbertPV v (radialTest δ) x H := tendsto_const_nhds.congr' he
  have hcho := actualHilbertPV_has_limit v (radialTest δ) x ⟨H,hh⟩
  exact tendsto_nhds_unique hcho hh

theorem actual_radial_Hilbert_pointwise {n : ℕ} {δ : ℝ} (hδ0 : 0<δ) (hδ1 : δ≤1/32)
    {x v : DVec n} (hx0 : (1/4:ℝ)≤‖x‖) (hx1 : ‖x‖≤1/2)
    (hv : ‖v‖=1) (hnear : ‖v-‖x‖⁻¹ • x‖≤δ) :
    ENNReal.ofReal (2*δ/Real.pi)≤actualSingleOperator .Hilbert v (radialTest δ) x ∧
    ENNReal.ofReal (2*δ/Real.pi)≤actualSingleOperator .HilbertStar v (radialTest δ) x := by
  have hS := radialFiberSupport_bounded hδ0 hδ1 hx0 hx1 hv hnear
  have hin := radialFiberSupport_contains hδ0 (by linarith : 0<‖x‖) hx1 hv hnear
  have hL := radialFiberRealIntegrand_lower hδ0 hS hin
  have hR : 2*δ/Real.pi≤Real.pi⁻¹*(∫ t : ℝ,radialFiberRealIntegrand δ x v t) := by
    rw [div_eq_mul_inv,mul_comm (2*δ)]
    exact mul_le_mul_of_nonneg_left hL (inv_nonneg.mpr Real.pi_pos.le)
  have hP : 0≤Real.pi⁻¹*(∫ t : ℝ,radialFiberRealIntegrand δ x v t) := by linarith [show 0≤2*δ/Real.pi by positivity]
  have hNorm : ENNReal.ofReal (2*δ/Real.pi)≤‖(((Real.pi⁻¹*(∫ t : ℝ,radialFiberRealIntegrand δ x v t)):ℝ):ℂ)‖ₑ := by
    rw [← ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hP]
    exact ENNReal.ofReal_le_ofReal hR
  constructor
  · change _≤‖actualHilbertPV v (radialTest δ) x‖ₑ
    rw [radialFiber_PV_eq hS]
    exact hNorm
  · exact hNorm.trans (by
      change _≤⨆ r : {r : ℝ // 0<r},‖actualHilbertTrunc v r.val (radialTest δ) x‖ₑ
      have H := le_iSup (fun r : {r : ℝ // 0<r}=>‖actualHilbertTrunc v r.val (radialTest δ) x‖ₑ) ⟨1/16,by norm_num⟩
      rw [radialFiber_trunc_constant hS (by norm_num : (1/16:ℝ)<1/8)] at H
      exact H)

end
end R411
