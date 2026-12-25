import R411.ThinFullLower
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 500000

lemma actualLineMax_eq_ratSup {n : ℕ} (v : DVec n) (f : DInput n) (x : DVec n) :
    actualLineMax v f x=⨆ j : ℕ,actualRatLineMaxBounded v ((j:ℝ)+1) f x := by
  apply le_antisymm
  · by_contra! H
    obtain ⟨a,ha,hA,hB⟩ := ENNReal.lt_iff_exists_real_btwn.mp H
    have ha' : 0<a := ENNReal.ofReal_pos.mp ((zero_le _).trans_lt hA)
    have hx : x ∈ {x | ENNReal.ofReal a<actualLineMax v f x} := hB
    rw [actualLineMax_level_eq_rat_union v f a ha'] at hx
    rcases mem_iUnion.mp hx with ⟨j,hj⟩
    exact not_lt_of_ge ((le_iSup (fun j : ℕ=>actualRatLineMaxBounded v ((j:ℝ)+1) f x) j).trans hA.le) hj
  · apply iSup_le
    intro j
    apply iSup_le
    intro q
    exact le_iSup (fun r : {r : ℝ // 0<r}=>actualLineAverage v r.val f x) ⟨q.val,q.property.1⟩

lemma actualLineMax_measurable {n : ℕ} (v : DVec n) {f : DInput n} (hf : Measurable f) :
    Measurable (actualLineMax v f) := by
  have H : actualLineMax v f=fun x=>⨆ j : ℕ,actualRatLineMaxBounded v ((j:ℝ)+1) f x :=
    funext (actualLineMax_eq_ratSup v f)
  rw [H]
  exact Measurable.iSup (fun j=>actualRatLineMaxBounded_measurable v _ hf)

lemma lintegral_twice_Ioo (R : ℝ) (hR : 0≤R) :
    (∫⁻ t in Ioo (0:ℝ) R, ENNReal.ofReal (2*t))=ENNReal.ofReal (R^2) := by
  have hg : IntegrableOn (fun t : ℝ=>2*t) (Ioo 0 R) :=
    (show Continuous (fun t : ℝ=>2*t) by fun_prop).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hg (by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
    have ht' : 0<t := ht.1; positivity)]
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hR,intervalIntegral.integral_const_mul]
  rw [show (fun t : ℝ=>t)=fun t=>t^1 from funext (fun _=>by simp),integral_pow 1]
  congr 1
  norm_num
  ring

lemma ennreal_square_layer_point (z : ℝ≥0∞) :
    (∫⁻ t in Ioi (0:ℝ), ({t : ℝ | ENNReal.ofReal t<z}).indicator (fun t=>ENNReal.ofReal (2*t)) t)=z^2 := by
  rw [lintegral_indicator (measurableSet_lt ENNReal.measurable_ofReal measurable_const), Measure.restrict_restrict
    (measurableSet_lt ENNReal.measurable_ofReal measurable_const)]
  by_cases hz : z=⊤
  · rw [hz,show (⊤:ℝ≥0∞)^2=⊤ by norm_num]
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro r
    have hsub : Ioo (0:ℝ) ((r:ℝ)+1)⊆{t : ℝ | ENNReal.ofReal t<⊤}∩Ioi 0 :=
      fun t ht=>⟨ENNReal.ofReal_lt_top,ht.1⟩
    refine (show (r:ℝ≥0∞)≤ENNReal.ofReal (((r:ℝ)+1)^2) by
      rw [← ENNReal.ofReal_coe_nnreal]
      apply ENNReal.ofReal_le_ofReal
      nlinarith [show 0≤(r:ℝ) by positivity]).trans ?_
    rw [← lintegral_twice_Ioo _ (by positivity)]
    exact lintegral_mono_set hsub
  · have HH : {t : ℝ | ENNReal.ofReal t<z}∩Ioi 0 = Ioo (0:ℝ) z.toReal := by
      ext t
      constructor
      · rintro ⟨h1,h2⟩
        exact ⟨h2,(ENNReal.ofReal_lt_iff_lt_toReal h2.le hz).mp h1⟩
      · rintro ⟨h1,h2⟩
        exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal h1.le hz).mpr h2,h1⟩
    rw [HH,lintegral_twice_Ioo _ ENNReal.toReal_nonneg,ENNReal.ofReal_pow ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hz]

/-- Layer cake for squared arbitrary extended-nonnegative measurable
functions, with no finiteness or integrability assumption. -/
theorem ennreal_square_layer {α : Type*} [MeasurableSpace α] {μ : Measure α} [SigmaFinite μ]
    (g : α→ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x, (g x)^2 ∂μ)=
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (2*t)*μ {x | ENNReal.ofReal t<g x} := by
  let F : α→ℝ→ℝ≥0∞ := fun x t=>({u : ℝ | ENNReal.ofReal u<g x}).indicator (fun u=>ENNReal.ofReal (2*u)) t
  have hF : Measurable (Function.uncurry F) := by
    have H : MeasurableSet {z : α×ℝ | ENNReal.ofReal z.2<g z.1} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (hg.comp measurable_fst)
    have HE : Function.uncurry F = ({z : α×ℝ | ENNReal.ofReal z.2<g z.1}).indicator
        (fun z=>ENNReal.ofReal (2*z.2)) := by
      funext z
      by_cases hz : ENNReal.ofReal z.2<g z.1 <;> simp [F,Function.uncurry,Set.indicator,hz]
    rw [HE]
    exact (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_snd)).indicator H
  have HE (x : α) : (g x)^2=∫⁻ t in Ioi (0:ℝ),F x t := (ennreal_square_layer_point (g x)).symm
  simp_rw [HE]
  rw [lintegral_lintegral_swap hF.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards with t
  have H : (fun x=>F x t) = ({x | ENNReal.ofReal t<g x}).indicator (fun _=>ENNReal.ofReal (2*t)) := by
    funext x
    by_cases hx : ENNReal.ofReal t<g x <;> simp [F,Set.indicator,hx]
  rw [H,lintegral_indicator (measurableSet_lt measurable_const hg),lintegral_const,
    Measure.restrict_apply MeasurableSet.univ,univ_inter,mul_comm]

def lineHigh {n : ℕ} (f : DInput n) (a : ℝ) : DInput n :=
  {x | a/2<‖f x‖}.indicator f

lemma lineHigh_measurable {n : ℕ} {f : DInput n} (hf : Measurable f) (a : ℝ) :
    Measurable (lineHigh f a) :=
  hf.indicator (measurableSet_lt measurable_const hf.norm)

lemma lineHigh_point_bound {n : ℕ} (f : DInput n) {a : ℝ} (ha : 0<a) (x : DVec n) :
    ‖f x‖ₑ≤‖lineHigh f a x‖ₑ+ENNReal.ofReal (a/2) := by
  by_cases h : a/2<‖f x‖
  · rw [lineHigh,indicator_of_mem (show x∈{y | a/2<‖f y‖} from h)]
    exact le_self_add
  · rw [lineHigh,indicator_of_notMem (show x∉{y | a/2<‖f y‖} from h),enorm_zero,zero_add,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (le_of_not_gt h)

lemma actualLineMax_high_bound {n : ℕ} (v : DVec n) {f : DInput n} (hf : Measurable f)
    {a : ℝ} (ha : 0<a) (x : DVec n) :
    actualLineMax v f x≤actualLineMax v (lineHigh f a) x+ENNReal.ofReal (a/2) := by
  apply iSup_le
  intro r
  have hr : 0<r.val := r.property
  have H := lintegral_mono (μ:=(volume:Measure ℝ).restrict (Icc (-r.val) r.val))
    (fun t=>lineHigh_point_bound f ha (x-t•v))
  have HM : Measurable (fun t : ℝ=>‖lineHigh f a (x-t•v)‖ₑ) := (lineHigh_measurable hf a).enorm.comp (by fun_prop)
  rw [lintegral_add_left HM,lintegral_const,
    Measure.restrict_apply MeasurableSet.univ,univ_inter,Real.volume_Icc,show r.val-(-r.val)=2*r.val by ring] at H
  unfold actualLineAverage
  refine (mul_le_mul_left' H _).trans ?_
  rw [mul_add,mul_left_comm _ (ENNReal.ofReal (a/2)),
    ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_one,one_div,
    ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top,mul_one]
  have Hmax := le_iSup (fun r : {r : ℝ //0<r}=>actualLineAverage v r.val (lineHigh f a) x) r
  change actualLineAverage v r.val (lineHigh f a) x≤actualLineMax v (lineHigh f a) x at Hmax
  unfold actualLineAverage at Hmax
  rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_one,one_div] at Hmax
  exact add_le_add_right Hmax _

lemma actualLineMax_level_high_subset {n : ℕ} (v : DVec n) {f : DInput n} (hf : Measurable f)
    {a : ℝ} (ha : 0<a) :
    {x | ENNReal.ofReal a < actualLineMax v f x} ⊆
      {x | ENNReal.ofReal (a/2)<actualLineMax v (lineHigh f a) x} := by
  intro x hx
  change ENNReal.ofReal (a/2)<actualLineMax v (lineHigh f a) x
  by_contra! H
  have HH := (actualLineMax_high_bound v hf ha x).trans (add_le_add_right H _)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),show a/2+a/2=a by ring] at HH
  exact not_lt_of_ge HH hx

lemma actualLineMax_square_distribution_bound {n : ℕ} (v : DVec n) {f : DInput n}
    (hf : Measurable f) (a : ℝ) (ha : 0<a) :
    ENNReal.ofReal (2*a)*volume {x | ENNReal.ofReal a<actualLineMax v f x}≤
      40*∫⁻ x,‖lineHigh f a x‖ₑ := by
  have H := actualLineMax_weak1 v (lineHigh_measurable hf a) (a/2) (by positivity)
  have H' := mul_le_mul_left' ((mul_le_mul_left' (measure_mono (actualLineMax_level_high_subset v hf ha)) _).trans H) 4
  rw [← mul_assoc,← mul_assoc,
    show (4:ℝ≥0∞)*ENNReal.ofReal (a/2)=ENNReal.ofReal (2*a) by
      rw [← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
      congr 1
      ring,
    show (4:ℝ≥0∞)*10=40 by norm_num] at H'
  exact H'

lemma lineHigh_orbit_mass {n : ℕ} {f : DInput n} (hf : Measurable f) :
    (∫⁻ a in Ioi (0:ℝ),∫⁻ x,‖lineHigh f a x‖ₑ)=2*∫⁻ x,‖f x‖ₑ^2 := by
  have H : Measurable (Function.uncurry (fun (a : ℝ) (x : DVec n)=>‖lineHigh f a x‖ₑ)) := by
    have HM : MeasurableSet {z : ℝ×DVec n | z.1/2<‖f z.2‖} :=
      measurableSet_lt (measurable_fst.div_const _) (hf.norm.comp measurable_snd)
    have HE : Function.uncurry (fun (a : ℝ) (x : DVec n)=>‖lineHigh f a x‖ₑ) =
      ({z : ℝ×DVec n | z.1/2<‖f z.2‖}).indicator (fun z=>‖f z.2‖ₑ) := by
      funext z
      by_cases h : z.1/2<‖f z.2‖ <;> simp [lineHigh,Function.uncurry,Set.indicator,h]
    rw [HE]
    exact (hf.enorm.comp measurable_snd).indicator HM
  rw [lintegral_lintegral_swap H.aemeasurable,← lintegral_const_mul' _ _ (by norm_num)]
  apply lintegral_congr_ae
  filter_upwards with x
  have He : (fun a=>‖lineHigh f a x‖ₑ) = (Iio (2*‖f x‖)).indicator (fun _=>‖f x‖ₑ) := by
    funext a
    have Ht : a/2<‖f x‖ ↔ a<2*‖f x‖ := by constructor <;> intro h <;> linarith
    by_cases h : a∈Iio (2*‖f x‖)
    · rw [indicator_of_mem h,lineHigh,indicator_of_mem (show x∈{y | a/2<‖f y‖} from Ht.mpr h)]
    · rw [indicator_of_notMem h,lineHigh,indicator_of_notMem
        (show x∉{y | a/2<‖f y‖} from mt Ht.mp h),enorm_zero]
  rw [He,lintegral_indicator measurableSet_Iio,lintegral_const,Measure.restrict_restrict measurableSet_Iio,
    Measure.restrict_apply MeasurableSet.univ,univ_inter,
    show Iio (2*‖f x‖)∩Ioi 0=Ioo 0 (2*‖f x‖) by ext t; simp [and_comm],
    Real.volume_Ioo,sub_zero,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),← ofReal_norm]
  norm_num
  ring

/-- Genuine all-radius one-direction L² bound in the original physical
model, derived from the actual weak bound by real distribution/layer cake. -/
theorem actualLineMax_square_bound {n : ℕ} (v : DVec n) {f : DInput n} (hf : Measurable f) :
    (∫⁻ x, (actualLineMax v f x)^2)≤80*∫⁻ x,‖f x‖ₑ^2 := by
  rw [ennreal_square_layer (actualLineMax v f) (actualLineMax_measurable v hf)]
  calc
    _ ≤ ∫⁻ a in Ioi (0:ℝ), 40*∫⁻ x,‖lineHigh f a x‖ₑ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with a ha
      exact actualLineMax_square_distribution_bound v hf a ha
    _ = _ := by
      rw [lintegral_const_mul' _ _ (by norm_num),lineHigh_orbit_mass hf,← mul_assoc]
      norm_num

end
end R411
