import AcuteSets.HeatLowerLiteral

noncomputable section
namespace AcuteSets
open Set MeasureTheory Filter
open scoped Topology ENNReal

def cappedLaplace (r u : ℝ) := min (laplaceQuantileSq u) (r^2/2)

theorem cappedLaplace_integrable (r : ℝ) : IntegrableOn (cappedLaplace r) (Ioo 0 1) := by
  have hm : Measurable (cappedLaplace r) := by unfold cappedLaplace laplaceQuantileSq;fun_prop
  have hi : IntegrableOn (fun _ : ℝ=>r^2/2) (Ioo 0 1) := integrableOn_const (measure_ne_top_of_subset Ioo_subset_Icc_self isCompact_Icc.measure_ne_top)
  apply hi.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  rw [Real.norm_eq_abs,abs_of_nonneg (le_min (by unfold laplaceQuantileSq;positivity) (by positivity))]
  exact min_le_right _ _

theorem exp_cap_integral {r : ℝ} (hr : 0≤r) :
    ∫ x in Ioi (0:ℝ),min (x^2/2) (r^2/2)*Real.exp (-x)=1-(1+r)*Real.exp (-r) := by
  let g := fun x : ℝ=>min (x^2/2) (r^2/2)*Real.exp (-x)
  have hm : Continuous g := by unfold g;fun_prop
  have hI : IntegrableOn g (Ioi 0) := by
    apply ((integrableOn_exp_neg_Ioi 0).const_mul (r^2/2)).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤g x from mul_nonneg (le_min (by positivity) (by positivity)) (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
  have hdif := integral_diff (μ:=(volume:Measure ℝ)) (f:=g) measurableSet_Ioi hI (Ioi_subset_Ioi hr)
  rw [show Ioi (0:ℝ)\Ioi r=Ioc 0 r by ext x;simp only [mem_diff,mem_Ioi,mem_Ioc,not_lt],←intervalIntegral.integral_of_le hr] at hdif
  have hpre : (∫ x in (0:ℝ)..r,g x)=∫ x in (0:ℝ)..r,(x^2/2)*Real.exp (-x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hr] at hx
    unfold g
    rw [min_eq_left (div_le_div_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2 2) (by norm_num))]
  let F := fun x : ℝ=> -(1+x+x^2/2)*Real.exp (-x)
  have hd (x : ℝ) : HasDerivAt F (x^2/2*Real.exp (-x)) x := by
    have he := ((hasDerivAt_const x (1:ℝ)).add (hasDerivAt_id x)).add ((hasDerivAt_pow 2 x).div_const 2)
    convert he.neg.mul ((hasDerivAt_id x).neg.exp) using 1 <;> simp [F] <;> ring
  have hcont : Continuous (fun x : ℝ=>x^2/2*Real.exp (-x)) := by fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hd x) (hcont.intervalIntegrable 0 r)
  rw [hpre,he] at hdif
  have htail : (∫ x in Ioi r,g x)=r^2/2*Real.exp (-r) := by
    calc
      _ = ∫ x in Ioi r,(r^2/2)*Real.exp (-x) := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro x hx
        unfold g
        rw [min_eq_right (div_le_div_of_nonneg_right (pow_le_pow_left₀ hr hx.le 2) (by norm_num))]
      _ = _ := by rw [integral_const_mul,integral_exp_neg_Ioi]
  rw [htail] at hdif
  change ∫ x in Ioi (0:ℝ),g x=_
  dsimp [F] at hdif
  norm_num at hdif
  linarith

/-- Original exact capped Laplace second moment via the actual
exponential probability substitution and elementary primitives. -/
theorem cappedLaplace_integral {r : ℝ} (hr : 0≤r) :
    ∫ u in Ioo 0 1,cappedLaplace r u=1-(1+r)*Real.exp (-r) := by
  rw [←exp_probability_image,integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x _=>(exp_probability_derivative x).hasDerivWithinAt) exp_probability_inj.injOn]
  have he : (fun x : ℝ=>|Real.exp (-x)| • cappedLaplace r (1-Real.exp (-x)))=
      (fun x : ℝ=>min (x^2/2) (r^2/2)*Real.exp (-x)) := by
    funext x
    rw [abs_of_pos (Real.exp_pos _),smul_eq_mul,cappedLaplace,laplaceQuantileSq,
      show 1-(1-Real.exp (-x))=Real.exp (-x) by ring,Real.log_exp,neg_sq,mul_comm]
  rw [he]
  exact exp_cap_integral hr

/-- Literal equation (laplace-cap) for all probability masses, including
f=0 and f=1, and all nonnegative real clipping radii. -/
theorem laplace_cap {f r : ℝ} (hf0 : 0≤f) (hf1 : f≤1) (hr : 0≤r) :
    1-(1+r)*Real.exp (-r)-(1-f)*r^2/2≤∫ u in Ioo 0 f,laplaceQuantileSq u := by
  have hcap := cappedLaplace_integrable r
  have hd := integral_diff (μ:=(volume:Measure ℝ)) (f:=cappedLaplace r) measurableSet_Ioo hcap (Ioo_subset_Ioo_right hf1)
  have hset : Ioo (0:ℝ) 1\Ioo 0 f=Ico f 1 ∩ Ioi 0 := by
    ext u;change (0<u∧u<1)∧¬(0<u∧u<f)↔(f≤u∧u<1)∧0<u
    by_cases hu : 0<u <;> simp [hu,not_lt] <;> tauto
  rw [hset,cappedLaplace_integral hr] at hd
  have htail : (∫ u in Ico f 1∩Ioi 0,cappedLaplace r u)≤(1-f)*r^2/2 := by
    calc
      _ ≤ ∫ u in Ico f 1∩Ioi 0,(r^2/2) := by
        have hsub : Ico f 1∩Ioi 0⊆Ioo (0:ℝ) 1 := fun _ h=>⟨h.2,h.1.2⟩
        exact setIntegral_mono_on (hcap.mono_set hsub) (integrableOn_const (measure_ne_top_of_subset hsub (measure_ne_top_of_subset Ioo_subset_Icc_self isCompact_Icc.measure_ne_top)))
          (measurableSet_Ico.inter measurableSet_Ioi) (fun _ _=>min_le_right _ _)
      _ ≤ ∫ u in Ico f 1,(r^2/2) := by
        apply setIntegral_mono_set (integrableOn_const (measure_ne_top_of_subset Ico_subset_Icc_self isCompact_Icc.measure_ne_top))
        · exact ae_of_all _ (fun _=>by positivity)
        · exact inter_subset_left.eventuallyLE
      _ = _ := by rw [setIntegral_const,smul_eq_mul,measureReal_def,Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr hf1)];ring
  have hpre := setIntegral_mono_on (hcap.mono_set (Ioo_subset_Ioo_right hf1)) (laplaceQuantileSq_integrable.mono_set (Ioo_subset_Ioo_right hf1)) measurableSet_Ioo (fun _ _=>min_le_left _ _)
  linarith

end AcuteSets
