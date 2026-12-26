import R193.ActualSharpness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! Actual affine model bridge. Work in progress; named lemmas are separately
verified, no admitted final affine theorem. -/
namespace R193.Actual
open MeasureTheory Set Real Filter Topology
open scoped ENNReal

theorem conditional_affine_law (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν0 : ∀ᵐ w ∂ν, 0 ≤ w) {t c : ℝ} (hc : 0 < c)
    (hS : ∀ y ≥ 0, ν.real (Ioi (t+c*y)) = ν.real (Ioi t)*ν.real (Ioi y)) :
    Measure.map (fun w => (w-t)/c) (ν.restrict (Ioi t)) = ν (Ioi t) • ν := by
  have hmeas : Measurable (fun w : ℝ => (w-t)/c) := by fun_prop
  apply Measure.ext_of_Iic
  intro y
  rw [Measure.map_apply hmeas measurableSet_Iic,
    Measure.restrict_apply (hmeas measurableSet_Iic), Measure.smul_apply, smul_eq_mul]
  have he : ((fun w : ℝ => (w-t)/c) ⁻¹' Iic y) ∩ Ioi t =
      Iic (t+c*y) ∩ Ioi t := by
    ext w
    simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioi]
    rw [div_le_iff₀ hc]
    constructor <;> rintro ⟨h1,h2⟩ <;> exact ⟨by linarith,h2⟩
  rw [he]
  by_cases hy : y < 0
  · have hempty : Iic (t+c*y) ∩ Ioi t = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      have hcy := mul_neg_of_pos_of_neg hc hy
      have h1 : w ≤ t+c*y := hw.1
      have h2 : t < w := hw.2
      linarith
    have hz : ν (Iic y) = 0 := by
      rw [measure_zero_iff_ae_notMem]
      filter_upwards [hν0] with w hw
      exact not_le.mpr (hy.trans_le hw)
    rw [hempty, measure_empty, hz, mul_zero]
  · have hy0 := le_of_not_gt hy
    have hct : t ≤ t+c*y := by linarith [mul_nonneg hc.le hy0]
    have hset : Iic (t+c*y) ∩ Ioi t = Ioi t \ Ioi (t+c*y) := by
      ext w
      simp [and_comm]
    rw [hset, measure_diff (Ioi_subset_Ioi hct) measurableSet_Ioi.nullMeasurableSet (measure_ne_top ν _)]
    apply (ENNReal.toReal_eq_toReal
      (ne_top_of_le_ne_top (measure_ne_top ν _) tsub_le_self)
      (ENNReal.mul_ne_top (measure_ne_top ν _) (measure_ne_top ν _))).mp
    rw [ENNReal.toReal_sub_of_le (measure_mono (Ioi_subset_Ioi hct)) (measure_ne_top ν _),
      ENNReal.toReal_mul]
    change ν.real (Ioi t) - ν.real (Ioi (t+c*y)) =
      ν.real (Ioi t) * ν.real (Iic y)
    rw [hS y hy0, measureReal_Iic_of_survival]
    ring

theorem exponential_conditional_law {t : ℝ} (ht : 0 ≤ t) :
    Measure.map (fun w => (w-t)/1) (exponentialLaw.restrict (Ioi t)) =
      exponentialLaw (Ioi t) • exponentialLaw := by
  apply conditional_affine_law exponentialLaw
    (exponentialLaw_supported.mono fun _ hw => hw.le) zero_lt_one
  intro y hy
  simp_rw [exponentialLaw_survival, one_mul]
  exact (div_eq_iff (expSurv_pos t).ne').mp (expSurv_cond_eq ht hy) |>.trans (mul_comm _ _)

theorem simplex_conditional_law {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht0 : 0 ≤ t) (htn : t < (n:ℝ)) :
    Measure.map (fun w => (w-t)/(1-(1/(n:ℝ))*t)) ((simplexLaw n).restrict (Ioi t)) =
      (simplexLaw n) (Ioi t) • simplexLaw n := by
  letI := simplexLaw_probability hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hc : 0 < 1-(1/(n:ℝ))*t := by
    rw [show 1/(n:ℝ)*t=t/(n:ℝ) by ring]
    exact sub_pos.mpr ((div_lt_one hn').mpr htn)
  apply conditional_affine_law (simplexLaw n)
    ((simplexLaw_supported n).mono fun _ hw => hw.1.le) hc
  intro y hy
  simp_rw [simplexLaw_survival hn]
  have hst : 0 < simplexSurv n t := by
    rw [simplexSurv_eq ht0, max_eq_right (sub_nonneg.mpr ((div_le_one hn').mpr htn.le))]
    exact pow_pos (sub_pos.mpr ((div_lt_one hn').mpr htn)) _
  exact ((div_eq_iff hst.ne').mp (simplexSurv_cond_eq hn ht0 htn hy)).trans (mul_comm _ _)

/-- Actual conditional moment transform, valid for any real exponent q.
For integrable applications the both sides are actual Bochner integrals. -/
theorem conditional_affine_integral
    (ν : Measure ℝ) {t c : ℝ} (hc : 0 < c)
    (hlaw : Measure.map (fun w => (w-t)/c) (ν.restrict (Ioi t)) = ν (Ioi t) • ν)
    (g : ℝ → ℝ) (hg : Measurable g) :
    ∫ w in Ioi t, g ((w-t)/c) ∂ν = ν.real (Ioi t) * (∫ w, g w ∂ν) := by
  have hmeas : Measurable (fun w : ℝ => (w-t)/c) := by fun_prop
  rw [← integral_map hmeas.aemeasurable hg.aestronglyMeasurable, hlaw,
    integral_smul_measure]
  rfl



noncomputable def U (b w : ℝ) : ℝ := 1+2*b*w
noncomputable def J (ν : Measure ℝ) (b q : ℝ) : ℝ := ∫ w, (U b w)^q ∂ν

lemma U_ge_one {b w : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w) : 1 ≤ U b w := by
  unfold U
  nlinarith

lemma U_rpow_le {b B w q : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B)
    (hw : 0 ≤ w) (hq : 0 ≤ q) :
    (U b w)^q ≤ (1+2*B)^q * (1+w^q) := by
  have hB : 0 ≤ B := hb.trans hbB
  have hU : 0 ≤ U b w := (U_ge_one hb hw).trans' zero_le_one
  by_cases hw1 : w ≤ 1
  · have hlin : U b w ≤ 1+2*B := by
      unfold U
      nlinarith [mul_le_mul_of_nonneg_left hw1 hb]
    have h := Real.rpow_le_rpow hU hlin hq
    nlinarith [mul_nonneg (Real.rpow_nonneg (show 0 ≤ 1+2*B by positivity) q)
      (Real.rpow_nonneg hw q)]
  · have hw1' : 1 < w := lt_of_not_ge hw1
    have hlin : U b w ≤ (1+2*B)*w := by unfold U; nlinarith
    have h := Real.rpow_le_rpow hU hlin hq
    rw [Real.mul_rpow (by positivity : 0 ≤ 1+2*B) hw] at h
    nlinarith [Real.rpow_nonneg (show 0 ≤ 1+2*B by positivity) q]

lemma U_moment_integrable (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν0 : ∀ᵐ w ∂ν, 0 ≤ w)
    (hν : ∀ q : ℝ, 0 < q → Integrable (fun w : ℝ => w^q) ν)
    {b q : ℝ} (hb : 0 ≤ b) : Integrable (fun w => (U b w)^q) ν := by
  have hm : Measurable (fun w => (U b w)^q) := by unfold U; fun_prop
  by_cases hq : 0 < q
  · have hI := ((integrable_const (μ:=ν) (1:ℝ)).add (hν q hq)).const_mul ((1+2*b)^q)
    refine hI.mono' hm.aestronglyMeasurable ?_
    filter_upwards [hν0] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ((U_ge_one hb hw).trans' zero_le_one) q)]
    exact U_rpow_le hb le_rfl hw hq.le
  · refine (integrable_const (μ:=ν) (1:ℝ)).mono' hm.aestronglyMeasurable ?_
    filter_upwards [hν0] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ((U_ge_one hb hw).trans' zero_le_one) q)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (U_ge_one hb hw) (le_of_not_gt hq)

lemma U_deriv_le {b B w r : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B) (hw : 0 ≤ w) (hr : 0 < r) :
    ‖2*r*w*(U b w)^(r-1)‖ ≤ (2*r*(1+2*B)^r)*(1+w^(r+1)) := by
  have hB := hb.trans hbB
  have hU := U_ge_one hb hw
  have hU0 := hU.trans' zero_le_one
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity :
    0 ≤ 2*r*w*(U b w)^(r-1))]
  have hpow := Real.rpow_le_rpow_of_exponent_le hU (show r-1 ≤ r by linarith)
  by_cases hw1 : w ≤ 1
  · have hlin : U b w ≤ 1+2*B := by
      unfold U
      nlinarith [mul_le_mul_of_nonneg_left hw1 hb]
    have hpow2 := Real.rpow_le_rpow hU0 hlin hr.le
    calc
      _ ≤ 2*r*w*(1+2*B)^r := by gcongr; exact hpow.trans hpow2
      _ ≤ 2*r*1*(1+2*B)^r := by gcongr
      _ ≤ _ := by
        have hn : 0 ≤ (2*r*(1+2*B)^r)*w^(r+1) := by positivity
        nlinarith
  · have hw1' : 1 < w := lt_of_not_ge hw1
    have hlin : U b w ≤ (1+2*B)*w := by unfold U; nlinarith
    have hpow2 := Real.rpow_le_rpow hU0 hlin hr.le
    rw [Real.mul_rpow (by positivity : 0 ≤ 1+2*B) hw] at hpow2
    calc
      _ ≤ 2*r*w*((1+2*B)^r*w^r) := by gcongr; exact hpow.trans hpow2
      _ = (2*r*(1+2*B)^r)*w^(r+1) := by
        rw [Real.rpow_add_one (ne_of_gt (zero_lt_one.trans hw1'))]
        ring
      _ ≤ _ := by
        have hn : 0 ≤ 2*r*(1+2*B)^r := by positivity
        nlinarith

theorem J_hasDerivAt (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν0 : ∀ᵐ w ∂ν, 0 ≤ w)
    (hν : ∀ q : ℝ, 0 < q → Integrable (fun w : ℝ => w^q) ν)
    {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    Integrable (fun w => 2*r*w*(U b w)^(r-1)) ν ∧
      HasDerivAt (fun x => J ν x r) (∫ w, 2*r*w*(U b w)^(r-1) ∂ν) b := by
  let B : ℝ := 3*b/2
  let A : ℝ := 2*r*(1+2*B)^r
  have hBi := ((integrable_const (μ:=ν) (1:ℝ)).add (hν (r+1) (by linarith))).const_mul A
  have hball : ∀ x ∈ Metric.ball b (b/2), 0 < x ∧ x ≤ B := by
    intro x hx
    have hh := abs_lt.mp (by simpa [Metric.mem_ball, Real.dist_eq] using hx : |x-b| < b/2)
    dsimp [B]
    constructor <;> linarith
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=ν) (x₀:=b)
    (F:=fun x w => (U x w)^r) (F':=fun x w => 2*r*w*(U x w)^(r-1))
    (bound:=fun w => A*(1+w^(r+1))) (by positivity)
    (Eventually.of_forall (fun x => (by unfold U; fun_prop : Measurable (fun w => (U x w)^r)).aestronglyMeasurable))
    (U_moment_integrable ν hν0 hν hb.le)
    (by unfold U; fun_prop)
    (hν0.mono (fun w hw x hx => U_deriv_le (hball x hx).1.le (hball x hx).2 hw hr))
    hBi
    (hν0.mono (fun w hw x hx => by
      have hU := U_ge_one (hball x hx).1.le hw
      have hder : HasDerivAt (fun y => U y w) (2*w) x := by
        unfold U
        convert (HasDerivAt.const_add (1:ℝ) (((hasDerivAt_id x).const_mul (2:ℝ)).mul_const w)) using 1 <;>
          simp
      convert hder.rpow_const (p:=r) (Or.inl (ne_of_gt (zero_lt_one.trans_le hU))) using 1
      ring))

theorem J_derivative_relation (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν0 : ∀ᵐ w ∂ν, 0 ≤ w)
    (hν : ∀ q : ℝ, 0 < q → Integrable (fun w : ℝ => w^q) ν)
    {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    b * (∫ w, 2*r*w*(U b w)^(r-1) ∂ν) = r*(J ν b r-J ν b (r-1)) := by
  unfold J
  rw [← integral_const_mul, ← integral_sub (U_moment_integrable ν hν0 hν hb.le)
    (U_moment_integrable ν hν0 hν hb.le), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hν0] with w hw
  have hU : 0 < U b w := zero_lt_one.trans_le (U_ge_one hb.le hw)
  rw [show r = r-1+1 by ring, Real.rpow_add_one hU.ne']
  -- restore the exponent in the derivative instead of globally rewriting it
  have he : r - 1 + 1 - 1 = r-1 := by ring
  simp only [he]
  unfold U
  ring



/-- Exact model integration by parts (Stein identity), proved from the true
tail and density via layer cake rather than assumed for the affine calculus. -/
theorem J_stein_density
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν0 : ∀ᵐ w ∂ν, 0 ≤ w)
    (hν : ∀ q : ℝ, 0 < q → Integrable (fun w : ℝ => w^q) ν)
    {s : Set ℝ} {f : ℝ → ℝ} {θ : ℝ}
    (hs : MeasurableSet s) (hspos : s ⊆ Ioi 0)
    (hf : Measurable f) (hfnn : ∀ w ∈ s, 0 ≤ f w)
    (hθ : ∀ w ∈ s, 0 ≤ 1-θ*w)
    (hlaw : ν = densityLaw s f)
    (hS_in : ∀ w ∈ s, ν.real (Ioi w) = (1-θ*w)*f w)
    (hS_out : ∀ w > 0, w ∉ s → ν.real (Ioi w) = 0)
    {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    (1+r*θ)*J ν b r = 1+r*(2*b+θ)*J ν b (r-1) := by
  let g : ℝ → ℝ := fun w => 2*r*b*(U b w)^(r-1)
  have hgM : Measurable g := by dsimp [g, U]; fun_prop
  have hg_nn : ∀ w ≥ 0, 0 ≤ g w := by
    intro w hw
    have hU := U_ge_one hb.le hw
    dsimp [g]
    positivity
  have hcont (a : ℝ) : ContinuousOn g (Icc 0 a) := by
    have hbase : Continuous (U b) := by unfold U; fun_prop
    have hp : ContinuousOn (fun w => (U b w)^(r-1)) (Icc 0 a) :=
      hbase.continuousOn.rpow_const (fun w hw => Or.inl
        (ne_of_gt (zero_lt_one.trans_le (U_ge_one hb.le hw.1))))
    exact continuousOn_const.mul hp
  have hgI : ∀ a > 0, IntervalIntegrable g volume 0 a := fun a ha =>
    (hcont a).intervalIntegrable_of_Icc ha.le
  have hFTC {w : ℝ} (hw : 0 ≤ w) :
      (∫ a in (0:ℝ)..w, g a) = (U b w)^r-1 := by
    have hder : ∀ x ∈ Ioo 0 w, HasDerivAt (fun y => (U b y)^r) (g x) x := by
      intro x hx
      have hd : HasDerivAt (U b) (2*b) x := by
        unfold U
        convert HasDerivAt.const_add (1:ℝ) ((hasDerivAt_id x).const_mul (2*b)) using 1 <;> simp
      have h0:0 < U b x := zero_lt_one.trans_le (U_ge_one hb.le (show 0≤x from hx.1.le))
      convert hd.rpow_const (p:=r) (Or.inl h0.ne') using 1
      dsimp [g]
      ring
    by_cases hw0 : w=0
    · simp [hw0, U]
    · have hC : Continuous (fun w => (U b w)^r) :=
        (by unfold U; fun_prop : Continuous (U b)).rpow_const (fun _ => Or.inr hr.le)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hw hC.continuousOn hder
          (hgI w (lt_of_le_of_ne hw (Ne.symm hw0)))]
      simp [U]
  have hLC := lintegral_comp_eq_lintegral_meas_lt_mul ν hν0
    measurable_id.aemeasurable hgI
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun w hw => hg_nn w hw.le))
  have hleft : (∫⁻ w, ENNReal.ofReal (∫ a in (0:ℝ)..w, g a) ∂ν) =
      ∫⁻ w, ENNReal.ofReal ((U b w)^r-1) ∂ν := by
    apply lintegral_congr_ae
    filter_upwards [hν0] with w hw
    rw [hFTC hw]
  rw [hleft] at hLC
  have hright : (∫⁻ w in Ioi (0:ℝ), ν (Ioi w) * ENNReal.ofReal (g w)) =
      ∫⁻ w, ENNReal.ofReal ((1-θ*w)*g w) ∂ν := by
    -- Rewrite solely the receiver measure using its actual density.
    conv_rhs => rw [hlaw, densityLaw]
    rw [lintegral_withDensity_eq_lintegral_mul _
      hf.ennreal_ofReal ((by fun_prop : Measurable (fun w : ℝ => (1-θ*w)*g w)).ennreal_ofReal)]
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator hs]
    apply lintegral_congr
    intro w
    by_cases hws : w ∈ s
    · have hw : 0 < w := hspos hws
      rw [indicator_of_mem (hspos hws), indicator_of_mem hws]
      simp only [Pi.mul_apply]
      have htail := hS_in w hws
      rw [← ENNReal.ofReal_toReal (measure_ne_top ν (Ioi w))]
      change ENNReal.ofReal (ν.real (Ioi w)) * ENNReal.ofReal (g w) = _
      rw [htail, ← ENNReal.ofReal_mul (mul_nonneg (hθ w hws) (hfnn w hws)),
          ← ENNReal.ofReal_mul (hfnn w hws)]
      ring_nf
    · rw [indicator_of_notMem hws]
      by_cases hw : w ∈ Ioi (0:ℝ)
      · rw [indicator_of_mem hw]
        have htail := hS_out w hw hws
        rw [← ENNReal.ofReal_toReal (measure_ne_top ν (Ioi w))]
        change ENNReal.ofReal (ν.real (Ioi w)) * ENNReal.ofReal (g w) = 0
        simp [htail]
      · rw [indicator_of_notMem hw]
  change (∫⁻ w, ENNReal.ofReal ((U b w)^r-1) ∂ν) =
    (∫⁻ w in Ioi (0:ℝ), ν (Ioi w) * ENNReal.ofReal (g w)) at hLC
  rw [hright] at hLC
  have hi1 : Integrable (fun w => (U b w)^r-1) ν :=
    (U_moment_integrable ν hν0 hν hb.le).sub (integrable_const 1)
  have hnn1 : ∀ᵐ w ∂ν, 0 ≤ (U b w)^r-1 :=
    hν0.mono (fun w hw => sub_nonneg.mpr (Real.one_le_rpow (U_ge_one hb.le hw) hr.le))
  have hi2a : Integrable g ν :=
    (U_moment_integrable ν hν0 hν hb.le).const_mul (2*r*b)
  have hi2b : Integrable (fun w => 2*r*w*(U b w)^(r-1)) ν :=
    (J_hasDerivAt ν hν0 hν hb hr).1
  have hform : (fun w => (1-θ*w)*g w) = fun w => g w - θ*b*(2*r*w*(U b w)^(r-1)) := by
    ext w
    dsimp [g]
    ring
  have hi2 : Integrable (fun w => (1-θ*w)*g w) ν := by
    rw [hform]
    exact hi2a.sub (hi2b.const_mul (θ*b))
  have hnn2 : ∀ᵐ w ∂ν, 0 ≤ (1-θ*w)*g w := by
    have hs_ae : ∀ᵐ w ∂ν, w ∈ s := by rw [hlaw]; exact densityLaw_ae_support hs
    filter_upwards [hs_ae,hν0] with w hws hw
    exact mul_nonneg (hθ w hws) (hg_nn w hw)
  rw [← ofReal_integral_eq_lintegral_ofReal hi1 hnn1,
      ← ofReal_integral_eq_lintegral_ofReal hi2 hnn2] at hLC
  have hreal : (∫ w, (U b w)^r-1 ∂ν) = ∫ w, (1-θ*w)*g w ∂ν := by
    have h1 := integral_nonneg_of_ae hnn1
    have h2 := integral_nonneg_of_ae hnn2
    exact le_antisymm ((ENNReal.ofReal_le_ofReal_iff h2).mp hLC.le)
      ((ENNReal.ofReal_le_ofReal_iff h1).mp hLC.ge)
  rw [integral_sub (U_moment_integrable ν hν0 hν hb.le) (integrable_const 1),
      integral_const, measureReal_univ_eq_one, smul_eq_mul, one_mul, hform,
      integral_sub hi2a (hi2b.const_mul (θ*b)), integral_const_mul] at hreal
  have hJ := J_derivative_relation ν hν0 hν hb hr
  rw [integral_const_mul] at hreal
  change J ν b r - 1 = 2*r*b*J ν b (r-1) - θ*b*(∫ w, 2*r*w*(U b w)^(r-1) ∂ν) at hreal
  nlinarith [congrArg (fun z : ℝ => θ*z) hJ]



lemma exponential_all_positive_moments : ∀ q : ℝ, 0 < q →
    Integrable (fun w : ℝ => w^q) exponentialLaw :=
  fun q hq => exponentialLaw_moment_integrable (by linarith)

lemma simplex_all_positive_moments (n : ℕ) : ∀ q : ℝ, 0 < q →
    Integrable (fun w : ℝ => w^q) (simplexLaw n) :=
  fun q hq => simplexLaw_moment_integrable hq

theorem J_stein_exponential {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    (1+r*0)*J exponentialLaw b r = 1+r*(2*b+0)*J exponentialLaw b (r-1) := by
  apply J_stein_density exponentialLaw
    (exponentialLaw_supported.mono fun _ hw => hw.le) exponential_all_positive_moments
    (s:=Ioi 0) (f:=expPdf) measurableSet_Ioi Subset.rfl expPdf_meas
    (fun w _ => (Real.exp_pos (-w)).le) (by intro w hw; norm_num) rfl ?_ ?_ hb hr
  · intro w hw
    rw [exponentialLaw_survival, expSurv_eq (show 0≤w from hw.le)]
    simp [expPdf]
  · exact fun _ hw hn => (hn hw).elim

theorem J_stein_simplex {n : ℕ} (hn : 1 ≤ n) {b r : ℝ}
    (hb : 0 < b) (hr : 0 < r) :
    (1+r*(1/(n:ℝ)))*J (simplexLaw n) b r = 1+r*(2*b+1/(n:ℝ))*J (simplexLaw n) b (r-1) := by
  letI := simplexLaw_probability hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  apply J_stein_density (simplexLaw n)
    ((simplexLaw_supported n).mono fun _ hw => hw.1.le) (simplex_all_positive_moments n)
    (s:=Ioc 0 (n:ℝ)) (f:=simplexPdf n) measurableSet_Ioc Ioc_subset_Ioi_self
    (simplexPdf_meas n) (fun w _ => simplexPdf_nn n w) ?_ rfl ?_ ?_ hb hr
  · intro w hw
    rw [show 1/(n:ℝ)*w=w/(n:ℝ) by ring]
    exact sub_nonneg.mpr ((div_le_one hn').mpr hw.2)
  · intro w hw
    rw [simplexLaw_survival hn, simplexSurv_eq hw.1.le, simplexPdf_eq hn hw.2,
      max_eq_right (sub_nonneg.mpr ((div_le_one hn').mpr hw.2)),
      show 1/(n:ℝ)*w=w/(n:ℝ) by ring, ← pow_succ']
    congr 1
    omega
  · intro w hw hnot
    have hgt : (n:ℝ) < w := by
      by_contra hh
      exact hnot ⟨hw, le_of_not_gt hh⟩
    rw [simplexLaw_survival hn, simplexSurv_eq hw.le,
      max_eq_left (sub_nonpos.mpr ((one_le_div hn').mpr hgt.le))]
    exact zero_pow (by omega)

noncomputable def clockS (θ b : ℝ) : ℝ :=
  if θ=0 then Real.exp (-1/b) else (b/(b+θ))^(1/θ)
noncomputable def clockP (θ b : ℝ) : ℝ := 1-clockS θ b
noncomputable def clockD (θ b : ℝ) : ℝ := b-clockS θ b/clockP θ b
noncomputable def clockM (ν : Measure ℝ) (θ r b : ℝ) : ℝ :=
  clockP θ b ^ r * (clockP θ b + clockS θ b*J ν b r)

lemma clockS_pos_lt_one {θ b : ℝ} (hθ : 0 ≤ θ) (hb : 0 < b) :
    0 < clockS θ b ∧ clockS θ b < 1 := by
  unfold clockS
  split_ifs with hz
  · exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hb)⟩
  · have hθ0 : 0 < θ := lt_of_le_of_ne hθ (Ne.symm hz)
    have hbt : 0 < b+θ := by linarith
    have hr : 0 < b/(b+θ) := div_pos hb hbt
    have hr1 : b/(b+θ) < 1 := (div_lt_one hbt).mpr (by linarith)
    exact ⟨Real.rpow_pos_of_pos hr _, Real.rpow_lt_one hr.le hr1 (by positivity)⟩

lemma clockP_pos {θ b : ℝ} (hθ : 0 ≤ θ) (hb : 0 < b) : 0 < clockP θ b :=
  sub_pos.mpr (clockS_pos_lt_one hθ hb).2

theorem clockD_nonneg {θ b : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hb : 0 < b) :
    0 ≤ clockD θ b := by
  by_cases h : θ=0
  · subst θ
    simpa [clockD,clockS,clockP,D_exp,c_exp] using D_exp_nonneg hb
  · simpa [clockD,clockS,clockP,D_simp,c_simp,h] using
      D_simp_nonneg (lt_of_le_of_ne hθ0 (Ne.symm h)) hθ1 hb

theorem clockD_mono {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) : MonotoneOn (clockD θ) (Ioi 0) := by
  by_cases h : θ=0
  · subst θ
    have he : clockD 0 = D_exp := by funext b; simp [clockD,clockS,clockP,D_exp,c_exp]
    rw [he]
    exact D_exp_monotoneOn
  · have he : clockD θ = D_simp θ := by funext b; simp [clockD,clockS,clockP,D_simp,c_simp,h]
    rw [he]
    exact D_simp_monotoneOn (lt_of_le_of_ne hθ0 (Ne.symm h)) hθ1

theorem clockS_hasDerivAt {θ b : ℝ} (hθ : 0 ≤ θ) (hb : 0 < b) :
    HasDerivAt (clockS θ) (clockS θ b/(b*(b+θ))) b := by
  have hbt : 0 < b+θ := by linarith
  by_cases h : θ=0
  · subst θ
    rw [show clockS 0 = (fun x : ℝ => Real.exp (-1/x)) by funext x; simp [clockS]]
    simp only [add_zero]
    have hd : HasDerivAt (fun s : ℝ => -1 / s) (1/b^2) b := by
      simpa [div_eq_mul_inv] using (hasDerivAt_inv hb.ne').const_mul (-1:ℝ)
    convert (Real.hasDerivAt_exp (-1/b)).comp b hd using 1
    rw [pow_two]; ring
  · rw [show clockS θ = (fun x : ℝ => (x/(x+θ))^(1/θ)) by funext x; simp [clockS,h]]
    have hratio_pos : 0 < b/(b+θ) := div_pos hb hbt
    have hrat : HasDerivAt (fun s : ℝ => s/(s+θ)) (θ/(b+θ)^2) b := by
      convert (hasDerivAt_id b).div ((hasDerivAt_id b).add_const θ) hbt.ne' using 1
      field_simp
    convert hrat.rpow_const (p:=1/θ) (Or.inl hratio_pos.ne') using 1
    have hsplit : (b/(b+θ))^(1/θ-1)*(b/(b+θ)) = (b/(b+θ))^(1/θ) := by
      rw [← Real.rpow_add_one hratio_pos.ne']
      congr 1; ring
    dsimp only
    rw [← hsplit]
    field_simp [hb.ne',hbt.ne',h]
    ring



theorem clockM_hasDerivAt (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν0 : ∀ᵐ w ∂ν, 0 ≤ w)
    (hν : ∀ q : ℝ, 0 < q → Integrable (fun w : ℝ => w^q) ν)
    {θ b r : ℝ} (hθ : 0 ≤ θ) (hb : 0 < b) (hr : 0 < r)
    (hstein : (1+r*θ)*J ν b r = 1+r*(2*b+θ)*J ν b (r-1)) :
    HasDerivAt (clockM ν θ r)
      (r * (clockP θ b)^r * (-(clockS θ b)/(b*(b+θ))) *
        (1-b*J ν b (r-1)-clockD θ b*J ν b r)) b := by
  let s := clockS θ b
  let p := clockP θ b
  let B := b*(b+θ)
  let j := J ν b r
  let j0 := J ν b (r-1)
  let I := ∫ w, 2*r*w*(U b w)^(r-1) ∂ν
  have hB : 0 < B := by dsimp [B]; positivity
  have hp : 0 < p := clockP_pos hθ hb
  have hS : HasDerivAt (clockS θ) (s/B) b := clockS_hasDerivAt hθ hb
  have hP : HasDerivAt (clockP θ) (-s/B) b := by
    simpa [clockP,neg_div] using (hasDerivAt_const b (1:ℝ)).sub hS
  have hJ : HasDerivAt (fun x => J ν x r) I b := (J_hasDerivAt ν hν0 hν hb hr).2
  have hm := (hP.rpow_const (p:=r) (Or.inl hp.ne')).mul (hP.add (hS.mul hJ))
  have hpp : p^(r-1)*p=p^r := by
    rw [← Real.rpow_add_one hp.ne']
    congr 1; ring
  have hfact :
      (-s/B*r*p^(r-1))*(p+s*j) + p^r*(-s/B+(s/B*j+s*I)) =
        (-s/B)*p^r*(r*(1+s/p*j)+1-j-B*I) := by
    rw [← hpp]
    field_simp [hB.ne',hp.ne']
    ring
  have hJI : b*I = r*(j-j0) := J_derivative_relation ν hν0 hν hb hr
  have hBI : B*I = (b+θ)*r*(j-j0) := by
    dsimp [B]
    rw [show b*(b+θ)*I=(b+θ)*(b*I) by ring,hJI]
    ring
  have hbracket :
      r*(1+s/p*j)+1-j-B*I = r*(1-b*j0-clockD θ b*j) := by
    rw [hBI]
    have hD : clockD θ b=b-s/p := rfl
    rw [hD]
    change (1+r*θ)*j = 1+r*(2*b+θ)*j0 at hstein
    linear_combination -hstein
  have hd : HasDerivAt (clockM ν θ r)
      ((-s/B*r*p^(r-1))*(p+s*j) + p^r*(-s/B+(s/B*j+s*I))) b := hm
  rw [hfact,hbracket] at hd
  convert hd using 1
  dsimp [p,s,B,j,j0]
  ring

lemma J_nonneg (ν : Measure ℝ) (hν0 : ∀ᵐ w ∂ν, 0 ≤ w)
    {b q : ℝ} (hb : 0 ≤ b) : 0 ≤ J ν b q := by
  unfold J
  exact integral_nonneg_of_ae (hν0.mono (fun w hw =>
    Real.rpow_nonneg ((U_ge_one hb hw).trans' zero_le_one) _))

lemma J_b_mono (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν0 : ∀ᵐ w ∂ν, 0 ≤ w)
    (hν : ∀ q : ℝ, 0 < q → Integrable (fun w : ℝ => w^q) ν)
    {r : ℝ} (hr : 0 < r) :
    MonotoneOn (fun b => J ν b r) (Ioi 0) := by
  intro a ha b hb hab
  unfold J
  apply integral_mono_ae (U_moment_integrable ν hν0 hν (show 0<a from ha).le)
    (U_moment_integrable ν hν0 hν (show 0<b from hb).le)
  filter_upwards [hν0] with w hw
  exact Real.rpow_le_rpow ((U_ge_one (show 0<a from ha).le hw).trans' zero_le_one)
    (by unfold U; nlinarith) hr.le

lemma bJ_mono (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν0 : ∀ᵐ w ∂ν, 0 ≤ w)
    (hν : ∀ q : ℝ, 0 < q → Integrable (fun w : ℝ => w^q) ν)
    {r : ℝ} (hr : 0 < r) :
    MonotoneOn (fun b => b*J ν b (r-1)) (Ioi 0) := by
  intro a ha b hb hab
  unfold J
  dsimp only
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_mono_ae
    ((U_moment_integrable ν hν0 hν (show 0<a from ha).le).const_mul a)
    ((U_moment_integrable ν hν0 hν (show 0<b from hb).le).const_mul b)
  filter_upwards [hν0] with w hw
  rcases hab.eq_or_lt with he | he
  · rw [he]
  · exact (first_term_strictMonoOn hw hr ha hb he).le

theorem clock_bracket_antitone (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν0 : ∀ᵐ w ∂ν, 0 ≤ w)
    (hν : ∀ q : ℝ, 0 < q → Integrable (fun w : ℝ => w^q) ν)
    {θ r : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hr : 0 < r) :
    AntitoneOn (fun b => 1-b*J ν b (r-1)-clockD θ b*J ν b r) (Ioi 0) := by
  intro a ha b hb hab
  have h1 := bJ_mono ν hν0 hν hr ha hb hab
  have h2 := J_b_mono ν hν0 hν hr ha hb hab
  have h3 := clockD_mono hθ0 hθ1 ha hb hab
  have h4 := mul_le_mul h3 h2 (J_nonneg ν hν0 (show 0<a from ha).le)
    (clockD_nonneg hθ0 hθ1 (show 0<b from hb))
  dsimp only at h1 h4 ⊢
  linarith

/-- A genuinely differentiable function on the positive ray whose derivative
can change sign only from negative to positive is bounded by its two
endpoint limits, when both are finite. -/
theorem no_interior_max_positive_ray {F : ℝ → ℝ} {L0 Ltop : ℝ}
    (hF : DifferentiableOn ℝ F (Ioi 0))
    (hsign : ∀ a ∈ Ioi (0:ℝ), ∀ b ∈ Ioi (0:ℝ),
      a<b → 0 ≤ deriv F a → 0 ≤ deriv F b)
    (h0 : Tendsto F (𝓝[>] (0:ℝ)) (𝓝 L0)) (htop : Tendsto F atTop (𝓝 Ltop))
    {x : ℝ} (hx : 0 < x) : F x ≤ max L0 Ltop := by
  by_contra hn
  have hgt : max L0 Ltop < F x := lt_of_not_ge hn
  have hz := h0.eventually (eventually_lt_nhds ((le_max_left _ _).trans_lt hgt))
  have hlt : ∀ᶠ t in 𝓝[>] (0:ℝ), t < x :=
    (eventually_lt_nhds hx).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  obtain ⟨a,⟨ha,hax⟩,hFa⟩ := ((hpos.and hlt).and hz).exists
  -- choose a point near the other endpoint
  have hfar := htop.eventually (eventually_lt_nhds ((le_max_right _ _).trans_lt hgt))
  obtain ⟨d,hxd,hFd⟩ := ((eventually_gt_atTop x).and hfar).exists
  have hI : Icc a d ⊆ Ioi (0:ℝ) := fun t ht => lt_of_lt_of_le ha ht.1
  have hJ : Ioo a d ⊆ Ioi (0:ℝ) := Ioo_subset_Icc_self.trans hI
  have hmax := endpoint_max_of_sign_change (hF.continuousOn.mono hI) (hF.mono hJ)
    (fun t ht u hu htu ht0 => hsign t (hJ ht) u (hJ hu) htu ht0)
    x ⟨hax.le,hxd.le⟩
  exact (not_lt_of_ge hmax) (max_lt hFa hFd)



theorem J_zero_limit (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν0 : ∀ᵐ w ∂ν, 0 ≤ w) {r : ℝ} (hr : 0 < r)
    (hνr : Integrable (fun w : ℝ => w^r) ν) :
    Tendsto (fun b => J ν b r) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  let A : ℝ := 3^r
  have hi : Integrable (fun w : ℝ => A*(1+w^r)) ν :=
    ((integrable_const (μ:=ν) (1:ℝ)).add hνr).const_mul A
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ:=ν) (l:=𝓝[>] (0:ℝ)) (F:=fun b w => (U b w)^r) (f:=fun _ => (1:ℝ))
    (fun w => A*(1+w^r))
    (Eventually.of_forall fun b => (by unfold U; fun_prop : Measurable (fun w => (U b w)^r)).aestronglyMeasurable)
    ?_ hi ?_
  · simp only [integral_const,measureReal_univ_eq_one,smul_eq_mul,mul_one] at h
    exact h
  · have hsmall : ∀ᶠ b in 𝓝[>] (0:ℝ), b < 1 :=
      (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin,hsmall] with b hb hb1
    filter_upwards [hν0] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ((U_ge_one (show 0<b from hb).le hw).trans' zero_le_one) _)]
    simpa only [A, mul_one, show (1:ℝ)+2=3 by norm_num] using U_rpow_le (show 0≤b from (show 0<b from hb).le) hb1.le hw hr.le
  · apply Eventually.of_forall
    intro w
    have hcont : Continuous (fun b => (U b w)^r) :=
      (by unfold U; fun_prop : Continuous (fun b => U b w)).rpow_const (fun _ => Or.inr hr.le)
    have ht : Tendsto (fun b => (U b w)^r) (𝓝[>] (0:ℝ)) (𝓝 ((U 0 w)^r)) :=
      (hcont.continuousAt (x:=(0:ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    simpa [U] using ht

theorem J_rescaled_top_limit (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν0 : ∀ᵐ w ∂ν, 0 ≤ w) {r : ℝ} (hr : 0 < r)
    (hνr : Integrable (fun w : ℝ => w^r) ν) :
    Tendsto (fun b => J ν b r/b^r) atTop (𝓝 ((2:ℝ)^r * ∫ w, w^r ∂ν)) := by
  let A : ℝ := 3^r
  have hi : Integrable (fun w : ℝ => A*(1+w^r)) ν :=
    ((integrable_const (μ:=ν) (1:ℝ)).add hνr).const_mul A
  have h := tendsto_integral_filter_of_dominated_convergence
    (μ:=ν) (l:=atTop) (F:=fun b w => (1/b+2*w)^r) (f:=fun w => (2*w)^r)
    (fun w => A*(1+w^r))
    (Eventually.of_forall fun b => (by fun_prop : Measurable (fun w : ℝ => (1/b+2*w)^r)).aestronglyMeasurable)
    ?_ hi ?_
  · have hlim : (∫ w : ℝ, (2*w)^r ∂ν) = 2^r*(∫ w, w^r ∂ν) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [hν0] with w hw
      exact Real.mul_rpow (by norm_num) hw
    rw [hlim] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
    unfold J
    rw [← integral_div]
    apply integral_congr_ae
    filter_upwards [hν0] with w hw
    rw [← Real.div_rpow ((U_ge_one hb.le hw).trans' zero_le_one) hb.le]
    congr 1
    unfold U
    field_simp
    ring
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with b hb
    have hb0 : 0 < b := zero_lt_one.trans_le hb
    have hb1 : 1/b ≤ 1 := (div_le_one hb0).mpr hb
    filter_upwards [hν0] with w hw
    have hbase : 0 ≤ 1/b+2*w := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hbase _)]
    by_cases hw1 : w ≤ 1
    · have hle : 1/b+2*w ≤ 3 := by linarith
      have h := Real.rpow_le_rpow hbase hle hr.le
      dsimp [A]
      nlinarith [mul_nonneg (Real.rpow_nonneg (by norm_num : (0:ℝ)≤3) r) (Real.rpow_nonneg hw r)]
    · have hle : 1/b+2*w ≤ 3*w := by linarith
      have h := Real.rpow_le_rpow hbase hle hr.le
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) hw] at h
      dsimp [A]
      linarith [Real.rpow_nonneg (by norm_num : (0:ℝ)≤3) r]
  · exact Eventually.of_forall (fun w => by
      have ht : Tendsto (fun b : ℝ => 1/b+2*w) atTop (𝓝 (2*w)) := by
        simpa [one_div] using (tendsto_inv_atTop_zero (𝕜:=ℝ)).add tendsto_const_nhds
      exact (Real.continuousAt_rpow_const (2*w) r (Or.inr hr.le)).tendsto.comp ht)

theorem clockS_zero_limit {θ : ℝ} (hθ : 0 ≤ θ) :
    Tendsto (clockS θ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  by_cases ht : θ=0
  · subst θ
    rw [show clockS 0 = (fun b : ℝ => Real.exp (-1/b)) by funext b; simp [clockS]]
    have hi : Tendsto (fun b : ℝ => -1/b) (𝓝[>] 0) atBot := by
      simpa [div_eq_mul_inv, Function.comp_def] using (tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero (𝕜:=ℝ)))
    exact Real.tendsto_exp_atBot.comp hi
  · have hθp : 0 < θ := lt_of_le_of_ne hθ (Ne.symm ht)
    rw [show clockS θ = (fun b : ℝ => (b/(b+θ))^(1/θ)) by funext b; simp [clockS,ht]]
    have hcont : ContinuousAt (fun b : ℝ => b/(b+θ)) 0 :=
      continuous_id.continuousAt.div (continuous_id.add continuous_const).continuousAt (by simpa using ht)
    have hi : Tendsto (fun b : ℝ => b/(b+θ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have h := (Real.continuousAt_rpow_const 0 (1/θ) (Or.inr (by positivity))).tendsto.comp hi
    rw [Real.zero_rpow (ne_of_gt (by positivity : (1/θ:ℝ)>0))] at h
    exact h

lemma expSurvClockTime {b : ℝ} (hb : 0 < b) :
    expSurv (1/(b+0)) = clockS 0 b := by
  rw [expSurv_eq (by positivity : 0 ≤ 1/(b+0))]
  simp [clockS]
  congr 1; ring

lemma simplexClockTime_lt {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : 0 < b) :
    1/(b+1/(n:ℝ)) < (n:ℝ) := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hbt : 0 < b+1/(n:ℝ) := by positivity
  rw [div_lt_iff₀ hbt]
  have hx : (n:ℝ)*(b+1/(n:ℝ)) = n*b+1 := by field_simp; ring
  rw [hx]
  nlinarith

lemma simplexSurvClockTime {n : ℕ} (hn : 1 ≤ n) {b : ℝ} (hb : 0 < b) :
    simplexSurv n (1/(b+1/(n:ℝ))) = clockS (1/(n:ℝ)) b := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hθ : 0 < 1/(n:ℝ) := by positivity
  have hbt : 0 < b+1/(n:ℝ) := by positivity
  have harg : 1 - (1/(b+1/(n:ℝ)))/(n:ℝ) = b/(b+1/(n:ℝ)) := by
    field_simp [hn'.ne',hbt.ne']; ring
  rw [simplexSurv_eq (by positivity), harg, max_eq_right (by positivity), clockS,
      if_neg hθ.ne', show 1/(1/(n:ℝ))=(n:ℝ) by field_simp, Real.rpow_natCast]

theorem clockTime_top_limit (θ : ℝ) :
    Tendsto (fun b : ℝ => 1/(b+θ)) atTop (𝓝[>] (0:ℝ)) := by
  have h := (tendsto_inv_atTop_zero (𝕜:=ℝ)).comp (tendsto_atTop_add_const_right atTop θ tendsto_id)
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa [Function.comp_def,one_div] using h)
  filter_upwards [eventually_gt_atTop (-θ)] with b hb
  exact one_div_pos.mpr (show 0 < b+θ by linarith)

theorem clockP_limits_of_cdf_ratio {θ : ℝ} {F : ℝ → ℝ}
    (hF : Tendsto (fun t => F t/t) (𝓝[>] (0:ℝ)) (𝓝 1))
    (heq : ∀ b > 0, clockP θ b = F (1/(b+θ))) :
    Tendsto (clockP θ) atTop (𝓝 0) ∧
      Tendsto (fun b => b*clockP θ b) atTop (𝓝 1) := by
  have ht := clockTime_top_limit θ
  have ht0 := ht.mono_right nhdsWithin_le_nhds
  have hratio : Tendsto (fun b : ℝ => clockP θ b/(1/(b+θ))) atTop (𝓝 1) := by
    apply (hF.comp ht).congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
    simp [Function.comp_def,heq b hb]
  have hpt : Tendsto (clockP θ) atTop (𝓝 0) := by
    apply (by simpa using hratio.mul ht0 : Tendsto (fun b : ℝ =>
      clockP θ b/(1/(b+θ))*(1/(b+θ))) atTop (𝓝 0)).congr'
    filter_upwards [eventually_gt_atTop (-θ)] with b hb
    field_simp [show b+θ ≠ 0 by linarith]
  have hbt : Tendsto (fun b : ℝ => b*(1/(b+θ))) atTop (𝓝 1) := by
    have hone : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have htheta : Tendsto (fun _ : ℝ => θ) atTop (𝓝 θ) := tendsto_const_nhds
    have h := hone.sub (htheta.mul ht0)
    apply (by simpa using h : Tendsto (fun b : ℝ => 1-θ*(1/(b+θ))) atTop (𝓝 1)).congr'
    filter_upwards [eventually_gt_atTop (-θ)] with b hb
    field_simp [show b+θ ≠ 0 by linarith]
  refine ⟨hpt,?_⟩
  apply (by simpa using hratio.mul hbt : Tendsto (fun b : ℝ =>
      clockP θ b/(1/(b+θ))*(b*(1/(b+θ)))) atTop (𝓝 1)).congr'
  filter_upwards [eventually_gt_atTop (-θ)] with b hb
  field_simp [show b+θ ≠ 0 by linarith]
  ring



theorem clockM_zero_limit (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν0 : ∀ᵐ w ∂ν, 0 ≤ w) {θ r : ℝ} (hθ : 0≤θ) (hr : 0<r)
    (hi : Integrable (fun w : ℝ => w^r) ν) :
    Tendsto (clockM ν θ r) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have hS := clockS_zero_limit hθ
  have hP : Tendsto (clockP θ) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have hone : Tendsto (fun _ : ℝ => (1:ℝ)) (𝓝[>] (0:ℝ)) (𝓝 1) := tendsto_const_nhds
    simpa [clockP] using hone.sub hS
  have hPr : Tendsto (fun b => clockP θ b ^ r) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa using hP.rpow tendsto_const_nhds (Or.inr hr)
  have hJ := J_zero_limit ν hν0 hr hi
  simpa [clockM] using hPr.mul (hP.add (hS.mul hJ))

theorem clockM_top_limit (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν0 : ∀ᵐ w ∂ν, 0 ≤ w) {θ r : ℝ} (hθ : 0≤θ) (hr : 0<r)
    (hi : Integrable (fun w : ℝ => w^r) ν)
    (hp : Tendsto (clockP θ) atTop (𝓝 0))
    (hbp : Tendsto (fun b => b*clockP θ b) atTop (𝓝 1)) :
    Tendsto (clockM ν θ r) atTop (𝓝 ((2:ℝ)^r * ∫ w, w^r ∂ν)) := by
  have hS : Tendsto (clockS θ) atTop (𝓝 1) := by
    have heq : clockS θ = fun b => 1-clockP θ b := by funext b; simp [clockP]
    rw [heq]
    have hone : Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa using hone.sub hp
  have hpr : Tendsto (fun b => clockP θ b^r) atTop (𝓝 0) := by
    have h := hp.rpow tendsto_const_nhds (Or.inr hr)
    rwa [Real.zero_rpow hr.ne'] at h
  have hbpr : Tendsto (fun b => (b*clockP θ b)^r) atTop (𝓝 1) := by
    simpa using hbp.rpow tendsto_const_nhds (Or.inr hr)
  have hJ := J_rescaled_top_limit ν hν0 hr hi
  have H := (hpr.mul hp).add ((hS.mul hbpr).mul hJ)
  apply (by simpa using H : Tendsto (fun b => clockP θ b^r*clockP θ b +
    clockS θ b*(b*clockP θ b)^r*(J ν b r/b^r)) atTop
      (𝓝 ((2:ℝ)^r * ∫ w, w^r ∂ν))).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with b hb
  rw [Real.mul_rpow hb.le (clockP_pos hθ hb).le, clockM]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos hb r)]
  ring

theorem clockM_upper
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν0 : ∀ᵐ w ∂ν, 0 ≤ w)
    (hν : ∀ q : ℝ, 0 < q → Integrable (fun w : ℝ => w^q) ν)
    {θ r : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hr : 0<r)
    (hstein : ∀ b > 0, (1+r*θ)*J ν b r = 1+r*(2*b+θ)*J ν b (r-1))
    (hp : Tendsto (clockP θ) atTop (𝓝 0))
    (hbp : Tendsto (fun b => b*clockP θ b) atTop (𝓝 1))
    {b : ℝ} (hb : 0<b) :
    clockM ν θ r b ≤ max 1 ((2:ℝ)^r * ∫ w, w^r ∂ν) := by
  have hd := fun b hb => clockM_hasDerivAt ν hν0 hν hθ0 hb hr (hstein b hb)
  apply no_interior_max_positive_ray (fun b hb => (hd b hb).differentiableAt.differentiableWithinAt)
    ?_ (clockM_zero_limit ν hν0 hθ0 hr (hν r hr))
    (clockM_top_limit ν hν0 hθ0 hr (hν r hr) hp hbp) hb
  intro a ha b hb hab
  rw [(hd a ha).deriv, (hd b hb).deriv]
  let G := fun b => 1-b*J ν b (r-1)-clockD θ b*J ν b r
  let c := fun b => r*(clockP θ b)^r*(-clockS θ b/(b*(b+θ)))
  have hc : ∀ b > 0, c b < 0 := by
    intro b hb
    dsimp [c]
    exact mul_neg_of_pos_of_neg (mul_pos hr (Real.rpow_pos_of_pos (clockP_pos hθ0 hb) _))
      (div_neg_of_neg_of_pos (neg_neg_of_pos (clockS_pos_lt_one hθ0 hb).1) (by positivity))
  change 0 ≤ c a * G a → 0 ≤ c b * G b
  intro haG
  have hGa : G a ≤ 0 := by
    by_contra hn
    exact (not_lt_of_ge haG) (mul_neg_of_neg_of_pos (hc a ha) (lt_of_not_ge hn))
  have hGb : G b ≤ 0 :=
    (clock_bracket_antitone ν hν0 hν hθ0 hθ1 hr ha hb hab.le).trans hGa
  exact mul_nonneg_of_nonpos_of_nonpos (hc b hb).le hGb

theorem clockM_exponential_upper {r b : ℝ} (hr : 0<r) (hb : 0<b) :
    clockM exponentialLaw 0 r b ≤ max 1 ((2:ℝ)^r*expMoment r) := by
  obtain ⟨hp,hbp⟩ := clockP_limits_of_cdf_ratio (θ:=0) exp_sublevel_ratio_tendsto_one
    (fun b hb => by unfold clockP; rw [expSurvClockTime hb])
  rw [← exponentialLaw_moment (show -1<r by linarith)]
  exact clockM_upper exponentialLaw (exponentialLaw_supported.mono fun _ h => h.le)
    exponential_all_positive_moments le_rfl (by norm_num) hr
    (fun b hb => J_stein_exponential hb hr) hp hbp hb

theorem clockM_simplex_upper {n : ℕ} (hn : 1 ≤ n) {r b : ℝ} (hr : 0<r) (hb : 0<b) :
    clockM (simplexLaw n) (1/(n:ℝ)) r b ≤ max 1 ((2:ℝ)^r*simplexMoment n r) := by
  letI := simplexLaw_probability hn
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  have hθ : 1/(n:ℝ) ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hn)
  obtain ⟨hp,hbp⟩ := clockP_limits_of_cdf_ratio (θ:=1/(n:ℝ)) (simplex_sublevel_ratio_tendsto_one hn)
    (fun b hb => by unfold clockP; rw [simplexSurvClockTime hn hb])
  rw [← simplexLaw_moment hn hr]
  exact clockM_upper (simplexLaw n) ((simplexLaw_supported n).mono fun _ h => h.1.le)
    (simplex_all_positive_moments n) (by positivity) hθ hr
    (fun b hb => J_stein_simplex hn hb hr) hp hbp hb



/-- Actual conditional law identifies the envelope moment with the clock
whose derivative and endpoint limits have been proved above. -/
theorem affine_envelope_clock
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {θ b r t : ℝ} (hb : 0<b) (hr : 0<r) (ht : 0<t)
    (hθ : 0≤θ) (htime : t=1/(b+θ))
    (hν0 : ∀ᵐ w ∂ν, 0≤w)
    (hνr : Integrable (fun w : ℝ => w^r) ν)
    (hclock : ν.real (Ioi t) = clockS θ b)
    (hlaw : Measure.map (fun w => (w-t)/(1-θ*t)) (ν.restrict (Ioi t)) =
            ν (Ioi t) • ν) :
    (ν.real (Iic t))^r*(∫ w, (envelope 1 t w)^r ∂ν) = clockM ν θ r b := by
  have hbt : 0 < b+θ := by positivity
  have hc : 0 < 1-θ*t := by
    rw [htime]
    have he : 1-θ*(1/(b+θ))=b/(b+θ) := by field_simp
    rw [he]
    positivity
  have hp : ν.real (Iic t)=clockP θ b := by
    rw [measureReal_Iic_of_survival,hclock,clockP]
  have heInt := envelope_integrable (k:=1) le_rfl ht hr ν hν0 (by simpa using hνr)
  have hbelow : (∫ w in Iic t, (envelope 1 t w)^r ∂ν) = clockP θ b := by
    calc
      _ = ∫ w in Iic t, (1:ℝ) ∂ν := by
        apply setIntegral_congr_fun measurableSet_Iic
        intro w hw
        simp [envelope,show w≤t from hw]
      _ = _ := by
        simp [integral_const, Measure.restrict_apply MeasurableSet.univ,measureReal_def] at *
        exact hp
  have habove : (∫ w in Ioi t, (envelope 1 t w)^r ∂ν) = clockS θ b * J ν b r := by
    calc
      _ = ∫ w in Ioi t, (U b ((w-t)/(1-θ*t)))^r ∂ν := by
        apply setIntegral_congr_fun measurableSet_Ioi
        intro w hw
        unfold envelope U
        dsimp only
        rw [if_neg (not_le_of_gt (show t<w from hw)),chebT_one, Polynomial.eval_X]
        congr 1
        rw [htime]
        field_simp [hbt.ne',hb.ne']
        ring
      _ = ν.real (Ioi t) * (∫ w, (U b w)^r ∂ν) :=
        conditional_affine_integral ν hc hlaw (fun w => (U b w)^r) (by unfold U; fun_prop)
      _ = _ := by rw [hclock]; rfl
  have hsplit := integral_add_compl (s:=Iic t) measurableSet_Iic heInt
  rw [compl_Iic,hbelow,habove] at hsplit
  rw [hp,← hsplit,clockM]

lemma exponential_affine_envelope {r t : ℝ} (hr : 0<r) (ht : 0<t) :
    (exponentialLaw.real (Iic t))^r*(∫ w, (envelope 1 t w)^r ∂exponentialLaw)
      ≤ max 1 ((2:ℝ)^r*expMoment r) := by
  let b := 1/t
  have hb : 0<b := one_div_pos.mpr ht
  have htime : t = 1/(b+0) := by simp [b]
  have hclock : exponentialLaw.real (Ioi t)=clockS 0 b := by
    rw [exponentialLaw_survival,htime,expSurvClockTime hb]
  have hlaw : Measure.map (fun w => (w-t)/(1-0*t)) (exponentialLaw.restrict (Ioi t)) =
      exponentialLaw (Ioi t) • exponentialLaw := by
    simpa using exponential_conditional_law ht.le
  rw [affine_envelope_clock exponentialLaw hb hr ht (by norm_num) htime
    (exponentialLaw_supported.mono fun _ h => h.le)
    (exponential_all_positive_moments r hr) hclock hlaw]
  exact clockM_exponential_upper hr hb

lemma simplex_affine_envelope {n : ℕ} (hn : 1≤n) {r t : ℝ} (hr : 0<r)
    (ht : 0<t) (htn : t<(n:ℝ)) :
    ((simplexLaw n).real (Iic t))^r*(∫ w, (envelope 1 t w)^r ∂simplexLaw n)
      ≤ max 1 ((2:ℝ)^r*simplexMoment n r) := by
  letI := simplexLaw_probability hn
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  let b := 1/t-1/(n:ℝ)
  have hb : 0<b := sub_pos.mpr (one_div_lt_one_div_of_lt ht htn)
  have htime : t = 1/(b+1/(n:ℝ)) := by simp [b]
  have hclock : (simplexLaw n).real (Ioi t)=clockS (1/(n:ℝ)) b := by
    rw [simplexLaw_survival hn,htime,simplexSurvClockTime hn hb]
  rw [affine_envelope_clock (simplexLaw n) hb hr ht (by positivity) htime
    ((simplexLaw_supported n).mono fun _ h => h.1.le)
    (simplex_all_positive_moments n r hr) hclock (simplex_conditional_law hn ht.le htn)]
  exact clockM_simplex_upper hn hr hb

theorem actual_affine_interior
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {Z : α → ℝ} (hZ : Measurable Z) (hZ0 : ∀ x, 0≤Z x)
    {r u t m : ℝ} (hr : 0<r) (hu : 0<u) (ht : 0<t) (hm : 0≤m)
    (hZi : Integrable (fun x => Z x^r) μ) (hN : 0 < momentNorm μ Z r)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν0 : ∀ᵐ w ∂ν, 0≤w)
    (hνr : Integrable (fun w : ℝ => w^r) ν)
    (hp : μ.real {x | Z x≤u}=ν.real (Iic t))
    (henv : (ν.real (Iic t))^r*(∫ w, (envelope 1 t w)^r ∂ν) ≤ max 1 ((2:ℝ)^r*m))
    (hF : ∀ a ≥ 1, μ {x | u*(chebT 1).eval a < Z x} ≤ ν (Ioi ((1+a)*t/2))) :
    μ.real {x | Z x≤u} ≤ C_affine r m * (u/momentNorm μ Z r) := by
  have hi := envelope_integrable (k:=1) le_rfl ht hr ν hν0 (by simpa using hνr)
  have hcomp := integral_rpow_le_of_tail hr (hZ.div_const u)
    (envelope_measurable 1 t) (ae_of_all μ (fun x => div_nonneg (hZ0 x) hu.le))
    (ae_of_all ν (fun w => (envelope_ge_one (k:=1) (w:=w) ht).trans' zero_le_one))
    (scaledMoment_integrable hu hZ0 hZi) hi
    (actual_envelope_tail μ ν (k:=1) le_rfl hu ht hF)
  rw [scaledMoment_eq μ hu hr hZ0] at hcomp
  apply affine_upper_bound hr hu hN (by positivity) hm
  calc
    _ ≤ (μ.real {x | Z x≤u})^r * (∫ w, (envelope 1 t w)^r ∂ν) :=
      mul_le_mul_of_nonneg_left hcomp (by positivity)
    _ ≤ _ := by rw [hp]; exact henv

/-- Wrapper covers 0 and 1 probability endpoints; interior hypothesis must
already be a proved actual-model estimate, not a premise in the final
model-specific theorems. -/
theorem actual_affine_bound
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {Z : α → ℝ} (hZ : Measurable Z) (hZ0 : ∀ x, 0≤Z x)
    {r u m : ℝ} (hr : 0<r) (hu : 0<u) (hm : 0≤m)
    (hZi : Integrable (fun x => Z x^r) μ) (hN : 0<momentNorm μ Z r)
    (hInterior : 0 < μ.real {x | Z x≤u} → μ.real {x | Z x≤u} < 1 →
      μ.real {x | Z x≤u} ≤ C_affine r m * (u/momentNorm μ Z r)) :
    μ.real {x | Z x≤u} ≤ C_affine r m * (u/momentNorm μ Z r) := by
  let p := μ.real {x | Z x≤u}
  have hp0 : 0≤p := by positivity
  have hp1 : p≤1 := by
    rw [← measureReal_univ_eq_one (μ:=μ)]
    exact measureReal_mono (subset_univ _)
  rcases hp0.eq_or_lt with h0 | h0
  · change p ≤ _
    rw [← h0]
    unfold C_affine
    positivity
  · rcases hp1.eq_or_lt with h1 | h1
    · change p ≤ _
      rw [h1]
      have hn := momentNorm_le_of_sublevel_one μ hZ hZ0 hr hu hZi h1
      have hC : 1 ≤ C_affine r m := le_max_left _ _
      have hratio : 1≤u/momentNorm μ Z r := (one_le_div hN).mpr hn
      nlinarith
    · exact hInterior h0 h1

theorem actual_affine_exponential
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {Z : α → ℝ} (hZ : Measurable Z) (hZ0 : ∀ x, 0≤Z x)
    {r u : ℝ} (hr : 0<r) (hu : 0<u)
    (hZi : Integrable (fun x => Z x^r) μ) (hN : 0<momentNorm μ Z r)
    (hF : ∀ t > 0, μ.real {x | Z x≤u}=exponentialLaw.real (Iic t) →
      ∀ a≥1, μ {x | u*(chebT 1).eval a < Z x} ≤ exponentialLaw (Ioi ((1+a)*t/2))) :
    μ.real {x | Z x≤u} ≤ C_affine r (expMoment r) * (u/momentNorm μ Z r) := by
  apply actual_affine_bound μ hZ hZ0 hr hu (expMoment_pos hr).le hZi hN
  intro hp0 hp1
  obtain ⟨t,ht,hp⟩ := exponentialLaw_quantile hp0 hp1
  exact actual_affine_interior μ hZ hZ0 hr hu ht (expMoment_pos hr).le hZi hN
    exponentialLaw (exponentialLaw_supported.mono fun _ h => h.le)
    (exponential_all_positive_moments r hr) hp.symm
    (exponential_affine_envelope hr ht) (hF t ht hp.symm)

theorem actual_affine_simplex
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {Z : α → ℝ} (hZ : Measurable Z) (hZ0 : ∀ x, 0≤Z x)
    {n : ℕ} (hn : 1≤n) {r u : ℝ} (hr : 0<r) (hu : 0<u)
    (hZi : Integrable (fun x => Z x^r) μ) (hN : 0<momentNorm μ Z r)
    (hF : ∀ t > 0, μ.real {x | Z x≤u}=(simplexLaw n).real (Iic t) →
      ∀ a≥1, μ {x | u*(chebT 1).eval a < Z x} ≤ (simplexLaw n) (Ioi ((1+a)*t/2))) :
    μ.real {x | Z x≤u} ≤ C_affine r (simplexMoment n r) * (u/momentNorm μ Z r) := by
  letI := simplexLaw_probability hn
  apply actual_affine_bound μ hZ hZ0 hr hu (simplexMoment_pos hn hr).le hZi hN
  intro hp0 hp1
  obtain ⟨t,ht,hp⟩ := simplexLaw_quantile hn hp0 hp1
  have htn : t<(n:ℝ) := by
    by_contra hh
    push_neg at hh
    have hexact : (simplexLaw n).real (Iic t)=1 := by
      rw [measureReal_Iic_of_survival,simplexLaw_survival hn,simplexSurv_eq ht.le,
        max_eq_left (sub_nonpos.mpr ((one_le_div (by exact_mod_cast hn : (0:ℝ)<n)).mpr hh)),
        zero_pow (show n≠0 by omega)]
      ring
    rw [hexact] at hp
    linarith
  exact actual_affine_interior μ hZ hZ0 hr hu ht (simplexMoment_pos hn hr).le hZi hN
    (simplexLaw n) ((simplexLaw_supported n).mono fun _ h => h.1.le)
    (simplex_all_positive_moments n r hr) hp.symm
    (simplex_affine_envelope hn hr ht htn) (hF t ht hp.symm)

end R193.Actual
