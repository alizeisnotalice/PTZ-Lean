import R411.HilbertSharpPhysical
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000

lemma sharpTailKernel_norm_antitone (r R t : ℝ) (hR : r≤R) :
    ‖sharpTailKernel R t‖≤‖sharpTailKernel r t‖ := by
  by_cases h : t∈symmetricTail R
  · have h' : t∈symmetricTail r := hR.trans_lt h
    rw [sharpTailKernel,indicator_of_mem h,sharpTailKernel,indicator_of_mem h']
  · rw [sharpTailKernel,indicator_of_notMem h,norm_zero]
    exact norm_nonneg _

lemma sharpTailKernel_continuous_radius (r t : ℝ) (ht : |t|≠r) :
    ContinuousAt (fun R=>sharpTailKernel R t) r := by
  rcases lt_or_gt_of_ne ht with h|h
  · apply (continuousAt_const (y:=(0:ℂ))).congr
    filter_upwards [Ioi_mem_nhds h] with R hR
    rw [sharpTailKernel,indicator_of_notMem (show t∉symmetricTail R from not_lt_of_ge (show |t|≤R from le_of_lt hR))]
  · apply (continuousAt_const (y:=(Real.pi:ℂ)⁻¹*(t:ℂ)⁻¹)).congr
    filter_upwards [Iio_mem_nhds h] with R hR
    rw [sharpTailKernel,indicator_of_mem (show t∈symmetricTail R from hR)]

lemma ae_abs_ne (r : ℝ) (hr : 0≤r) : ∀ᵐ t : ℝ ∂volume, |t|≠r := by
  rw [ae_iff]
  simp only [not_ne_iff,abs_eq hr,setOf_or]
  exact measure_union_null (measure_singleton r) (measure_singleton (-r))

lemma actualHilbertTrunc_continuous_radius {n : ℕ} (v : DVec n)
    {f : DInput n} (hf : Measurable f) (x : DVec n)
    (hx : MemLp (fun t : ℝ=>f (x-t•v)) 2 volume) (r : ℝ) (hr : 0<r) :
    ContinuousAt (fun R=>actualHilbertTrunc v R f x) r := by
  simp_rw [actualHilbertTrunc_eq_conv,actualLineConv]
  apply tendsto_integral_filter_of_dominated_convergence
    (fun t=>‖sharpTailKernel (r/2) t*f (x-t•v)‖)
  · filter_upwards with R
    exact ((sharpTailKernel_measurable R).mul (hf.comp (by fun_prop))).aestronglyMeasurable
  · filter_upwards [Ioi_mem_nhds (show r/2<r by linarith)] with R hR
    filter_upwards with t
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (sharpTailKernel_norm_antitone _ _ _ hR.le) (norm_nonneg _)
  · exact ((sharpTailKernel_memLp (r/2) (by positivity)).integrable_mul hx).norm
  · filter_upwards [ae_abs_ne r hr.le] with t ht
    exact (sharpTailKernel_continuous_radius r t ht).mul continuousAt_const

lemma actualHilbertMaxTrunc_eq_ratSup_pointwise {n : ℕ} (v : DVec n)
    {f : DInput n} (hf : Measurable f) (x : DVec n)
    (hx : MemLp (fun t : ℝ=>f (x-t•v)) 2 volume) :
    actualHilbertMaxTrunc v f x=
      ⨆ q : {q : ℚ //0<q}, ‖actualHilbertTrunc v (q.val:ℝ) f x‖ₑ := by
  let B := ⨆ q : {q : ℚ //0<q}, ‖actualHilbertTrunc v (q.val:ℝ) f x‖ₑ
  apply le_antisymm
  · apply iSup_le
    intro r
    by_contra! hbad
    have hc := continuous_enorm.continuousAt.comp (actualHilbertTrunc_continuous_radius v hf x hx r.val r.property)
    have hU : ∀ᶠ R in nhds (r.val), B<‖actualHilbertTrunc v R f x‖ₑ :=
      hc.eventually (Ioi_mem_nhds hbad)
    have hV := hU.and (Ioi_mem_nhds r.property)
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨q,hq⟩ := (Rat.denseRange_cast (𝕜:=ℝ)).exists_dist_lt r.val hδ
    have hh := hball (show (q:ℝ)∈Metric.ball r.val δ by simpa [Metric.mem_ball,dist_comm] using hq)
    have hq' : 0<q := by exact_mod_cast hh.2
    exact not_lt_of_ge (le_iSup (fun q : {q : ℚ //0<q}=>‖actualHilbertTrunc v (q.val:ℝ) f x‖ₑ) ⟨q,hq'⟩) hh.1
  · apply iSup_le
    intro q
    exact le_iSup (fun r : {r : ℝ //0<r}=>‖actualHilbertTrunc v r.val f x‖ₑ)
      ⟨(q.val:ℝ), by exact_mod_cast q.property⟩

lemma actualHilbertTrunc_measurable {n : ℕ} (v : DVec n) (r : ℝ)
    {f : DInput n} (hf : Measurable f) : Measurable (actualHilbertTrunc v r f) := by
  rw [show actualHilbertTrunc v r f=actualLineConv v (sharpTailKernel r) f from funext (actualHilbertTrunc_eq_conv v r f)]
  exact actualLineConv_measurable v (sharpTailKernel_measurable r) hf

lemma actualHilbertMaxTrunc_aemeasurable {n : ℕ} (v : DVec n) (hv : v≠0)
    {f : DInput n} (hf : Measurable f) (hL : MemLp f 2 volume) :
    AEMeasurable (actualHilbertMaxTrunc v f) volume := by
  have H : Measurable (fun x : DVec n=>⨆ q : {q : ℚ //0<q}, ‖actualHilbertTrunc v (q.val:ℝ) f x‖ₑ) :=
    Measurable.iSup (fun q=>(actualHilbertTrunc_measurable v q.val hf).enorm)
  apply H.aemeasurable.congr
  filter_upwards [lineFiber_memLp_ae v hv hf hL] with x hx
  exact (actualHilbertMaxTrunc_eq_ratSup_pointwise v hf x hx).symm

/-- Directional maximal sharp truncation on true L² functions is bounded
pointwise a.e. by two actual centered line maximal functions, one applied
to the genuine completed sign multiplier. All positive real truncation
radii are retained. -/
theorem actualHilbertMaxTrunc_cotlar {n : ℕ} (v : DVec n) (hv : v≠0)
    (u : ActualL2 n) :
    ∀ᵐ x : DVec n ∂volume,
    actualHilbertMaxTrunc v u x≤16*actualLineMax v u x+
      16*actualLineMax v (actualFourierMultiplier (actualHilbertSymbol v) u) x := by
  let H := actualFourierMultiplier (actualHilbertSymbol v) u
  let hu : Measurable (u : DVec n→ℂ) := (Lp.stronglyMeasurable u).measurable
  have hH : Measurable (H : DVec n→ℂ) := (Lp.stronglyMeasurable H).measurable
  have hq (q : {q : ℚ //0<q}) :
      ∀ᵐ x : DVec n ∂volume, actualLineConv v (conjugatePoissonKernel (q.val:ℝ)) u x =
        actualLineConv v (poissonKernel (q.val:ℝ)) H x := by
    have hq' : 0<(q.val:ℝ) := by exact_mod_cast q.property
    have HA := conjugatePoissonMultiplier_eq_physical_all v hv _ hq' u
    rw [conjugatePoissonMultiplier_comp] at HA
    exact HA.symm.trans (poissonMultiplier_eq_physical v _ hq' H)
  filter_upwards [ae_all_iff.mpr hq,lineFiber_memLp_ae v hv hu (Lp.memLp u)] with x hEq hx
  rw [actualHilbertMaxTrunc_eq_ratSup_pointwise v hu x hx]
  apply iSup_le
  intro q
  have hq' : 0<(q.val:ℝ) := by exact_mod_cast q.property
  let a := actualHilbertTrunc v (q.val:ℝ) u x
  let b := actualLineConv v (conjugatePoissonKernel (q.val:ℝ)) u x
  calc
    ‖a‖ₑ = ‖(a-b)+b‖ₑ := by rw [sub_add_cancel]
    _ ≤ ‖a-b‖ₑ+‖b‖ₑ := enorm_add_le _ _
    _ ≤ _ := add_le_add (sharpTail_conjugate_pointwise v _ hq' hu x hx) (by
      unfold b
      rw [hEq q]
      exact lineConv_envelope_bound v hq' (fun t=>poissonKernel_norm_le_envelope _ t hq') hH x)

lemma ennreal_add_sq_le_four (a b : ℝ≥0∞) :
    (a+b)^2≤4*(a^2+b^2) := by
  calc
    _ ≤ (2*max a b)^2 := by gcongr; simpa only [two_mul] using add_le_add (le_max_left a b) (le_max_right a b)
    _ = 4*(max a b)^2 := by rw [mul_pow]; norm_num
    _ ≤ _ := by
      gcongr
      rcases le_total a b with h|h
      · rw [max_eq_right h]; exact le_add_left le_rfl
      · rw [max_eq_left h]; exact le_add_right le_rfl

/-- Actual one-direction all-positive-radius maximal Hilbert truncation L²
inequality; independent of direction, dimension and input. -/
theorem actualHilbertMaxTrunc_square_bound {n : ℕ} (v : DVec n) (hv : v≠0) (u : ActualL2 n) :
    (∫⁻ x,(actualHilbertMaxTrunc v u x)^2)≤163840*(∫⁻ x,‖u x‖ₑ^2) := by
  let H := actualFourierMultiplier (actualHilbertSymbol v) u
  let hu : Measurable (u : DVec n→ℂ) := (Lp.stronglyMeasurable u).measurable
  have hH : Measurable (H : DVec n→ℂ) := (Lp.stronglyMeasurable H).measurable
  have hHL : ‖H‖≤‖u‖ := (actualFourierMultiplier_norm_le (actualHilbertSymbol v) u).trans_eq (one_mul _)
  have hHnorm : eLpNorm H 2 volume≤ eLpNorm u 2 volume := by
    rw [← Lp.enorm_def,← Lp.enorm_def,← ofReal_norm,← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hHL
  have hHs : (∫⁻ x,‖H x‖ₑ^2)≤∫⁻ x,‖u x‖ₑ^2 := by
    rw [← eLpNorm_two_square_eq,← eLpNorm_two_square_eq]; gcongr
  have hb : ∀ᵐ x : DVec n ∂volume, (actualHilbertMaxTrunc v u x)^2 ≤
      1024*((actualLineMax v u x)^2+(actualLineMax v H x)^2) := by
    filter_upwards [actualHilbertMaxTrunc_cotlar v hv u] with x hx
    calc
      _ ≤ (16*actualLineMax v u x+16*actualLineMax v H x)^2 := by gcongr
      _ = 256*(actualLineMax v u x+actualLineMax v H x)^2 := by rw [← mul_add,mul_pow]; norm_num
      _ ≤ _ := by
        have H := mul_le_mul_left' (ennreal_add_sq_le_four (actualLineMax v u x) (actualLineMax v H x)) 256
        rwa [← mul_assoc,show (256:ℝ≥0∞)*4=1024 by norm_num] at H
  refine (lintegral_mono_ae hb).trans ?_
  rw [lintegral_const_mul' _ _ (by norm_num),lintegral_add_left ((actualLineMax_measurable v hu).pow_const 2)]
  calc
    _ ≤ 1024*(80*(∫⁻ x,‖u x‖ₑ^2)+80*(∫⁻ x,‖H x‖ₑ^2)) :=
      mul_le_mul_left' (add_le_add (actualLineMax_square_bound v hu) (actualLineMax_square_bound v hH)) _
    _ ≤ 1024*(80*(∫⁻ x,‖u x‖ₑ^2)+80*(∫⁻ x,‖u x‖ₑ^2)) := by gcongr
    _ = _ := by rw [← mul_add,← two_mul,← mul_assoc,← mul_assoc]; norm_num

end
end R411
