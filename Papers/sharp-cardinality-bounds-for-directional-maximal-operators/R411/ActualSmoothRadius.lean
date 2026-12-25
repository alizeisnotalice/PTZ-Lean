import R411.ActualSmoothMaxComparison
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace FourierTransform SchwartzMap Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma poissonEnvelope_near_radius (r R t : ℝ) (hr : 0<r) (hR₁ : r/2<R) (hR₂ : R<2*r) :
    poissonEnvelope R t≤8*poissonEnvelope r t := by
  have hR : 0<R := by linarith
  unfold poissonEnvelope
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have H : r^2+t^2≤4*(R^2+t^2) := by
    nlinarith [mul_nonneg (show 0≤2*R-r by linarith) (show 0≤2*R+r by positivity),sq_nonneg t]
  calc
    _ ≤ R*(4*(R^2+t^2)) := mul_le_mul_of_nonneg_left H hR.le
    _ ≤ (2*r)*(4*(R^2+t^2)) := mul_le_mul_of_nonneg_right hR₂.le (by positivity)
    _ = _ := by ring

lemma actualSmoothKernel_continuous_radius (P : ActualPositiveBandlimitedKernel) {r : ℝ} (hr : 0<r) (t : ℝ) :
    ContinuousAt (fun R=>actualSmoothKernel P R t) r := by
  unfold actualSmoothKernel
  have H : ContinuousAt (fun R : ℝ=>((R:ℂ)⁻¹)) r :=
    Complex.continuous_ofReal.continuousAt.inv₀ (by exact_mod_cast hr.ne')
  exact H.mul (P.ψ.continuous.continuousAt.comp (continuousAt_const.div continuousAt_id hr.ne'))

lemma actualSmoothConv_continuous_radius {n : ℕ} (P : ActualPositiveBandlimitedKernel) (v : DVec n)
    {f : DInput n} (hf : Measurable f) (x : DVec n)
    (hx : MemLp (fun t : ℝ=>f (x-t•v)) 2 volume) (r : ℝ) (hr : 0<r) :
    ContinuousAt (fun R=>actualLineConv v (actualSmoothKernel P R) f x) r := by
  obtain ⟨K,hK,hB⟩ := actualSmoothKernel_poissonEnvelope P
  have hE : MemLp (poissonEnvelope r) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (show Measurable (poissonEnvelope r) by unfold poissonEnvelope; fun_prop).aestronglyMeasurable]
    simpa only [Real.norm_eq_abs,sq_abs] using poissonEnvelope_sq_integrable r hr
  unfold ContinuousAt actualLineConv
  apply tendsto_integral_filter_of_dominated_convergence (fun t=>8*K*(poissonEnvelope r t*‖f (x-t•v)‖))
  · filter_upwards with R
    exact ((actualSmoothKernel_measurable P R).mul (hf.comp (by fun_prop))).aestronglyMeasurable
  · filter_upwards [Ioi_mem_nhds (show r/2<r by linarith),Iio_mem_nhds (show r<2*r by linarith)] with R hR₁ hR₂
    change r/2<R at hR₁
    change R<2*r at hR₂
    filter_upwards with t
    rw [norm_mul]
    calc
      _ ≤ (K*poissonEnvelope R t)*‖f (x-t•v)‖ := mul_le_mul_of_nonneg_right (hB R (by linarith) t) (norm_nonneg _)
      _ ≤ (K*(8*poissonEnvelope r t))*‖f (x-t•v)‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (poissonEnvelope_near_radius r R t hr hR₁ hR₂) hK.le) (norm_nonneg _)
      _ = _ := by ring
  · exact (hE.integrable_mul hx.norm).const_mul _
  · filter_upwards with t
    exact (actualSmoothKernel_continuous_radius P hr t).mul continuousAt_const

/-- All real positive radii of the genuine smooth average are exactly the
rational-radius supremum on each actual L² line fiber. -/
theorem actualSmoothPhysicalMax_eq_ratSup {n : ℕ} (P : ActualPositiveBandlimitedKernel) (v : DVec n)
    {f : DInput n} (hf : Measurable f) (x : DVec n)
    (hx : MemLp (fun t : ℝ=>f (x-t•v)) 2 volume) :
    actualSmoothPhysicalMax P v f x=
      ⨆ q : {q : ℚ //0<q},‖actualLineConv v (actualSmoothKernel P (q.val:ℝ)) f x‖ₑ := by
  let B := ⨆ q : {q : ℚ //0<q},‖actualLineConv v (actualSmoothKernel P (q.val:ℝ)) f x‖ₑ
  apply le_antisymm
  · apply iSup_le
    intro r
    by_contra! hbad
    have hc := continuous_enorm.continuousAt.comp (actualSmoothConv_continuous_radius P v hf x hx r.val r.property)
    have hU : ∀ᶠ R in nhds (r.val),B<‖actualLineConv v (actualSmoothKernel P R) f x‖ₑ :=
      hc.eventually (Ioi_mem_nhds hbad)
    have hV := hU.and (Ioi_mem_nhds r.property)
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hV
    obtain ⟨q,hq⟩ := (Rat.denseRange_cast (𝕜:=ℝ)).exists_dist_lt r.val hδ
    have hh := hball (show (q:ℝ)∈Metric.ball r.val δ by simpa [Metric.mem_ball,dist_comm] using hq)
    have hq' : 0<q := by exact_mod_cast hh.2
    exact not_lt_of_ge (le_iSup (fun q : {q : ℚ //0<q}=>‖actualLineConv v (actualSmoothKernel P (q.val:ℝ)) f x‖ₑ) ⟨q,hq'⟩) hh.1
  · apply iSup_le
    intro q
    exact le_iSup (fun r : {r : ℝ //0<r}=>‖actualLineConv v (actualSmoothKernel P r.val) f x‖ₑ)
      ⟨(q.val:ℝ),by exact_mod_cast q.property⟩

/-- The actual all-positive-real-radius smooth maximal operator agrees AE
with a countable family of actual completed Fourier multipliers. -/
theorem actualSmoothPhysicalMax_eq_multiplierRat_ae {n : ℕ}
    (P : ActualPositiveBandlimitedKernel) (v : DVec n) (hv : v≠0) (u : ActualL2 n) :
    actualSmoothPhysicalMax P v u=ᵐ[volume]
      actualFamilyMax (fun q : {q : ℚ //0<q}=>actualFourierMultiplier (actualSmoothSymbol P v (q.val:ℝ)) u) := by
  have hf : Measurable (u:DVec n→ℂ) := (Lp.stronglyMeasurable u).measurable
  filter_upwards [lineFiber_memLp_ae v hv hf (Lp.memLp u),
    ae_all_iff.mpr (fun q : {q : ℚ //0<q}=>actualSmoothMultiplier_eq_physical P v (q.val:ℝ) (by exact_mod_cast q.property) u)] with x hx hq
  rw [actualSmoothPhysicalMax_eq_ratSup P v hf x hx]
  unfold actualFamilyMax
  simp_rw [hq]

end
end R411
