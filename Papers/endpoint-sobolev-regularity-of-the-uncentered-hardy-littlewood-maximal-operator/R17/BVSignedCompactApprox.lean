import R17.BVCompactSmoothApprox
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap
open R136
open scoped ENNReal NNReal Topology Classical Convolution Gradient
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Actual signed mollification energy and integrability; positivity of
the input is unnecessary for these two statements. -/
theorem actual_signed_mollification_energy {u:X d→ℝ}
    (hu:Integrable u volume)(G:PolarGradient univ u)(n:ℕ):
    let f:=mollification u n
    ContDiff ℝ 1 f ∧ Integrable f volume ∧ Integrable (fun x=>‖fderiv ℝ f x‖) volume ∧
      (∫ x,‖fderiv ℝ f x‖ ∂volume)≤(G.mass univ).toReal:=by
  let f:=mollification u n
  let φ:=shrinkingBump d n
  let k:=φ.normed (volume:Measure (X d))
  have hkc:Continuous k:=φ.continuous_normed
  have hkI:Integrable k volume:=hkc.integrable_of_hasCompactSupport φ.hasCompactSupport_normed
  have hfi:Integrable f volume:=hu.integrable_convolution (lsmul ℝ ℝ) hkI
  have hfs:ContDiff ℝ 1 f:=φ.hasCompactSupport_normed.contDiff_convolution_right (lsmul ℝ ℝ) hu.locallyIntegrable φ.contDiff_normed
  have hE:=mollification_total_energy hu.locallyIntegrable G n
  have hDf:Integrable (fun x=>‖fderiv ℝ f x‖) volume:=by
    refine ⟨(hfs.continuous_fderiv (by norm_num)).norm.aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x=>norm_nonneg (fderiv ℝ f x))]
    exact hE.trans_lt G.finite
  refine ⟨hfs,hfi,hDf,?_⟩
  have H:=ofReal_integral_eq_lintegral_ofReal hDf (Eventually.of_forall fun x=>norm_nonneg (fderiv ℝ f x))
  have h:=ENNReal.toReal_mono G.finite.ne (H.trans_le hE)
  rwa [ENNReal.toReal_ofReal (integral_nonneg fun _=>norm_nonneg _)] at h

theorem actual_signed_mollification_approx {u:X d→ℝ}
    (hu:Integrable u volume)(G:PolarGradient univ u){ε:ℝ}(hε:0<ε):
    ∃ n:ℕ,(∫x,|mollification u n x-u x| ∂volume)<ε:=by
  have HT:Tendsto (fun n=> (shrinkingBump d n).rOut*(G.mass univ).toReal)
      atTop (𝓝 0):=by simpa using (shrinkingBump_radius_tends d).mul_const ((G.mass univ).toReal)
  obtain ⟨n,hn⟩:∃n:ℕ,(shrinkingBump d n).rOut*(G.mass univ).toReal<ε:=
    (HT.eventually (Iio_mem_nhds hε)).exists
  have hF:Integrable (mollification u n) volume:=(actual_signed_mollification_energy hu G n).2.1
  have hI:Integrable (fun x=>|mollification u n x-u x|) volume:=(hF.sub hu).abs
  have H:=bv_mollification_L1_error hu.locallyIntegrable G n
  rw [←ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _=>abs_nonneg _),
    ←ENNReal.ofReal_toReal G.finite.ne,←ENNReal.ofReal_mul (shrinkingBump d n).rOut_pos.le] at H
  exact ⟨n,((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (shrinkingBump d n).rOut_pos.le ENNReal.toReal_nonneg)).mp H).trans_lt hn⟩

/-- Signed BV global approximation with arbitrarily small true L¹
error and unit coefficient on the total variation energy. -/
theorem actual_signed_BV_smooth_compact_approx {u:X d→ℝ}
    (hu:Integrable u volume)(G:PolarGradient univ u){ε:ℝ}(hε:0<ε):
    ∃ f:X d→ℝ,ContDiff ℝ 1 f ∧ HasCompactSupport f ∧
      (∫x,|f x-u x| ∂volume)<ε ∧ (∫x,‖gradient f x‖ ∂volume)≤(G.mass univ).toReal+ε:=by
  obtain ⟨n,hn⟩:=actual_signed_mollification_approx hu G (show 0<ε/2 by positivity)
  let m:=mollification u n
  obtain ⟨hms,hmi,hmD,hmE⟩:=actual_signed_mollification_energy hu G n
  obtain ⟨f,hfs,hfK,_,hfE,hfD⟩:=actual_cutoff_approx hmi hms hmD (show 0<ε/2 by positivity)
  have hfi:Integrable f volume:=hfs.continuous.integrable_of_hasCompactSupport hfK
  refine ⟨f,hfs,hfK,?_,?_⟩
  · refine (integral_mono ((hfi.sub hu).abs) (((hfi.sub hmi).abs).add ((hmi.sub hu).abs)) ?_).trans_lt ?_
    · intro x
      have H:=abs_add_le (f x-m x) (m x-u x)
      simpa only [sub_add_sub_cancel] using H
    · have H:=integral_add ((hfi.sub hmi).abs) ((hmi.sub hu).abs)
      change (∫ x,|f x-m x|+|m x-u x| ∂volume)=(∫x,|f x-m x| ∂volume)+(∫x,|m x-u x| ∂volume) at H
      change (∫ x,|f x-m x|+|m x-u x| ∂volume)<ε
      rw [H]
      linarith
  · simp_rw [gradient_norm_eq]
    linarith

end
end R17
