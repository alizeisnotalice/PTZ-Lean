import R324.ActualFrameResponse
namespace R324
open MeasureTheory Set Metric Matrix TopologicalSpace Finset Filter
open scoped ENNReal NNReal Topology Classical Matrix BigOperators
noncomputable section
variable {n:ℕ}

def radialResponse (f:Vec (n+2)→ℂ)(x:Vec (n+2))(ε R:ℝ)(θ:Vec (n+2)):ℂ:=
  ∫r in Ioc ε R,r⁻¹ • f (x-r • θ)

def angularTruncation (Ω f:Vec (n+2)→ℂ)(ε R:ℝ)(x:Vec (n+2)):ℂ:=
  ∫θ,Ω θ*radialResponse f x ε R θ ∂sphereLaw n

def planarTruncation (Ω f:Vec (n+2)→ℂ)(Q:O (n+2))(ε R:ℝ)(x:Vec (n+2)):ℂ:=
  ∫z,frameKernelComplex Ω Q z*radialResponse f x ε R (frameDir n Q z) ∂circleProb

lemma radialResponse_measurable {f:Vec (n+2)→ℂ}(hm:Measurable f)(x:Vec (n+2))(ε R:ℝ):
    Measurable (radialResponse f x ε R):=by
  have H:Measurable (fun p:(Vec (n+2))×ℝ=>p.2⁻¹ • f (x-p.2 • p.1)):=
    measurable_snd.inv.smul (hm.comp (measurable_const.sub (measurable_snd.smul measurable_fst)))
  unfold radialResponse
  exact (H.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc ε R))).measurable

lemma radialResponse_bound {f:Vec (n+2)→ℂ}(hmf:Measurable f)(x:Vec (n+2)){ε R:ℝ}
    (hε:0<ε)(hR:ε<R){M:ℝ}(hM:∀x,‖f x‖≤M)(θ:Vec (n+2)):
    ‖radialResponse f x ε R θ‖≤ε⁻¹*M*(R-ε):=by
  have hMn:0≤M:=(norm_nonneg (f x)).trans (hM _)
  unfold radialResponse
  refine (norm_integral_le_integral_norm _).trans ?_
  have hMeas:Measurable (fun r:ℝ=>r⁻¹ • f (x-r • θ)):=measurable_id.inv.smul
    (hmf.comp (measurable_const.sub (measurable_id.smul measurable_const)))
  have hI:IntegrableOn (fun r:ℝ=>r⁻¹ • f (x-r • θ)) (Ioc ε R) volume:=by
    have hC:IntegrableOn (fun _:ℝ=>ε⁻¹*M) (Ioc ε R) volume:=integrableOn_const measure_Ioc_lt_top.ne
    apply hC.mono' hMeas.aestronglyMeasurable.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hε.trans hr.1).le)]
    exact mul_le_mul (inv_le_inv₀ (hε.trans hr.1) hε |>.2 hr.1.le) (hM _) (norm_nonneg _) (inv_nonneg.mpr hε.le)
  have hB:(∫r in Ioc ε R,‖r⁻¹ • f (x-r • θ)‖)≤∫r in Ioc ε R,ε⁻¹*M:=by
    apply integral_mono_ae hI.norm (integrableOn_const measure_Ioc_lt_top.ne)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hε.trans hr.1).le)]
    exact mul_le_mul (inv_le_inv₀ (hε.trans hr.1) hε |>.2 hr.1.le) (hM _) (norm_nonneg _) (inv_nonneg.mpr hε.le)
  refine hB.trans_eq ?_
  rw [setIntegral_const,Measure.real_def,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hR.le),smul_eq_mul]
  ring

/-- Actual finite annulus (equation 5), with the same physical radii in
every frame and no independent truncation selectors. -/
theorem actual_radial_annulus_representation {Ω f:Vec (n+2)→ℂ}
    (hmΩ:Measurable Ω)(hΩ:Integrable Ω (sphereLaw n))(hZero:(∫w,Ω w ∂sphereLaw n)=0)
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)
    (x:Vec (n+2)){ε R:ℝ}(hε:0<ε)(hR:ε<R):
    angularTruncation Ω f ε R x=∫Q,planarTruncation Ω f Q ε R x ∂orthoHaar (n+2):=
  actual_frame_response hmΩ hΩ hZero (radialResponse_measurable hmf x ε R)
    (fun θ=>radialResponse_bound hmf x hε hR hM θ)
end
end R324
