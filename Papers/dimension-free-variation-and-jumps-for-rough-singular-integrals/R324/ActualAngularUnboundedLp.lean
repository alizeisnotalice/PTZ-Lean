import R324.ActualAngularClip
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 3500000
variable {n:ℕ}
theorem actual_weighted_shift_Lp_integrable_ae {P:Type*}[MeasurableSpace P](ν:Measure P)[SigmaFinite ν]
    {w:P→ℂ}{z:P→Vec (n+2)}(hmw:Measurable w)(hw:Integrable w ν)(hmz:Measurable z)
    {f:Vec (n+2)→ℂ}(hmf:Measurable f){s:ℝ}(hp:1<s)(hF:(∫⁻x,ENNReal.ofReal (‖f x‖^s))<⊤):
    ∀ᵐx:Vec (n+2) ∂volume,Integrable (fun p=>‖w p‖*‖f (x-z p)‖) ν:=by
  let A:P→ℝ≥0∞:=fun p=>ENNReal.ofReal ‖w p‖
  let B:Vec (n+2)×P→ℝ≥0∞:=fun t=>A t.2*ENNReal.ofReal (‖f (t.1-z t.2)‖^s)
  have hA:Measurable A:=hmw.norm.ennreal_ofReal
  have hAi:(∫⁻p,A p ∂ν)<⊤:=by
    unfold A
    simp_rw [ofReal_norm_eq_enorm]
    exact hw.hasFiniteIntegral
  have hB:Measurable B:=(hA.comp measurable_snd).mul
    ((hmf.comp (measurable_fst.sub (hmz.comp measurable_snd))).norm.pow_const s).ennreal_ofReal
  have hEq:∀p:P,(∫⁻x:Vec (n+2),ENNReal.ofReal (‖f (x-z p)‖^s))=∫⁻x,ENNReal.ofReal (‖f x‖^s):=by
    intro p
    have hMap:Measure.map (fun x:Vec (n+2)=>x-z p) volume=volume:=by
      simpa only [sub_eq_add_neg] using map_add_right_eq_self (μ:=(volume:Measure (Vec (n+2)))) (-z p)
    have h:=lintegral_map (μ:=volume) (hmf.norm.pow_const s).ennreal_ofReal
      (show Measurable (fun x:Vec (n+2)=>x-z p) from measurable_id.sub_const _)
    rw [hMap] at h
    exact h.symm
  have hInt:(∫⁻x:Vec (n+2),∫⁻p,B (x,p) ∂ν)<⊤:=by
    rw [←lintegral_prod _ hB.aemeasurable,lintegral_prod_symm _ hB.aemeasurable]
    have he:∀p:P,(∫⁻x:Vec (n+2),B (x,p))=A p*(∫⁻x,ENNReal.ofReal (‖f x‖^s)):=by
      intro p
      change (∫⁻x:Vec (n+2),A p*ENNReal.ofReal (‖f (x-z p)‖^s))=_
      have hM:Measurable (fun x:Vec (n+2)=>ENNReal.ofReal (‖f (x-z p)‖^s)):=((hmf.comp (measurable_id.sub_const (z p))).norm.pow_const s).ennreal_ofReal
      rw [lintegral_const_mul _ hM,hEq]
    simp_rw [he]
    rw [lintegral_mul_const _ hA]
    exact ENNReal.mul_lt_top hAi hF
  have hAEB:∀ᵐx:Vec (n+2)∂volume,(∫⁻p,B (x,p) ∂ν)<⊤:=
    ae_lt_top (hB.lintegral_prod_right') hInt.ne
  filter_upwards [hAEB] with x hx
  have hMe:Measurable (fun p=>‖w p‖*‖f (x-z p)‖):=hmw.norm.mul ((hmf.comp (measurable_const.sub hmz)).norm)
  refine ⟨hMe.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  refine lt_of_le_of_lt (lintegral_mono (g:=fun p=>A p+B (x,p)) fun p=>?_) ?_
  · rw [←ofReal_norm_eq_enorm,Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),ENNReal.ofReal_mul (norm_nonneg _)]
    change ENNReal.ofReal ‖w p‖*ENNReal.ofReal ‖f (x-z p)‖≤ENNReal.ofReal ‖w p‖+ENNReal.ofReal ‖w p‖*ENNReal.ofReal (‖f (x-z p)‖^s)
    calc
      _≤ENNReal.ofReal ‖w p‖*ENNReal.ofReal (1+‖f (x-z p)‖^s):=mul_le_mul_left' (ENNReal.ofReal_le_ofReal (by
        by_cases h:‖f (x-z p)‖≤1
        · exact h.trans (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
        · have hh:=Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hp.le
          rw [Real.rpow_one] at hh
          exact hh.trans (le_add_of_nonneg_left (by norm_num)))) _
      _=_:=by rw [ENNReal.ofReal_add (by norm_num) (Real.rpow_nonneg (norm_nonneg _) _),ENNReal.ofReal_one,mul_add,mul_one]
  · rw [lintegral_add_left hA]
    exact ENNReal.add_lt_top.mpr ⟨hAi,hx⟩

theorem actual_angularJoint_integrable_ae_Lp {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hΩ:Integrable Ω (sphereLaw n))(hmf:Measurable f)
    {s:ℝ}(hp:1<s)(hF:(∫⁻x,ENNReal.ofReal (‖f x‖^s))<⊤){u v:ℝ}(hu:0<u):
    ∀ᵐx:Vec (n+2)∂volume,Integrable (fun p=>angularAnnulusWeight Ω p*f (x-angularAnnulusShift p)) (angularAnnulusMeasure n u v):=by
  let ν:=angularAnnulusMeasure n u v
  haveI:SigmaFinite ν:=by unfold ν angularAnnulusMeasure;infer_instance
  filter_upwards [actual_weighted_shift_Lp_integrable_ae ν (angularAnnulusWeight_measurable hmΩ)
    (angularAnnulusWeight_integrable hΩ hu) angularAnnulusShift_measurable hmf hp hF] with x hx
  exact weighted_shift_integrable_from_norm ν (angularAnnulusWeight_measurable hmΩ) angularAnnulusShift_measurable hmf x hx

theorem angularClip_annulus_ae_limit_Lp {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hΩ:Integrable Ω (sphereLaw n))(hmf:Measurable f)
    {s:ℝ}(hp:1<s)(hF:(∫⁻x,ENNReal.ofReal (‖f x‖^s))<⊤){u v:ℝ}(hu:0<u):
    ∀ᵐx:Vec (n+2)∂volume,Tendsto (fun m=>angularTruncation Ω (angularClip f m) u v x) atTop
      (𝓝 (angularTruncation Ω f u v x)):=by
  let ν:=angularAnnulusMeasure n u v
  filter_upwards [actual_angularJoint_integrable_ae_Lp hmΩ hΩ hmf hp hF (v:=v) hu] with x hx
  let g:ℕ→Vec (n+2)×ℝ→ℂ:=fun m p=>angularAnnulusWeight Ω p*angularClip f m (x-angularAnnulusShift p)
  let G:Vec (n+2)×ℝ→ℂ:=fun p=>angularAnnulusWeight Ω p*f (x-angularAnnulusShift p)
  have hg:∀m,Measurable (g m):=fun m=>(angularAnnulusWeight_measurable hmΩ).mul
    ((angularClip_measurable hmf m).comp (measurable_const.sub angularAnnulusShift_measurable))
  have hB:∀m p,‖g m p‖≤‖G p‖:=by
    intro m p
    unfold g G
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_left (angularClip_norm_le _ _ _) (norm_nonneg _)
  have hi:∀m,Integrable (g m) ν:=fun m=>hx.norm.mono' (hg m).aestronglyMeasurable (Eventually.of_forall (hB m))
  have he:∀m,angularTruncation Ω (angularClip f m) u v x=angularJointConvolution Ω (angularClip f m) u v x:=
    fun m=>angularTruncation_eq_joint x (hi m)
  simp_rw [he]
  rw [angularTruncation_eq_joint x hx]
  change Tendsto (fun m=>∫p,g m p ∂ν) atTop (𝓝 (∫p,G p ∂ν))
  apply tendsto_integral_of_dominated_convergence (bound:=fun p=>‖G p‖)
  · exact fun m=>(hg m).aestronglyMeasurable
  · exact hx.norm
  · exact fun m=>Eventually.of_forall (hB m)
  · exact Eventually.of_forall fun p=>(angularClip_tendsto f (x-angularAnnulusShift p)).const_mul (angularAnnulusWeight Ω p)


lemma angularClip_Lp_le (f:Vec (n+2)→ℂ)(m:ℕ){p:ℝ}(hp:0<p):
    (∫⁻x,ENNReal.ofReal (‖angularClip f m x‖^p))≤∫⁻x,ENNReal.ofReal (‖f x‖^p):=
  lintegral_mono fun x=>ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) (angularClip_norm_le f m x) hp.le)
end
end R324
