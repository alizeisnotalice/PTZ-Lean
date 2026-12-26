import R324.ActualAngularRadiusGeometry
namespace R324
open MeasureTheory Set Filter Finset Complex Real
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2600000
variable {n:ℕ}

def angularAnnulusMeasure (n:ℕ)(u v:ℝ):Measure (Vec (n+2)×ℝ):=
  (sphereLaw n).prod (volume.restrict (Set.Ioc u v))
def angularAnnulusShift (p:Vec (n+2)×ℝ):Vec (n+2):=p.2•p.1
def angularAnnulusWeight (Ω:Vec (n+2)→ℂ)(p:Vec (n+2)×ℝ):ℂ:=Ω p.1*(p.2:ℂ)⁻¹
def angularJointConvolution (Ω f:Vec (n+2)→ℂ)(u v:ℝ)(x:Vec (n+2)):ℂ:=
  ∫p,angularAnnulusWeight Ω p*f (x-angularAnnulusShift p) ∂angularAnnulusMeasure n u v
lemma angularAnnulusShift_measurable:Measurable (angularAnnulusShift (n:=n)):=measurable_snd.smul measurable_fst
lemma angularAnnulusWeight_measurable {Ω:Vec (n+2)→ℂ}(hmΩ:Measurable Ω):Measurable (angularAnnulusWeight Ω):=
  (hmΩ.comp measurable_fst).mul ((Complex.continuous_ofReal.measurable.comp measurable_snd).inv)
lemma angularAnnulusWeight_integrable {Ω:Vec (n+2)→ℂ}(hΩ:Integrable Ω (sphereLaw n)){u v:ℝ}(hu:0<u):
    Integrable (angularAnnulusWeight Ω) (angularAnnulusMeasure n u v):=by
  have hI:Integrable (fun r:ℝ=>(r:ℂ)⁻¹) (volume.restrict (Set.Ioc u v)):=by
    apply (integrable_const u⁻¹).mono' Complex.continuous_ofReal.measurable.inv.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hu.trans hr.1)]
    exact inv_anti₀ hu hr.1.le
  exact hΩ.mul_prod hI

/-- For every integrable weight on a sigma-finite parameter space, the
shifted L² data has a.e. absolutely integrable weighted sections. The
proof is direct Tonelli over the literal translated argument. -/
theorem actual_weighted_shift_L2_integrable_ae {P:Type*}[MeasurableSpace P](ν:Measure P)[SigmaFinite ν]
    {w:P→ℂ}{z:P→Vec (n+2)}(hmw:Measurable w)(hw:Integrable w ν)(hmz:Measurable z)
    {f:Vec (n+2)→ℂ}(hmf:Measurable f)(hF:(∫⁻x,ENNReal.ofReal (‖f x‖^2))<⊤):
    ∀ᵐx:Vec (n+2) ∂volume,Integrable (fun p=>‖w p‖*‖f (x-z p)‖) ν:=by
  let A:P→ℝ≥0∞:=fun p=>ENNReal.ofReal ‖w p‖
  let B:Vec (n+2)×P→ℝ≥0∞:=fun t=>A t.2*ENNReal.ofReal (‖f (t.1-z t.2)‖^2)
  have hA:Measurable A:=hmw.norm.ennreal_ofReal
  have hAi:(∫⁻p,A p ∂ν)<⊤:=by
    unfold A
    simp_rw [ofReal_norm_eq_enorm]
    exact hw.hasFiniteIntegral
  have hB:Measurable B:=(hA.comp measurable_snd).mul
    ((hmf.comp (measurable_fst.sub (hmz.comp measurable_snd))).norm.pow_const 2).ennreal_ofReal
  have hEq:∀p:P,(∫⁻x:Vec (n+2),ENNReal.ofReal (‖f (x-z p)‖^2))=∫⁻x,ENNReal.ofReal (‖f x‖^2):=by
    intro p
    have hMap:Measure.map (fun x:Vec (n+2)=>x-z p) volume=volume:=by
      simpa only [sub_eq_add_neg] using map_add_right_eq_self (μ:=(volume:Measure (Vec (n+2)))) (-z p)
    have h:=lintegral_map (μ:=volume) (hmf.norm.pow_const 2).ennreal_ofReal
      (show Measurable (fun x:Vec (n+2)=>x-z p) from measurable_id.sub_const _)
    rw [hMap] at h
    exact h.symm
  have hInt:(∫⁻x:Vec (n+2),∫⁻p,B (x,p) ∂ν)<⊤:=by
    rw [←lintegral_prod _ hB.aemeasurable,lintegral_prod_symm _ hB.aemeasurable]
    have he:∀p:P,(∫⁻x:Vec (n+2),B (x,p))=A p*(∫⁻x,ENNReal.ofReal (‖f x‖^2)):=by
      intro p
      change (∫⁻x:Vec (n+2),A p*ENNReal.ofReal (‖f (x-z p)‖^2))=_
      have hM:Measurable (fun x:Vec (n+2)=>ENNReal.ofReal (‖f (x-z p)‖^2)):=((hmf.comp (measurable_id.sub_const (z p))).norm.pow_const 2).ennreal_ofReal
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
    change ENNReal.ofReal ‖w p‖*ENNReal.ofReal ‖f (x-z p)‖≤ENNReal.ofReal ‖w p‖+ENNReal.ofReal ‖w p‖*ENNReal.ofReal (‖f (x-z p)‖^2)
    calc
      _≤ENNReal.ofReal ‖w p‖*ENNReal.ofReal (1+‖f (x-z p)‖^2):=mul_le_mul_left' (ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (‖f (x-z p)‖-1/2)])) _
      _=_:=by rw [ENNReal.ofReal_add (by norm_num) (sq_nonneg _),ENNReal.ofReal_one,mul_add,mul_one]
  · rw [lintegral_add_left hA]
    exact ENNReal.add_lt_top.mpr ⟨hAi,hx⟩

lemma weighted_shift_integrable_from_norm {P:Type*}[MeasurableSpace P](ν:Measure P)
    {w:P→ℂ}{z:P→Vec (n+2)}(hmw:Measurable w)(hmz:Measurable z){f:Vec (n+2)→ℂ}(hmf:Measurable f)
    (x:Vec (n+2))(h:Integrable (fun p=>‖w p‖*‖f (x-z p)‖) ν):
    Integrable (fun p=>w p*f (x-z p)) ν:=by
  apply h.mono' (hmw.mul (hmf.comp (measurable_const.sub hmz))).aestronglyMeasurable
  exact Eventually.of_forall fun p=>by change ‖w p*f (x-z p)‖≤_;rw [norm_mul]

theorem actual_angularJoint_integrable_ae {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hΩ:Integrable Ω (sphereLaw n))(hmf:Measurable f)
    (hF:(∫⁻x,ENNReal.ofReal (‖f x‖^2))<⊤){u v:ℝ}(hu:0<u):
    ∀ᵐx:Vec (n+2)∂volume,Integrable (fun p=>angularAnnulusWeight Ω p*f (x-angularAnnulusShift p)) (angularAnnulusMeasure n u v):=by
  let ν:=angularAnnulusMeasure n u v
  haveI:SigmaFinite ν:=by unfold ν angularAnnulusMeasure;infer_instance
  filter_upwards [actual_weighted_shift_L2_integrable_ae ν (angularAnnulusWeight_measurable hmΩ)
    (angularAnnulusWeight_integrable hΩ hu) angularAnnulusShift_measurable hmf hF] with x hx
  exact weighted_shift_integrable_from_norm ν (angularAnnulusWeight_measurable hmΩ) angularAnnulusShift_measurable hmf x hx

lemma angularTruncation_eq_joint {Ω f:Vec (n+2)→ℂ}{u v:ℝ}(x:Vec (n+2))
    (h:Integrable (fun p=>angularAnnulusWeight Ω p*f (x-angularAnnulusShift p)) (angularAnnulusMeasure n u v)):
    angularTruncation Ω f u v x=angularJointConvolution Ω f u v x:=by
  unfold angularJointConvolution angularAnnulusMeasure
  rw [integral_prod _ h]
  unfold angularTruncation radialResponse
  apply integral_congr_ae (Eventually.of_forall _)
  intro θ
  rw [←integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall _)
  intro r
  unfold angularAnnulusWeight angularAnnulusShift
  rw [Complex.real_smul,Complex.ofReal_inv,mul_assoc]
end
end R324
