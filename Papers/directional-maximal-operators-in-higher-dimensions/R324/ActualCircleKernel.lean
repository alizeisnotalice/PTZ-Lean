import R324.ActualCircleRotation
namespace R324
open MeasureTheory Set Metric Matrix TopologicalSpace Finset Filter
open scoped ENNReal NNReal Topology Classical Matrix BigOperators
noncomputable section
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][CompleteSpace E][MeasurableSpace E][BorelSpace E][SecondCountableTopology E]
def circleKernel (ν:Measure Circle)(Ω:Circle→E)(z:Circle):E:=
  Ω z-∫w,Ω (z*w⁻¹) ∂ν

lemma circle_shift_integrable {Ω:Circle→E}(hΩ:Integrable Ω circleProb)(w:Circle):
    Integrable (fun z=>Ω (z*w)) circleProb:=by
  have hMP:MeasurePreserving (fun z:Circle=>z*w) circleProb circleProb:=
    ⟨measurable_id.mul_const w,map_mul_right_eq_self _ w⟩
  exact (hMP.integrable_comp hΩ.aestronglyMeasurable).mpr hΩ

lemma circle_shift_product_integrable {Ω:Circle→E}(hm:Measurable Ω)(hΩ:Integrable Ω circleProb)
    (ν:Measure Circle)[IsProbabilityMeasure ν]:
    Integrable (fun p:Circle×Circle=>Ω (p.1*p.2⁻¹)) (circleProb.prod ν):=by
  have hm':Measurable (fun p:Circle×Circle=>Ω (p.1*p.2⁻¹)):=hm.comp (measurable_fst.mul measurable_snd.inv)
  apply (integrable_prod_iff' hm'.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall fun w=>circle_shift_integrable hΩ w⁻¹,?_⟩
  simp_rw [show ∀w:Circle,(∫z,‖Ω (z*w⁻¹)‖ ∂circleProb)=(∫z,‖Ω z‖ ∂circleProb) from fun w=>integral_mul_right_eq_self (fun z=>‖Ω z‖) w⁻¹]
  exact integrable_const _

lemma circleKernel_integrable {Ω:Circle→E}(hm:Measurable Ω)(hΩ:Integrable Ω circleProb)
    (ν:Measure Circle)[IsProbabilityMeasure ν]:
    Integrable (circleKernel ν Ω) circleProb:=by
  exact hΩ.sub (circle_shift_product_integrable hm hΩ ν).integral_prod_left

lemma circleKernel_measurable {Ω:Circle→E}
    (hm:Measurable Ω)(ν:Measure Circle)[IsProbabilityMeasure ν]:Measurable (circleKernel ν Ω):=by
  apply hm.sub
  have h:Measurable (fun p:Circle×Circle=>Ω (p.1*p.2⁻¹)):=hm.comp (measurable_fst.mul measurable_snd.inv)
  exact h.stronglyMeasurable.integral_prod_right'.measurable

theorem circleKernel_mean_zero {Ω:Circle→E}
    (hm:Measurable Ω)(hΩ:Integrable Ω circleProb)(ν:Measure Circle)[IsProbabilityMeasure ν]:
    ∫z,circleKernel ν Ω z ∂circleProb=0:=by
  unfold circleKernel
  have hI:=circle_shift_product_integrable hm hΩ ν
  rw [integral_sub hΩ hI.integral_prod_left,integral_integral_swap hI]
  simp_rw [show ∀w:Circle,(∫z,Ω (z*w⁻¹) ∂circleProb)=(∫z,Ω z ∂circleProb) from fun w=>integral_mul_right_eq_self Ω w⁻¹]
  rw [integral_const,Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul,sub_self]

lemma integrable_fst_prob {X Y V:Type*}[MeasurableSpace X][MeasurableSpace Y][NormedAddCommGroup V]
    {μ:Measure X}{ν:Measure Y}[IsProbabilityMeasure ν]{f:X→V}(hi:Integrable f μ):
    Integrable (fun p:X×Y=>f p.1) (μ.prod ν):=by
  have hmap:Measure.map Prod.fst (μ.prod ν)=μ:=by simp
  exact (hmap.symm ▸ hi).comp_measurable measurable_fst

/-- Exact frame convolution transfer for an arbitrary bounded measurable
angular response B and a genuinely integrable complex angular kernel. -/
theorem circleKernel_response {Ω B:Circle→ℂ}(hmΩ:Measurable Ω)(hΩ:Integrable Ω circleProb)
    (hmB:Measurable B)(M:ℝ)(hM:∀z,‖B z‖≤M)
    (ν:Measure Circle)[IsProbabilityMeasure ν]:
    (∫z,∫w,Ω z*(B z-B (z*w)) ∂ν ∂circleProb)=
      ∫z,circleKernel ν Ω z*B z ∂circleProb:=by
  let A:Circle×Circle→ℂ:=fun p=>Ω p.1*B p.1
  let D:Circle×Circle→ℂ:=fun p=>Ω p.1*B (p.1*p.2)
  let E:Circle×Circle→ℂ:=fun p=>Ω (p.1*p.2⁻¹)*B p.1
  have hA:Integrable A (circleProb.prod ν):=
    integrable_fst_prob (by simpa only [mul_comm] using hΩ.bdd_mul hmB.aestronglyMeasurable ⟨M,hM⟩)
  have hD:Integrable D (circleProb.prod ν):=
    by simpa only [mul_comm] using (integrable_fst_prob (ν:=ν) hΩ).bdd_mul (hmB.comp (measurable_fst.mul measurable_snd)).aestronglyMeasurable ⟨M,fun _=>hM _⟩
  have hE:Integrable E (circleProb.prod ν):=
    by simpa only [mul_comm] using (circle_shift_product_integrable hmΩ hΩ ν).bdd_mul (hmB.comp measurable_fst).aestronglyMeasurable ⟨M,fun _=>hM _⟩
  have h1:(∫z,∫w,Ω z*(B z-B (z*w)) ∂ν ∂circleProb)=
      (∫p,A p ∂circleProb.prod ν)-∫p,D p ∂circleProb.prod ν:=by
    rw [←integral_sub hA hD]
    change _=∫p,(A-D) p ∂circleProb.prod ν
    rw [integral_prod _ (hA.sub hD)]
    simp only [A,D,mul_sub,Pi.sub_apply]
  have h2:(∫p,D p ∂circleProb.prod ν)=∫p,E p ∂circleProb.prod ν:=by
    rw [integral_prod_symm _ hD,integral_prod_symm _ hE]
    apply integral_congr_ae (Eventually.of_forall _)
    intro w
    unfold D E
    change (∫z,Ω z*B (z*w) ∂circleProb)=∫z,Ω (z*w⁻¹)*B z ∂circleProb
    have he(z:Circle):Ω z*B (z*w)=Ω ((z*w)*w⁻¹)*B (z*w):=by rw [mul_inv_cancel_right]
    simp_rw [he]
    exact integral_mul_right_eq_self (fun z=>Ω (z*w⁻¹)*B z) w
  have h3:(∫p,A p ∂circleProb.prod ν)=∫z,Ω z*B z ∂circleProb:=by
    rw [integral_prod _ hA]
    unfold A
    simp only [integral_const,Measure.real_def,measure_univ,ENNReal.toReal_one,one_smul]
  have h4:(∫p,E p ∂circleProb.prod ν)=∫z,(∫w,Ω (z*w⁻¹) ∂ν)*B z ∂circleProb:=by
    rw [integral_prod _ hE]
    unfold E
    simp only [integral_mul_const]
  have hi1:Integrable (fun z=>Ω z*B z) circleProb:=by simpa only [mul_comm] using hΩ.bdd_mul hmB.aestronglyMeasurable ⟨M,hM⟩
  have hi2:Integrable (fun z=>(∫w,Ω (z*w⁻¹) ∂ν)*B z) circleProb:=by simpa only [mul_comm] using (circle_shift_product_integrable hmΩ hΩ ν).integral_prod_left.bdd_mul hmB.aestronglyMeasurable ⟨M,hM⟩
  rw [h1,h2,h3,h4,←integral_sub hi1 hi2]
  simp_rw [circleKernel,sub_mul]
end
end R324
