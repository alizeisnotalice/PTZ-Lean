import R324.ActualFrameMeasure
import R324.ActualCircleKernel
namespace R324
open MeasureTheory Set Metric Matrix TopologicalSpace Finset Filter
open scoped ENNReal NNReal Topology Classical Matrix BigOperators
noncomputable section
variable {n:ℕ}

def frameKernelComplex (Ω:Vec (n+2)→ℂ)(Q:O (n+2))(z:Circle):ℂ:=
  circleKernel (angleLaw n) (fun b=>Ω (frameDir n Q b)) z

lemma frame_angular_measurable {Ω:Vec (n+2)→ℂ}(hm:Measurable Ω):
    Measurable (fun p:O (n+2)×Circle=>Ω (frameDir n p.1 p.2)):=
  hm.comp frameDir_measurable
lemma frame_angular_integrable {Ω:Vec (n+2)→ℂ}(hΩ:Integrable Ω (sphereLaw n)):
    Integrable (fun p:O (n+2)×Circle=>Ω (frameDir n p.1 p.2)) ((orthoHaar (n+2)).prod circleProb):=by
  have hMP:MeasurePreserving (fun p:O (n+2)×Circle=>frameDir n p.1 p.2)
      ((orthoHaar (n+2)).prod circleProb) (sphereLaw n):=⟨frameDir_measurable,actual_frame_marginal n⟩
  exact (hMP.integrable_comp hΩ.aestronglyMeasurable).mpr hΩ
lemma frame_angular_ae_integrable {Ω:Vec (n+2)→ℂ}(hΩ:Integrable Ω (sphereLaw n)):
    ∀ᵐQ∂orthoHaar (n+2),Integrable (fun z=>Ω (frameDir n Q z)) circleProb:=
  (frame_angular_integrable hΩ).prod_right_ae

theorem actual_frame_kernel_mean_zero {Ω:Vec (n+2)→ℂ}(hm:Measurable Ω)(hΩ:Integrable Ω (sphereLaw n)):
    ∀ᵐ Q∂orthoHaar (n+2),Integrable (frameKernelComplex Ω Q) circleProb∧
      (∫z,frameKernelComplex Ω Q z ∂circleProb)=0:=by
  filter_upwards [frame_angular_ae_integrable hΩ] with Q hQ
  have hmQ:Measurable (fun z=>Ω (frameDir n Q z)):= (frame_angular_measurable hm).comp (measurable_const.prodMk measurable_id)
  exact ⟨circleKernel_integrable hmQ hQ _,circleKernel_mean_zero hmQ hQ _⟩

lemma pair_response_integrable {Ω B:Vec (n+2)→ℂ}
    (hmΩ:Measurable Ω)(hΩ:Integrable Ω (sphereLaw n))(hmB:Measurable B)
    {M:ℝ}(hM:∀v,‖B v‖≤M):
    Integrable (fun p:Vec (n+2)×Vec (n+2)=>Ω p.1*(B p.1-B p.2)) ((sphereLaw n).prod (sphereLaw n)):=by
  have hA:=integrable_fst_prob (ν:=sphereLaw n) hΩ
  have hm:Measurable (fun p:Vec (n+2)×Vec (n+2)=>B p.1-B p.2):=(hmB.comp measurable_fst).sub (hmB.comp measurable_snd)
  simpa only [mul_comm] using hA.bdd_mul hm.aestronglyMeasurable ⟨2*M,fun p=>(norm_sub_le _ _).trans (by linarith [hM p.1,hM p.2])⟩

/-- Actual independent-plane representation of the angular response
against arbitrary measurable bounded B, with complex mean-zero L¹ kernel. -/
theorem actual_frame_response {Ω B:Vec (n+2)→ℂ}
    (hmΩ:Measurable Ω)(hΩ:Integrable Ω (sphereLaw n))(hZero:(∫w,Ω w ∂sphereLaw n)=0)
    (hmB:Measurable B){M:ℝ}(hM:∀v,‖B v‖≤M):
    (∫v,Ω v*B v ∂sphereLaw n)=
      ∫Q:O (n+2),∫z:Circle,frameKernelComplex Ω Q z*B (frameDir n Q z) ∂circleProb ∂orthoHaar (n+2):=by
  let P:=fun p:Vec (n+2)×Vec (n+2)=>Ω p.1*(B p.1-B p.2)
  have hP:Integrable P ((sphereLaw n).prod (sphereLaw n)):=pair_response_integrable hmΩ hΩ hmB hM
  have hPm:Measurable P:=(hmΩ.comp measurable_fst).mul ((hmB.comp measurable_fst).sub (hmB.comp measurable_snd))
  have hB:Integrable B (sphereLaw n):=(integrable_const M).mono' hmB.aestronglyMeasurable (Eventually.of_forall hM)
  have hi:Integrable (fun v=>Ω v*B v) (sphereLaw n):=by simpa only [mul_comm] using hΩ.bdd_mul hmB.aestronglyMeasurable ⟨M,hM⟩
  have hA:(∫p,P p ∂(sphereLaw n).prod (sphereLaw n))=∫v,Ω v*B v ∂sphereLaw n:=by
    rw [integral_prod _ hP]
    have he(u:Vec (n+2)):(∫v,P (u,v) ∂sphereLaw n)=Ω u*B u-Ω u*(∫v,B v ∂sphereLaw n):=by
      unfold P
      simp_rw [mul_sub]
      rw [integral_sub (integrable_const _) (hB.const_mul _),integral_const,Measure.real_def,measure_univ,
        ENNReal.toReal_one,one_smul,integral_const_mul]
    simp_rw [he]
    rw [integral_sub hi (hΩ.mul_const _),integral_mul_const,hZero,zero_mul,sub_zero]
  have hMP:MeasurePreserving (framePair n) (frameDomainLaw n) ((sphereLaw n).prod (sphereLaw n)):=
    ⟨framePair_measurable,actual_frame_pair_measure n⟩
  have hI:Integrable (fun p=>P (framePair n p)) (frameDomainLaw n):=
    (hMP.integrable_comp hP.aestronglyMeasurable).mpr hP
  rw [←hA,←hMP.map_eq,integral_map framePair_measurable.aemeasurable hPm.aestronglyMeasurable]
  unfold frameDomainLaw at hI ⊢
  rw [integral_prod _ hI]
  have hQ:∀ᵐQ∂orthoHaar (n+2),Integrable (fun p:Circle×Circle=>P (framePair n (Q,p))) (circleProb.prod (angleLaw n)):=
    hI.prod_right_ae
  apply integral_congr_ae
  filter_upwards [hQ,frame_angular_ae_integrable hΩ] with Q hQI hQΩ
  rw [integral_prod _ hQI]
  have hmQ:Measurable (fun z=>Ω (frameDir n Q z)):= (frame_angular_measurable hmΩ).comp (measurable_const.prodMk measurable_id)
  have hmBQ:Measurable (fun z=>B (frameDir n Q z)):=hmB.comp (frameDir_measurable.comp (measurable_const.prodMk measurable_id))
  exact circleKernel_response hmQ hQΩ hmBQ M (fun _=>hM _) (angleLaw n)
end
end R324
