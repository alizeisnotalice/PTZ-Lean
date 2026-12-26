import R324.ActualPlaneCoordinates
import R324.ActualFrameOrlicz
import R324.ActualWeightedJumpAverage
namespace R324
open MeasureTheory Set Metric Matrix TopologicalSpace Filter
open scoped ENNReal NNReal Topology Classical Matrix BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {n N:ℕ}

lemma frameKernel_joint_measurable {Ω:Vec (n+2)→ℂ}(hm:Measurable Ω):
    Measurable (fun p:O (n+2)×Circle=>frameKernelComplex Ω p.1 p.2):=by
  unfold frameKernelComplex circleKernel
  apply (frame_angular_measurable hm).sub
  have h:Measurable (fun p:(O (n+2)×Circle)×Circle=>Ω (frameDir n p.1.1 (p.1.2*p.2⁻¹))):=
    (frame_angular_measurable hm).comp ((measurable_fst.fst).prodMk ((measurable_fst.snd).mul measurable_snd.inv))
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=angleLaw n)).measurable

lemma frameKernel_joint_integrable {Ω:Vec (n+2)→ℂ}(hm:Measurable Ω)(hΩ:Integrable Ω (sphereLaw n)):
    Integrable (fun p:O (n+2)×Circle=>frameKernelComplex Ω p.1 p.2)
      ((orthoHaar (n+2)).prod circleProb):=by
  unfold frameKernelComplex circleKernel
  apply (frame_angular_integrable hΩ).sub
  let F:(O (n+2)×Circle)×Circle→ℂ:=fun p=>Ω (frameDir n p.1.1 (p.1.2*p.2⁻¹))
  have hf:Measurable F:=(frame_angular_measurable hm).comp
    ((measurable_fst.fst).prodMk ((measurable_fst.snd).mul measurable_snd.inv))
  have hMP(w:Circle):MeasurePreserving (fun p:O (n+2)×Circle=>(p.1,p.2*w⁻¹))
      ((orthoHaar (n+2)).prod circleProb) ((orthoHaar (n+2)).prod circleProb):=
    (MeasurePreserving.id _).prod (⟨measurable_id.mul_const _,map_mul_right_eq_self _ _⟩:
      MeasurePreserving (fun z:Circle=>z*w⁻¹) circleProb circleProb)
  have hI(w:Circle):Integrable (fun p:O (n+2)×Circle=>F (p,w)) ((orthoHaar (n+2)).prod circleProb):=
    ((hMP w).integrable_comp (frame_angular_integrable hΩ).aestronglyMeasurable).mpr (frame_angular_integrable hΩ)
  have hInt:Integrable F (((orthoHaar (n+2)).prod circleProb).prod (angleLaw n)):=by
    apply (integrable_prod_iff' hf.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall hI,?_⟩
    have he:∀w:Circle,(∫p:O (n+2)×Circle,‖F (p,w)‖ ∂(orthoHaar (n+2)).prod circleProb)=
        ∫p:O (n+2)×Circle,‖Ω (frameDir n p.1 p.2)‖ ∂(orthoHaar (n+2)).prod circleProb:=by
      intro w
      calc
        _=∫p:O (n+2)×Circle,‖Ω (frameDir n p.1 p.2)‖ ∂Measure.map (fun p:O (n+2)×Circle=>(p.1,p.2*w⁻¹)) ((orthoHaar (n+2)).prod circleProb):=
          (integral_map (hMP w).measurable.aemeasurable (frame_angular_measurable hm).norm.aestronglyMeasurable).symm
        _=_:=by rw [(hMP w).map_eq]
    simp_rw [he]
    exact integrable_const _
  exact hInt.integral_prod_left

lemma radialResponse_joint_measurable {f:Vec (n+2)→ℂ}(hm:Measurable f)(ε R:ℝ):
    Measurable (fun p:Vec (n+2)×Vec (n+2)=>radialResponse f p.1 ε R p.2):=by
  have h:Measurable (fun p:(Vec (n+2)×Vec (n+2))×ℝ=>p.2⁻¹ • f (p.1.1-p.2 • p.1.2)):=
    measurable_snd.inv.smul (hm.comp ((measurable_fst.fst).sub (measurable_snd.smul measurable_fst.snd)))
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc ε R))).measurable

lemma planarTruncation_joint_measurable {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)
    (ε R:ℝ):Measurable (fun p:O (n+2)×Vec (n+2)=>planarTruncation Ω f p.1 ε R p.2):=by
  have hA:Measurable (fun p:(O (n+2)×Vec (n+2))×Circle=>frameKernelComplex Ω p.1.1 p.2):=
    (frameKernel_joint_measurable hmΩ).comp ((measurable_fst.fst).prodMk measurable_snd)
  have hB:Measurable (fun p:(O (n+2)×Vec (n+2))×Circle=>radialResponse f p.1.2 ε R (frameDir n p.1.1 p.2)):=
    (radialResponse_joint_measurable hmf ε R).comp ((measurable_fst.snd).prodMk
      (frameDir_measurable.comp ((measurable_fst.fst).prodMk measurable_snd)))
  exact ((hA.mul hB).stronglyMeasurable.integral_prod_right' (ν:=circleProb)).measurable

lemma planarTruncation_integrable_frame {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hΩ:Integrable Ω (sphereLaw n))
    (hmf:Measurable f){M:ℝ}(hM:∀x,‖f x‖≤M)(x:Vec (n+2)){ε R:ℝ}(hε:0<ε)(hR:ε<R):
    Integrable (fun Q=>planarTruncation Ω f Q ε R x) (orthoHaar (n+2)):=by
  let B:O (n+2)×Circle→ℂ:=fun p=>radialResponse f x ε R (frameDir n p.1 p.2)
  have hb:Measurable B:=(radialResponse_measurable hmf x ε R).comp frameDir_measurable
  have hI:Integrable (fun p:O (n+2)×Circle=>frameKernelComplex Ω p.1 p.2*B p)
      ((orthoHaar (n+2)).prod circleProb):=by
    simpa only [mul_comm] using (frameKernel_joint_integrable hmΩ hΩ).bdd_mul hb.aestronglyMeasurable
      ⟨ε⁻¹*M*(R-ε),fun p=>radialResponse_bound hmf x hε hR hM _⟩
  exact hI.integral_prod_left

def planeAnnulus (K:Circle→ℂ)(g:Vec 2→ℂ)(ε R:ℝ)(x:Vec 2):ℂ:=
  ∫z,K z*radialResponse g x ε R (circleVec 0 z) ∂circleProb

lemma actual_slice_planarTruncation (Ω f:Vec (n+2)→ℂ)(Q:O (n+2))(x:Vec 2)(y:Vec n)(ε R:ℝ):
    planarTruncation Ω f Q ε R (frameChart Q (x,y))=
      planeAnnulus (frameKernelComplex Ω Q) (sliceFunction Q f y) ε R x:=by
  unfold planarTruncation planeAnnulus
  simp_rw [actual_slice_radialResponse]

lemma angularTruncation_measurable {Ω f:Vec (n+2)→ℂ}(hmΩ:Measurable Ω)(hmf:Measurable f)(ε R:ℝ):
    Measurable (angularTruncation Ω f ε R):=by
  unfold angularTruncation
  exact (((hmΩ.comp measurable_snd).mul (radialResponse_joint_measurable hmf ε R)).stronglyMeasurable.integral_prod_right' (ν:=sphereLaw n)).measurable

lemma planeAnnulus_measurable {K:Circle→ℂ}{g:Vec 2→ℂ}(hmK:Measurable K)(hmg:Measurable g)(ε R:ℝ):
    Measurable (planeAnnulus K g ε R):=by
  unfold planeAnnulus
  have hb:Measurable (fun p:Vec 2×Circle=>radialResponse g p.1 ε R (circleVec 0 p.2)):=
    (radialResponse_joint_measurable hmg ε R).comp
      (measurable_fst.prodMk ((circleVec_measurable (n:=0)).comp measurable_snd))
  exact (((hmK.comp measurable_snd).mul hb).stronglyMeasurable.integral_prod_right' (ν:=circleProb)).measurable
end
end R324
