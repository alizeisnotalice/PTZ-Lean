import R324.ActualFramePairLaw
namespace R324
open MeasureTheory Set Metric Matrix TopologicalSpace Finset Filter
open scoped ENNReal NNReal Topology Classical Matrix BigOperators
noncomputable section
variable {n:ℕ}

def frameDomainLaw (n:ℕ):Measure (O (n+2)×(Circle×Circle)):=
  (orthoHaar (n+2)).prod (circleProb.prod (angleLaw n))
def framePair (n:ℕ)(p:O (n+2)×(Circle×Circle)):Vec (n+2)×Vec (n+2):=
  (frameDir n p.1 p.2.1,frameDir n p.1 (p.2.1*p.2.2))
lemma framePair_measurable:Measurable (framePair n):=
  (frameDir_measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    (frameDir_measurable.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).mul (measurable_snd.comp measurable_snd))))

theorem actual_frame_pair_measure (n:ℕ):
    Measure.map (framePair n) (frameDomainLaw n)=(sphereLaw n).prod (sphereLaw n):=by
  ext s hs
  let f:Vec (n+2)×Vec (n+2)→ℝ≥0∞:=s.indicator (fun _=>1)
  have hf:Measurable f:=measurable_const.indicator hs
  have h:=actual_frame_pair_lintegral (n:=n) f hf
  have hP:Measurable (fun p:O (n+2)×(Circle×Circle)=>f (framePair n p)):=hf.comp framePair_measurable
  have h1:(∫⁻p,f (framePair n p) ∂frameDomainLaw n)=
      ∫⁻Q:O (n+2),∫⁻z:Circle,∫⁻w:Circle,f (frameDir n Q z,frameDir n Q (z*w)) ∂angleLaw n ∂circleProb ∂orthoHaar (n+2):=by
    unfold frameDomainLaw
    rw [lintegral_prod _ hP.aemeasurable]
    apply lintegral_congr
    intro Q
    have hM:Measurable (fun p:Circle×Circle=>f (framePair n (Q,p))):=hP.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hM.aemeasurable]
    rfl
  have h2:(∫⁻p,f p ∂(sphereLaw n).prod (sphereLaw n))=
      ∫⁻u:Vec (n+2),∫⁻v:Vec (n+2),f (u,v) ∂sphereLaw n ∂sphereLaw n:=lintegral_prod _ hf.aemeasurable
  have h3:(∫⁻p,f p ∂Measure.map (framePair n) (frameDomainLaw n))=
      ∫⁻p,f p ∂(sphereLaw n).prod (sphereLaw n):=
    (lintegral_map hf framePair_measurable).trans (h1.trans (h.trans h2.symm))
  change (Measure.map (framePair n) (frameDomainLaw n)) s=((sphereLaw n).prod (sphereLaw n)) s
  change (∫⁻p,s.indicator (1:(Vec (n+2)×Vec (n+2))→ℝ≥0∞) p ∂Measure.map (framePair n) (frameDomainLaw n))=(∫⁻p,s.indicator (1:(Vec (n+2)×Vec (n+2))→ℝ≥0∞) p ∂(sphereLaw n).prod (sphereLaw n)) at h3
  simpa only [lintegral_indicator_one hs] using h3

theorem actual_frame_marginal (n:ℕ):
    Measure.map (fun p:O (n+2)×Circle=>frameDir n p.1 p.2)
      ((orthoHaar (n+2)).prod circleProb)=sphereLaw n:=by
  ext s hs
  let f:Vec (n+2)→ℝ≥0∞:=s.indicator (fun _=>1)
  have hf:Measurable f:=measurable_const.indicator hs
  have hM:Measurable (fun p:O (n+2)×Circle=>f (frameDir n p.1 p.2)):=hf.comp frameDir_measurable
  have hEq(z:Circle):(∫⁻Q:O (n+2),f (frameDir n Q z) ∂orthoHaar (n+2))=∫⁻w,f w ∂sphereLaw n:=by
    unfold frameDir
    rw [←lintegral_map hf (ortho_fixed_vec_measurable (circleVec n z)),sphereLaw_of_unit n (circleVec_unit z)]
  have h0:(∫⁻p,f p ∂Measure.map (fun p:O (n+2)×Circle=>frameDir n p.1 p.2) ((orthoHaar (n+2)).prod circleProb))=∫⁻w,f w ∂sphereLaw n:=by
    rw [lintegral_map hf frameDir_measurable,lintegral_prod _ hM.aemeasurable,
      lintegral_lintegral_swap hM.aemeasurable]
    simp_rw [hEq,lintegral_const,measure_univ,mul_one]
  change (∫⁻p,s.indicator (1:Vec (n+2)→ℝ≥0∞) p ∂Measure.map (fun p:O (n+2)×Circle=>frameDir n p.1 p.2) ((orthoHaar (n+2)).prod circleProb))=(∫⁻p,s.indicator (1:Vec (n+2)→ℝ≥0∞) p ∂sphereLaw n) at h0
  simpa only [lintegral_indicator_one hs] using h0
end
end R324
