import R324.ActualCircleRotation
namespace R324
open MeasureTheory Set Metric Matrix TopologicalSpace Finset Filter
open scoped ENNReal NNReal Topology Classical Matrix BigOperators
noncomputable section
variable {n:ℕ}

def polarCircle (a:ℝ):Circle:=
  if ha:a^2≤1 then
    ⟨⟨a,Real.sqrt (1-a^2)⟩,by
      apply mem_sphere_zero_iff_norm.mpr
      change ‖(⟨a,Real.sqrt (1-a^2)⟩:ℂ)‖=1
      rw [Complex.norm_def,Complex.normSq_apply]
      have hs:Real.sqrt (1-a^2)*Real.sqrt (1-a^2)=1-a^2:=Real.mul_self_sqrt (sub_nonneg.mpr ha)
      change Real.sqrt (a*a+Real.sqrt (1-a^2)*Real.sqrt (1-a^2))=1
      rw [hs,show a*a+(1-a^2)=1 by ring,Real.sqrt_one]⟩
  else 1

lemma polarCircle_measurable:Measurable polarCircle:=by
  have hEmb:MeasurableEmbedding (fun z:Circle=>(z:ℂ)):=by
    apply Topology.IsClosedEmbedding.measurableEmbedding
    exact Topology.IsClosedEmbedding.subtypeVal isClosed_sphere
  apply hEmb.measurable_comp_iff.1
  have he:(fun a:ℝ=>(polarCircle a:ℂ))=fun a=>if a^2≤1 then (⟨a,Real.sqrt (1-a^2)⟩:ℂ) else 1:=by
    funext a
    unfold polarCircle
    split_ifs <;> rfl
  change Measurable (fun a:ℝ=>(polarCircle a:ℂ))
  rw [he]
  apply Measurable.ite
  · exact measurableSet_le (measurable_id.pow_const _) measurable_const
  · have heq:(fun a:ℝ=>(⟨a,Real.sqrt (1-a^2)⟩:ℂ))=fun a:ℝ=>Complex.ofReal a+Complex.ofReal (Real.sqrt (1-a^2))*Complex.I:=funext fun a=>(Complex.re_add_im (⟨a,Real.sqrt (1-a^2)⟩:ℂ)).symm
    rw [heq]
    fun_prop
  · exact measurable_const

lemma circleVec_polarCircle {a:ℝ}(ha:a^2≤1):
    circleVec n (polarCircle a)=polarCoord n a:=by simp [circleVec,polarCircle,polarCoord,ha]

def angleLaw (n:ℕ):Measure Circle:=Measure.map polarCircle (cosineLaw n)
instance angleLaw_probability (n:ℕ):IsProbabilityMeasure (angleLaw n):=
  isProbabilityMeasure_map polarCircle_measurable.aemeasurable

lemma cosineLaw_ae_bound (n:ℕ):∀ᵐ a∂cosineLaw n,a^2≤1:=by
  unfold cosineLaw
  rw [ae_map_iff (show AEMeasurable (fun w:Vec (n+2)=>w 0) (sphereLaw n) from (measurable_pi_apply (0:Fin (n+2))).aemeasurable) (show MeasurableSet {a:ℝ|a^2≤1} from measurableSet_le (measurable_id.pow_const _) measurable_const)]
  exact (sphereLaw_ae_unit n).mono fun _ hw=>unit_coord_bound hw

def frameDir (n:ℕ)(Q:O (n+2))(z:Circle):Vec (n+2):=
  Q.val *ᵥ circleVec n z

lemma frameDir_measurable:Measurable (fun p:O (n+2)×Circle=>frameDir n p.1 p.2):=
  ortho_mulVec_measurable.comp (measurable_fst.prodMk (circleVec_measurable.comp measurable_snd))

lemma frameDir_twist (Q:O (n+2))(z w:Circle):
    frameDir n Q (z*w) = frameDir n (Q*circleRotation n z) w:=by
  unfold frameDir
  rw [←circleRotation_mulVec]
  exact mulVec_mulVec _ _ _

lemma frameDir_one (Q:O (n+2)):frameDir n Q 1=Q.val *ᵥ e0 n:=by
  unfold frameDir;rw [circleVec_one]

/-- Actual probability law of independent uniform directions, with exact
Haar random ordered plane and uniform circle rotation. The polar law is
the genuine projection of normalized sphere probability, equivalent to
the classical sine coordinate density. This proof does not assume an
independence premise. -/
theorem actual_frame_pair_lintegral (f:Vec (n+2)×Vec (n+2)→ℝ≥0∞)(hf:Measurable f):
    (∫⁻Q:O (n+2),∫⁻z:Circle,∫⁻w:Circle,
      f (frameDir n Q z,frameDir n Q (z*w)) ∂angleLaw n ∂circleProb ∂orthoHaar (n+2))=
      ∫⁻u:Vec (n+2),∫⁻v:Vec (n+2),f (u,v) ∂sphereLaw n ∂sphereLaw n:=by
  let h:O (n+2)×(Circle×Circle)→ℝ≥0∞:=
    fun p=>f (frameDir n p.1 p.2.1,frameDir n p.1 (p.2.1*p.2.2))
  have hh:Measurable h:=hf.comp ((frameDir_measurable.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
    (frameDir_measurable.comp (measurable_fst.prodMk ((measurable_fst.comp measurable_snd).mul (measurable_snd.comp measurable_snd)))))
  have h2:Measurable (fun p:O (n+2)×Circle=>∫⁻w:Circle,h (p.1,(p.2,w)) ∂angleLaw n):=
    Measurable.lintegral_prod_right (f:=fun (p:O (n+2)×Circle) (w:Circle)=>h (p.1,(p.2,w)))
      (hh.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
  change (∫⁻Q,∫⁻z,∫⁻w,h (Q,(z,w)) ∂angleLaw n ∂circleProb ∂orthoHaar (n+2))=_
  rw [lintegral_lintegral_swap h2.aemeasurable]
  have hShift(z:Circle):(∫⁻Q:O (n+2),∫⁻w:Circle,h (Q,(z,w)) ∂angleLaw n ∂orthoHaar (n+2))=
      ∫⁻Q:O (n+2),∫⁻w:Circle,f (Q.val *ᵥ e0 n,frameDir n Q w) ∂angleLaw n ∂orthoHaar (n+2):=by
    unfold h
    have he(Q:O (n+2))(w:Circle):f (frameDir n Q z,frameDir n Q (z*w))=
        f ((Q*circleRotation n z).val *ᵥ e0 n,frameDir n (Q*circleRotation n z) w):=by
      have h0:frameDir n Q z=(Q*circleRotation n z).val *ᵥ e0 n:=by
        rw [←frameDir_one,←frameDir_twist,mul_one]
      rw [h0,frameDir_twist]
    simp_rw [he]
    exact lintegral_mul_right_eq_self (fun Q:O (n+2)=>∫⁻w:Circle,f (Q.val *ᵥ e0 n,frameDir n Q w) ∂angleLaw n) (circleRotation n z)
  simp_rw [hShift]
  rw [lintegral_const,measure_univ,mul_one]
  have hA(Q:O (n+2)):(∫⁻w:Circle,f (Q.val *ᵥ e0 n,frameDir n Q w) ∂angleLaw n)=
      ∫⁻a:ℝ,f (Q.val *ᵥ e0 n,Q.val *ᵥ polarCoord n a) ∂cosineLaw n:=by
    unfold angleLaw
    have hm:Measurable (fun w:Circle=>f (Q.val *ᵥ e0 n,frameDir n Q w)):=
      hf.comp (measurable_const.prodMk (frameDir_measurable.comp (measurable_const.prodMk measurable_id)))
    rw [lintegral_map hm polarCircle_measurable]
    apply lintegral_congr_ae
    filter_upwards [cosineLaw_ae_bound n] with a ha
    change f (Q.val *ᵥ e0 n,Q.val *ᵥ circleVec n (polarCircle a))=_
    rw [circleVec_polarCircle ha]
  simp_rw [hA]
  exact actual_independent_plane_lintegral f hf

end
end R324
