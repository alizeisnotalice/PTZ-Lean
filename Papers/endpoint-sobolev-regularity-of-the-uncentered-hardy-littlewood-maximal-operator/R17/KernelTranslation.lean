import R17.ProductIBP
import R17.CenterAveraging

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ}

lemma integral_translate_abs_eq (f:X d→ℝ) (h:X d):
    (∫ x,|f (x+h)| ∂volume)=∫ x,|f x| ∂volume := by
  exact (measurePreserving_add_right (volume:Measure (X d)) h).integral_comp
    (measurableEmbedding_addRight _) (fun x=>|f x|)

/-- Actual L¹ translation modulus of a compactly supported Lipschitz density.
Both the small-translation and large-translation bounds hold globally. -/
theorem compact_lip_L1_translation {f:X d→ℝ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f) :
    ∃ C:ℝ,0≤C ∧ ∀ h:X d,
      (∫ x,|f (x+h)-f x| ∂volume)≤C*min 1 ‖h‖ := by
  obtain ⟨R,hR⟩ := (Metric.isBounded_iff_subset_closedBall (0:X d)).mp hS.isBounded
  let W:=closedBall (0:X d) (R+1)
  let C₁:ℝ:=(volume W).toReal*(K:ℝ)
  let C₂:ℝ:=2*∫ x,|f x| ∂volume
  have h1 : 0≤C₁:=mul_nonneg ENNReal.toReal_nonneg K.coe_nonneg
  have h2 :0≤C₂:=mul_nonneg (by norm_num) (integral_nonneg fun _=>abs_nonneg _)
  refine ⟨max C₁ C₂,h1.trans (le_max_left _ _),?_⟩
  intro h
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hS
  have hi:Integrable (fun x=>f (x+h)) volume :=
    ((measurePreserving_add_right (volume:Measure (X d)) h).integrable_comp_emb
      (measurableEmbedding_addRight _)).mpr hfi
  have hdiff:Integrable (fun x=>|f (x+h)-f x|) volume := (hi.sub hfi).abs
  by_cases hh:‖h‖≤1
  · rw [min_eq_right hh]
    have hs : ∀ x, |f (x+h)-f x|≤W.indicator (fun _=>(K:ℝ)*‖h‖) x := by
      intro x
      by_cases hx:x∈W
      · rw [indicator_of_mem hx]
        exact by simpa [Real.dist_eq,dist_eq_norm] using hf.dist_le_mul (x+h) x
      · rw [indicator_of_notMem hx]
        have hn : R+1<‖x‖ := lt_of_not_ge (by intro H;apply hx;simpa [W] using H)
        have hxR : x∉closedBall (0:X d) R := by
          intro H
          have h' : ‖x‖≤R:=by simpa using H
          linarith
        have hyR : x+h∉closedBall (0:X d) R := by
          intro H
          have h':‖x+h‖≤R:=by simpa using H
          have ht:‖x‖≤‖x+h‖+‖h‖:=by simpa using norm_sub_le (x+h) h
          linarith
        have hx0 : f x=0 := by
          by_contra hfn
          exact hxR (hR (subset_tsupport f hfn))
        have hy0 : f (x+h)=0 := by
          by_contra hfn
          exact hyR (hR (subset_tsupport f hfn))
        simp [hx0,hy0]
    have hI : Integrable (W.indicator (fun _=>(K:ℝ)*‖h‖)) volume := by
      rw [integrable_indicator_iff (show MeasurableSet W from measurableSet_closedBall)]
      exact integrableOn_const measure_closedBall_lt_top.ne
    have hmono:=integral_mono hdiff hI hs
    rw [integral_indicator (show MeasurableSet W from measurableSet_closedBall),setIntegral_const,
      smul_eq_mul] at hmono
    have H:(∫ x,|f (x+h)-f x| ∂volume)≤C₁*‖h‖:=by
      simpa [C₁,Measure.real_def,mul_assoc] using hmono
    exact H.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rw [min_eq_left (le_of_not_ge hh),mul_one]
    have hmono := integral_mono hdiff (hi.abs.add hfi.abs) (fun x=>abs_sub _ _)
    change (∫ x,|f (x+h)-f x| ∂volume)≤(∫ x,|f (x+h)|+|f x| ∂volume) at hmono
    rw [integral_add hi.abs hfi.abs,integral_translate_abs_eq] at hmono
    exact (show (∫ x,|f (x+h)-f x| ∂volume)≤C₂ by dsimp [C₂];linarith).trans (le_max_right _ _)

/-- Actual spatial kernel after averaging translations in a centre
velocity. κ can be discontinuous; compact Lipschitz density permits
the needed translated-kernel estimate without differentiating κ. -/
def centerKernel (f κ:X d→ℝ) (u:ℝ) (y:X d):ℝ :=
    ∫ z,f z*κ (y+u • z) ∂volume

theorem centerKernel_shift_identity (f κ:X d→ℝ) {u:ℝ} (hu:u≠0)
    (y h:X d):
    centerKernel f κ u (y+h)=∫ z,f (z-u⁻¹ • h)*κ (y+u • z) ∂volume := by
  let k:=u⁻¹ • h
  let H:X d→ℝ:=fun z=>f (z-k)*κ (y+u • z)
  have hc : (fun z=>f z*κ (y+h+u • z))=(fun z=>H (z+k)) := by
    funext z
    dsimp [H,k]
    rw [add_sub_cancel_right,smul_add,smul_smul,mul_inv_cancel₀ hu,one_smul]
    congr 1
    abel
  unfold centerKernel
  rw [hc]
  exact (measurePreserving_add_right (volume:Measure (X d)) k).integral_comp
    (measurableEmbedding_addRight _) H

theorem centerKernel_integrable {f κ:X d→ℝ} {B:ℝ} (hB:0≤B)
    (hκ:Measurable κ) (hKb:∀z,‖κ z‖≤B) (hf:Integrable f volume)
    (u:ℝ) (y:X d):
    Integrable (fun z=>f z*κ (y+u • z)) volume := by
  apply (hf.norm.mul_const B).mono'
  · exact (hf.aestronglyMeasurable.mul (hκ.comp (by fun_prop)).aestronglyMeasurable)
  · apply Eventually.of_forall
    intro z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hKb _) (norm_nonneg _)

theorem centerKernel_modulus {f κ:X d→ℝ} {K:ℝ≥0} {B:ℝ}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f)
    (hκ:Measurable κ) (hB:0≤B) (hKb:∀ y,‖κ y‖≤B) :
    ∃ C:ℝ,0≤C ∧ ∀ {u:ℝ},u≠0 → ∀ y h:X d,
      |centerKernel f κ u (y+h)-centerKernel f κ u y|≤
        B*C*min 1 (‖h‖/|u|) := by
  obtain ⟨C,hC,hmod⟩ := compact_lip_L1_translation hf hS
  refine ⟨C,hC,?_⟩
  intro u hu y h
  rw [centerKernel_shift_identity f κ hu,centerKernel]
  let k:=u⁻¹ • h
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hS
  have hi:Integrable (fun z=>f (z-k)) volume := by
    simpa only [sub_eq_add_neg] using
      ((measurePreserving_add_right (volume:Measure (X d)) (-k)).integrable_comp_emb
        (measurableEmbedding_addRight _)).mpr hfi
  have h1:=centerKernel_integrable hB hκ hKb hi u y
  have h2:=centerKernel_integrable hB hκ hKb hfi u y
  rw [←integral_sub h1 h2,←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hI : Integrable (fun z=>|f (z-k)-f z| *B) volume :=
    (hi.sub hfi).abs.mul_const B
  have hdiff:Integrable (fun z=>‖f (z-k)*κ (y+u • z)-f z*κ (y+u • z)‖) volume :=
    (h1.sub h2).norm
  have hm:=integral_mono hdiff hI (fun z=>by
    rw [←sub_mul,norm_mul,Real.norm_eq_abs (f (z-k)-f z)]
    exact mul_le_mul_of_nonneg_left (hKb _) (abs_nonneg _))
  rw [integral_mul_const] at hm
  have he : ‖-k‖=‖h‖/|u| := by
    dsimp [k]
    rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_inv,div_eq_inv_mul]
  have hh := hmod (-k)
  rw [he] at hh
  have H := mul_le_mul_of_nonneg_right hh hB
  have heq : (fun z=>|f (z+-k)-f z|)=(fun z=>|f (z-k)-f z|) := by funext z;simp only [sub_eq_add_neg]
  rw [heq] at H
  exact hm.trans (by linarith)

end
end R17
