import R17.JointAverageStability
import R17.BVContactMassAC
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap
open R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2300000
variable {d:ℕ} [Nonempty (Fin d)]

lemma WeakGradient.sub {u w:X d→ℝ}{F H:X d→X d}
    (hu:LocallyIntegrable u volume)(hw:LocallyIntegrable w volume)
    (hF:WeakGradient u F)(hH:WeakGradient w H):
    WeakGradient (fun x=>u x-w x) (fun x=>F x-H x):=by
  refine ⟨hF.1.sub hH.1,?_⟩
  intro φ hφ hK v
  have hφ1:ContDiff ℝ 1 φ:=hφ.of_le (by norm_num)
  have hIu:=local_test_product_integrable hu φ hφ1 hK v
  have hIw:=local_test_product_integrable hw φ hφ1 hK v
  have haveF:Integrable (fun x=>@inner ℝ _ _ (F x) v) volume:=by
    have H:Integrable (fun x=>(innerSL ℝ v) (F x)) volume:=(innerSL ℝ v).integrable_comp hF.1
    simpa only [innerSL_apply,real_inner_comm v] using H
  have haveH:Integrable (fun x=>@inner ℝ _ _ (H x) v) volume:=by
    have H':Integrable (fun x=>(innerSL ℝ v) (H x)) volume:=(innerSL ℝ v).integrable_comp hH.1
    simpa only [innerSL_apply,real_inner_comm v] using H'
  obtain ⟨C,hC⟩:=hK.exists_bound_of_continuous hφ.continuous
  have hIF:=haveF.bdd_mul hφ.continuous.aestronglyMeasurable ⟨C,hC⟩
  have hIH:=haveH.bdd_mul hφ.continuous.aestronglyMeasurable ⟨C,hC⟩
  change -(∫x,(u x-w x)*fderiv ℝ φ x v ∂volume)=∫x,φ x*@inner ℝ _ _ (F x-H x) v ∂volume
  simp_rw [sub_mul,inner_sub_left,mul_sub]
  rw [integral_sub hIu hIw,integral_sub hIF hIH]
  linarith [hF.2 φ hφ hK v,hH.2 φ hφ hK v]

lemma weakGradient_compact_lipschitz {f:X d→ℝ}{K:ℝ≥0}
    (hf:LipschitzWith K f)(hS:HasCompactSupport f):
    WeakGradient f (gradient f):=by
  have hM:Measurable (gradient f):=(InnerProductSpace.toDual ℝ (X d)).symm.continuous.measurable.comp (measurable_fderiv ℝ f)
  refine ⟨⟨hM.aestronglyMeasurable,(hasFiniteIntegral_norm_iff _).mp (lipschitz_compact_gradient_norm_integrable hf hS).2⟩,?_⟩
  intro φ hφ hK v
  have hφ1:ContDiff ℝ 1 φ:=hφ.of_le (by norm_num)
  obtain ⟨L,hL⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hK hφ1 (by norm_num)
  obtain ⟨B,hB⟩:=hS.exists_bound_of_continuous hf.continuous
  obtain ⟨C,hC⟩:=hK.exists_bound_of_continuous hφ.continuous
  let B':ℝ≥0:=⟨max B 0,le_max_right _ _⟩
  let C':ℝ≥0:=⟨max C 0,le_max_right _ _⟩
  have hB':∀x,‖f x‖≤B':=fun x=>(hB x).trans (le_max_left _ _)
  have hC':∀x,‖φ x‖≤C':=fun x=>(hC x).trans (le_max_left _ _)
  rw [lipschitz_product_IBP hf hL hB' hC' hK v,neg_neg]
  simp_rw [actual_gradient_inner]

/-- Genuine distributional gradient locality on arbitrary measurable
pointwise contact sets, taking the Lebesgue-a.e. meaning of all data. -/
theorem weakGradient_eq_on_contact {u w:X d→ℝ}{F H:X d→X d}
    (hu:LocallyIntegrable u volume)(hw:LocallyIntegrable w volume)
    (hF:WeakGradient u F)(hH:WeakGradient w H)
    (hmF:Measurable F)(hmH:Measurable H)
    {A:Set (X d)}(hA:MeasurableSet A)(hContact:∀ᵐ x∂(volume:Measure (X d)).restrict A,u x=w x):
    ∀ᵐ x∂(volume:Measure (X d)).restrict A,F x=H x:=by
  let D:=densityPolar volume (fun x=>F x-H x) (hmF.sub hmH) (hF.sub hu hw hH).1 (hF.sub hu hw hH).2
  have hAC:D.mass≪volume:=withDensity_absolutelyContinuous _ _
  let Z:PolarGradient univ (fun _:X d=>(0:ℝ)):=densityPolar volume (fun _:X d=>0) measurable_const
    (integrable_zero _ _ _) (by intro φ hφ hK v;simp)
  have hC:∀ᵐ x∂(volume:Measure (X d)).restrict A,u x-w x=0:=hContact.mono fun _ hx=>sub_eq_zero.mpr hx
  have H0:=actualBV_ac_contact_mass_le (hu.sub hw) (locallyIntegrable_const 0) D Z hAC hA hC
  have hZ:Z.mass A=0:=by
    change vectorDensity volume (fun _:X d=>(0:X d)) A=0
    simp [vectorDensity]
  rw [hZ] at H0
  have h0:vectorDensity volume (fun x=>F x-H x) A=0:=le_antisymm H0 (zero_le _)
  filter_upwards [vectorDensity_zero_ae (hmF.sub hmH) hA h0] with x hx
  exact sub_eq_zero.mp hx

end
end R17
