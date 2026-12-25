import R136.BVAxialProfile
import Mathlib.Topology.Order.LeftRightLim
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap Function
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1900000

lemma axial_hyperplane_null {d:ℕ} (e:BVSpace d) (he:‖e‖=1) (t:ℝ):
    volume {x:BVSpace d|@inner ℝ _ _ e x=t}=0:=by
  let K:=LinearMap.ker (innerSL ℝ e).toLinearMap
  have hK:K≠⊤:=by
    intro H
    have hu:e∈K:=H.symm ▸ Submodule.mem_top
    change @inner ℝ _ _ e e=0 at hu
    rw [real_inner_self_eq_norm_sq,he] at hu
    norm_num at hu
  have H: {x:BVSpace d|@inner ℝ _ _ e x=t}=(fun x=>x-t•e) ⁻¹' (K:Set (BVSpace d)):=by
    ext x
    change @inner ℝ _ _ e x=t ↔ @inner ℝ _ _ e (x-t•e)=0
    rw [inner_sub_right,axial_point_coord e he,sub_eq_zero]
  rw [H]
  simp_rw [sub_eq_add_neg,measure_preimage_add_right]
  exact Measure.addHaar_submodule volume K hK

lemma axial_countable_null {d:ℕ} (e:BVSpace d) (he:‖e‖=1) {S:Set ℝ} (hS:S.Countable):
    ∀ᵐ x ∂volume,@inner ℝ _ _ e x∉S:=by
  rw [ae_iff]
  have H:{x:BVSpace d|¬(@inner ℝ _ _ e x∉S)}=⋃ t∈S,{x|@inner ℝ _ _ e x=t}:=by
    ext x;simp
  rw [H,measure_biUnion_null_iff hS]
  exact fun t _=>axial_hyperplane_null e he t

lemma leftLim_leftContinuous {F:ℝ→ℝ} (hF:Monotone F) (t:ℝ):
    ContinuousWithinAt (leftLim F) (Iic t) t:=by
  rw [←Iio_insert,continuousWithinAt_insert_self]
  apply hF.leftLim.continuousWithinAt_Iio_iff_leftLim_eq.mpr
  apply le_antisymm (hF.leftLim.leftLim_le le_rfl)
  rw [hF.leftLim_eq_sSup (nhdsLT_neBot t).ne]
  apply csSup_le ((nonempty_Iio (a:=t)).image F)
  rintro _ ⟨s,hs,rfl⟩
  obtain ⟨z,hsz,hzt⟩:=exists_between (show s<t from hs)
  exact (hF.le_leftLim hsz).trans (hF.leftLim.le_leftLim hzt)

lemma leftLim_ae_axial_eq {d:ℕ} (F:ℝ→ℝ) (hF:Monotone F) (e:BVSpace d) (he:‖e‖=1):
    ∀ᵐ x ∂volume,leftLim F (@inner ℝ _ _ e x)=F (@inner ℝ _ _ e x):=by
  filter_upwards [axial_countable_null e he hF.countable_not_continuousAt] with x hx
  have H:ContinuousAt F (@inner ℝ _ _ e x):=by simpa using hx
  exact hF.continuousWithinAt_Iio_iff_leftLim_eq.mp H.continuousWithinAt

/-- An actual left-continuous global monotone representative on every
strictly smaller ball. Clamping the profile outside a compact interior
interval and removing its countable discontinuity fibers preserves the
function in Lebesgue almost-everywhere sense. -/
theorem axialDistribution_left_profile {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    {r R:ℝ} (hr:0< r) (hR:r< R) (e:BVSpace d) (he:‖e‖=1) (hA:AxialDistribution (ball 0 R) u e):
    ∃ F:ℝ→ℝ,Monotone F ∧ (∀ t,ContinuousWithinAt F (Iic t) t) ∧
      (∀ᵐ x ∂volume.restrict (ball (0:BVSpace d) r),u x=F (@inner ℝ _ _ e x)):=by
  obtain ⟨F,hF,hEq⟩:=axialDistribution_monotone_profile hu R e he hA
  let C:=fun t:ℝ=>max (-r) (min r t)
  have hC:Monotone C:=fun s t h=>max_le_max_left _ (min_le_min_left _ h)
  have hCr(t:ℝ):C t∈Ioo (-R) R:=by
    constructor
    · exact (by linarith: -R< -r).trans_le (le_max_left _ _)
    · exact (max_lt_iff.mpr ⟨by linarith,(min_le_left r t).trans_lt hR⟩)
  let P:=F ∘ C
  have hP:Monotone P:=fun s t h=>hF (hCr s) (hCr t) (hC h)
  refine ⟨leftLim P,hP.leftLim,leftLim_leftContinuous hP,?_⟩
  have hEq':∀ᵐ x ∂volume.restrict (ball (0:BVSpace d) r),u x=F (@inner ℝ _ _ e x):=
    ae_mono (Measure.restrict_mono (ball_subset_ball hR.le) (le_refl _)) hEq
  filter_upwards [hEq',ae_restrict_of_ae (leftLim_ae_axial_eq P hP e he),ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:BVSpace d)) (ε:=r))] with x hx hPx hxB
  have H:=axialCoord_mem e he hxB
  have hCeq:C (@inner ℝ _ _ e x)=@inner ℝ _ _ e x:=by unfold C;rw [min_eq_right H.2.le,max_eq_right H.1.le]
  rw [hx,hPx]
  change F (@inner ℝ _ _ e x)=F (C (@inner ℝ _ _ e x))
  rw [hCeq]

end
end R136
