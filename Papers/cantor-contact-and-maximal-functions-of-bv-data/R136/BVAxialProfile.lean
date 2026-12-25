import R136.BVAxialSmooth
import Mathlib.Topology.Instances.EReal.Lemmas
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 2000000

lemma axialCoord_mem {d:ℕ} (e:BVSpace d) (he:‖e‖=1) {R:ℝ} {x:BVSpace d}
    (hx:x∈ball (0:BVSpace d) R):@inner ℝ _ _ e x∈Ioo (-R) R:=by
  have H:|@inner ℝ _ _ e x| ≤ ‖x‖:=by simpa [he] using abs_real_inner_le_norm e x
  have H':‖x‖< R:=by simpa [mem_ball,dist_zero_right] using hx
  exact abs_lt.mp (H.trans_lt H')

lemma axial_point_coord {d:ℕ} (e:BVSpace d) (he:‖e‖=1) (t:ℝ):
    @inner ℝ _ _ e (t•e)=t:=by rw [real_inner_smul_right,real_inner_self_eq_norm_sq,he,one_pow,mul_one]

lemma axial_point_mem {d:ℕ} (e:BVSpace d) (he:‖e‖=1) {R t:ℝ} (ht:t∈Ioo (-R) R):
    t•e∈ball (0:BVSpace d) R:=by rw [mem_ball,dist_zero_right,norm_smul,he,mul_one,Real.norm_eq_abs,abs_lt];exact ht

def erealAxialProfile {d:ℕ} (u:BVSpace d→ℝ) (e:BVSpace d) (t:ℝ):EReal:=
  limsup (fun n:ℕ=>(mollification u n (t•e):EReal)) atTop

lemma erealAxialProfile_monotone {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (R:ℝ) (e:BVSpace d) (he:‖e‖=1) (hA:AxialDistribution (ball 0 R) u e):
    MonotoneOn (erealAxialProfile u e) (Ioo (-R) R):=by
  intro s hs t ht hst
  have hδ:0< min (R-|s|) (R-|t|):=lt_min (sub_pos.mpr (abs_lt.mpr hs)) (sub_pos.mpr (abs_lt.mpr ht))
  have H:∀ᶠ n in atTop,(mollification u n (s•e):EReal)  ≤  (mollification u n (t•e):EReal):=by
    filter_upwards [(shrinkingBump_radius_tends d).eventually (Iio_mem_nhds hδ)] with n hn
    have hs':s∈Ioo (-(R-(shrinkingBump d n).rOut)) (R-(shrinkingBump d n).rOut):=abs_lt.mp (by linarith [hn.trans_le (min_le_left _ _)])
    have ht':t∈Ioo (-(R-(shrinkingBump d n).rOut)) (R-(shrinkingBump d n).rOut):=abs_lt.mp (by linarith [hn.trans_le (min_le_right _ _)])
    exact_mod_cast (axial_smoothed_profile_monotone hu R e he hA n hs' ht' hst)
  exact limsup_le_limsup H

lemma erealAxialProfile_ae_eq {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (R:ℝ) (e:BVSpace d) (he:‖e‖=1) (hA:AxialDistribution (ball 0 R) u e):
    ∀ᵐ x ∂volume.restrict (ball (0:BVSpace d) R),erealAxialProfile u e (@inner ℝ _ _ e x)=(u x:EReal):=by
  filter_upwards [ae_restrict_of_ae (mollification_ae_tends hu),ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:BVSpace d)) (ε:=R))] with x hx hxB
  have hδ:0< R-‖x‖:=sub_pos.mpr (by simpa [mem_ball,dist_zero_right] using hxB)
  have HE:(fun n:ℕ=>mollification u n ((@inner ℝ _ _ e x)•e))=ᶠ[atTop]fun n=>mollification u n x:=by
    filter_upwards [(shrinkingBump_radius_tends d).eventually (Iio_mem_nhds hδ)] with n hn
    have hx':x∈ball (0:BVSpace d) (R-(shrinkingBump d n).rOut):=by
      rw [mem_ball,dist_zero_right];linarith
    exact (axial_mollification_profile hu R e he hA n x hx').symm
  have HT:Tendsto (fun n=>mollification u n ((@inner ℝ _ _ e x)•e)) atTop (𝓝 (u x)):=hx.congr' HE.symm
  exact (continuous_coe_real_ereal.continuousAt.tendsto.comp HT).limsup_eq

lemma axial_left_slab_pos {d:ℕ} (e:BVSpace d) (he:‖e‖=1) {R t:ℝ} (ht:t∈Ioo (-R) R):
    0< volume (ball (0:BVSpace d) R∩{x|@inner ℝ _ _ e x< t}) :=by
  have hO:IsOpen (ball (0:BVSpace d) R∩{x|@inner ℝ _ _ e x< t}):=
    isOpen_ball.inter (isOpen_lt (continuous_const.inner continuous_id) continuous_const)
  apply hO.measure_pos volume
  let s:=(-R+t)/2
  have hs:s∈Ioo (-R) R:=⟨by dsimp [s];linarith [ht.1],by dsimp [s];linarith [ht.1,ht.2]⟩
  refine ⟨s•e,axial_point_mem e he hs,?_⟩
  change @inner ℝ _ _ e (s•e)< t
  rw [axial_point_coord e he];dsimp [s];linarith [ht.1]

lemma axial_right_slab_pos {d:ℕ} (e:BVSpace d) (he:‖e‖=1) {R t:ℝ} (ht:t∈Ioo (-R) R):
    0< volume (ball (0:BVSpace d) R∩{x|t< @inner ℝ _ _ e x}) :=by
  have hO:IsOpen (ball (0:BVSpace d) R∩{x|t< @inner ℝ _ _ e x}):=
    isOpen_ball.inter (isOpen_lt continuous_const (continuous_const.inner continuous_id))
  apply hO.measure_pos volume
  let s:=(R+t)/2
  have hs:s∈Ioo (-R) R:=⟨by dsimp [s];linarith [ht.1,ht.2],by dsimp [s];linarith [ht.2]⟩
  refine ⟨s•e,axial_point_mem e he hs,?_⟩
  change t< @inner ℝ _ _ e (s•e)
  rw [axial_point_coord e he];dsimp [s];linarith [ht.2]

lemma erealAxialProfile_finite {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (R:ℝ) (e:BVSpace d) (he:‖e‖=1) (hA:AxialDistribution (ball 0 R) u e)
    {t:ℝ} (ht:t∈Ioo (-R) R):erealAxialProfile u e t≠⊤ ∧ erealAxialProfile u e t≠⊥:=by
  let F:=erealAxialProfile u e
  let B:=ball (0:BVSpace d) R
  have H:=erealAxialProfile_monotone hu R e he hA
  have ha:=erealAxialProfile_ae_eq hu R e he hA
  have good_point(S:Set (BVSpace d)) (hS:S⊆B) (hSm:MeasurableSet S) (hpos:0< volume S):
      ∃ x∈S,F (@inner ℝ _ _ e x)=(u x:EReal):=by
    have ha':∀ᵐ x ∂volume.restrict S,F (@inner ℝ _ _ e x)=(u x:EReal):=
      ae_mono (Measure.restrict_mono hS (le_refl _)) ha
    have hb:∀ᵐ x ∂volume.restrict S,x∈S:=ae_restrict_mem hSm
    haveI:NeBot (ae (volume.restrict S)):=by
      rw [ae_neBot]
      intro h
      have E:=congrArg (fun μ:Measure (BVSpace d)=>μ univ) h
      simp only [Measure.restrict_apply_univ,Measure.coe_zero,Pi.zero_apply] at E
      exact hpos.ne' E
    exact (hb.and ha').exists
  constructor
  · obtain ⟨x,hx,hFx⟩:=good_point (B∩{x|t< @inner ℝ _ _ e x}) inter_subset_left
      (measurableSet_ball.inter (measurableSet_lt measurable_const (continuous_const.inner continuous_id).measurable))
      (axial_right_slab_pos e he ht)
    intro htop
    have H':F t ≤ F (@inner ℝ _ _ e x):=H ht (axialCoord_mem e he hx.1) hx.2.le
    change F t=⊤ at htop
    rw [htop,hFx,top_le_iff] at H'
    exact EReal.coe_ne_top _ H'
  · obtain ⟨x,hx,hFx⟩:=good_point (B∩{x|@inner ℝ _ _ e x< t}) inter_subset_left
      (measurableSet_ball.inter (measurableSet_lt (continuous_const.inner continuous_id).measurable measurable_const))
      (axial_left_slab_pos e he ht)
    intro hbot
    have H':F (@inner ℝ _ _ e x) ≤ F t:=H (axialCoord_mem e he hx.1) ht hx.2.le
    change F t=⊥ at hbot
    rw [hbot,hFx,le_bot_iff] at H'
    exact EReal.coe_ne_bot _ H'

/-- Actual monotone one-dimensional profile for an axial distribution on a
ball. No weak limit, slice area or pre-existing structure theorem assumed. -/
theorem axialDistribution_monotone_profile {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (R:ℝ) (e:BVSpace d) (he:‖e‖=1) (hA:AxialDistribution (ball 0 R) u e):
    ∃ F:ℝ→ℝ,MonotoneOn F (Ioo (-R) R) ∧
      (∀ᵐ x ∂volume.restrict (ball (0:BVSpace d) R),u x=F (@inner ℝ _ _ e x)):=by
  let F:=fun t=>(erealAxialProfile u e t).toReal
  refine ⟨F,?_,?_⟩
  · intro s hs t ht hst
    exact EReal.toReal_le_toReal (erealAxialProfile_monotone hu R e he hA hs ht hst)
      (erealAxialProfile_finite hu R e he hA hs).2 (erealAxialProfile_finite hu R e he hA ht).1
  · filter_upwards [erealAxialProfile_ae_eq hu R e he hA] with x hx
    change u x=(erealAxialProfile u e (@inner ℝ _ _ e x)).toReal
    rw [hx,EReal.toReal_coe]

end
end R136
