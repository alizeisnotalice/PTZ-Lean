import R136.StrongApproxRepresentative
import R136.ActualDifferentiation
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1600000

def strongContinuityLocus {d:ℕ} (u:BVSpace d→ℝ):Set (BVSpace d):={x|∃ L:ℝ,strongApproxValue u x L}

lemma strongContinuityLocus_canonical {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:Integrable u volume):
    strongContinuityLocus u={x|strongApproxValue u x (actualPreciseRep u x)}:=by
  ext x
  constructor
  · rintro ⟨L,hL⟩
    rw [mem_setOf_eq,strongApproxValue_eq_preciseRep hu x hL]
    exact hL
  · intro hx;exact ⟨_,hx⟩

lemma strongContinuityLocus_measurable {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:Integrable u volume):
    MeasurableSet (strongContinuityLocus u):=by
  rw [strongContinuityLocus_canonical hu]
  exact measurableSet_strongApprox_locus hu

/-- Quantitative detachment on the complete actual strong approximate
continuity locus of any BV input. This theorem states actual continuum
aperture ball averages, genuine distributional variation, exact canonical
approximate representative, and all dyadic scales in an EReal limsup. -/
theorem actual_strongContinuity_detachment_limsup {d:ℕ} [Nonempty (Fin d)] (α:ℝ) (hα:0<α):
    ∃ η:ℝ,0<η ∧ ∀ (u:BVSpace d→ℝ),Integrable u volume→∀ G:PolarGradient univ u,
      ∀ᵐ x ∂G.mass.restrict (strongContinuityLocus u),
      (η:EReal) ≤ limsup (fun k:ℕ=>(((apertureAvg α u (dyadicRadius k) x-actualPreciseRep u x)/
        ((dyadicRadius k/(dyadicRadius k)^d)*(G.mass (ball x (4*dyadicRadius k))).toReal):ℝ):EReal)) atTop:=by
  obtain ⟨η,hη,H⟩:=strongApprox_detachment_limsup (d:=d) α hα
  refine ⟨η,hη,?_⟩
  intro u hu G
  apply H u hu G _ (strongContinuityLocus_measurable hu) (actualPreciseRep u) (actualPreciseRep_measurable hu)
  intro x hx
  rwa [strongContinuityLocus_canonical hu] at hx

lemma preciseRep_nonneg_on_strongLocus {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ} (hu:Integrable u volume)
    (hn:∀ x,0 ≤ u x) {x:BVSpace d} (hx:x∈strongContinuityLocus u):0 ≤ actualPreciseRep u x:=by
  have hL:strongApproxValue u x (actualPreciseRep u x):=by rwa [strongContinuityLocus_canonical hu] at hx
  have H:Tendsto (fun k=>ENNReal.ofReal |ballAvg u x (dyadicRadius k)-actualPreciseRep u x|) atTop (𝓝 0):=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hL.comp dyadicRadius_tends_pos)
      (fun _=>zero_le _) (fun k=>strongApprox_ballAvg_error hu.locallyIntegrable x _ (dyadicRadius_pos k))
  have H':Tendsto (fun k=>|ballAvg u x (dyadicRadius k)-actualPreciseRep u x|) atTop (𝓝 0):=by
    have HH:=(ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp H
    change Tendsto (fun k=>(ENNReal.ofReal |ballAvg u x (dyadicRadius k)-actualPreciseRep u x|).toReal) atTop (𝓝 (ENNReal.toReal 0)) at HH
    simpa only [ENNReal.toReal_ofReal (abs_nonneg _),ENNReal.toReal_zero] using HH
  have HT:Tendsto (fun k=>ballAvg u x (dyadicRadius k)) atTop (𝓝 (actualPreciseRep u x)):=by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact H'
  apply ge_of_tendsto' HT
  intro k
  exact div_nonneg (integral_nonneg hn) ENNReal.toReal_nonneg

/-- Strict detachment for the true all-positive-radius maximal operator on
actual strong approximate continuity points of nonnegative BV data. -/
theorem actual_strongContinuity_strict_contact {d:ℕ} [Nonempty (Fin d)] (α:ℝ) (hα:0<α)
    {u:BVSpace d→ℝ} (hu:Integrable u volume) (hn:∀ x,0 ≤ u x) (G:PolarGradient univ u):
    ∀ᵐ x ∂G.mass.restrict (strongContinuityLocus u),
      ENNReal.ofReal (actualPreciseRep u x)< posMax α (fun y=>ENNReal.ofReal (u y)) x:=by
  obtain ⟨η,hη,H⟩:=strongApprox_detachment_frequently (d:=d) α hα
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hS:=strongContinuityLocus_measurable hu
  have hL(x:BVSpace d) (hx:x∈strongContinuityLocus u):strongApproxValue u x (actualPreciseRep u x):=by
    rwa [strongContinuityLocus_canonical hu] at hx
  filter_upwards [H u hu G _ hS _ (actualPreciseRep_measurable hu) hL,
      ae_restrict_mem (μ:=G.mass) hS,ae_restrict_of_ae (ae_all_ball_mass_pos G.mass)] with x hx hxS hPos
  obtain ⟨k,hk⟩:=hx.exists
  let s:=dyadicRadius k
  have hs:0< s:=dyadicRadius_pos _
  have hB:0 ≤ actualPreciseRep u x:=preciseRep_nonneg_on_strongLocus hu hn hxS
  have hA:actualPreciseRep u x< apertureAvg α u s x:=by
    have H:0 ≤ η*(s/s^d)*(G.mass (ball x (4*s))).toReal:=by positivity
    linarith
  obtain ⟨v,hv,hval⟩:=(isCompact_closedBall (0:BVSpace d) (α*s)).exists_sSup_image_eq
    ⟨0,by simp [mem_closedBall,dist_zero_right,mul_nonneg hα.le hs.le]⟩
    (show ContinuousOn (fun v:BVSpace d=>ballAvg u (x+v) s) _ from ((ballAvg_continuous hu hs).comp (continuous_const.add continuous_id)).continuousOn)
  have hCenter:dist (x+v) x ≤ α*s:=by
    rw [dist_eq_norm,add_sub_cancel_left]
    simpa [mem_closedBall,dist_zero_right] using hv
  have H:actualPreciseRep u x< ballAvg u (x+v) s:=by
    rw [apertureAvg_eq_offset_image,hval] at hA
    exact hA
  apply ((ENNReal.ofReal_lt_ofReal_iff (hB.trans_lt H)).mpr H).trans_le
  rw [←posBallAvg_real hu hn (x+v) hs]
  exact posAvg_le_max hs hCenter

end
end R136
