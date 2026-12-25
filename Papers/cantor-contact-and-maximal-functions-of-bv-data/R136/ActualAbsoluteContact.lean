import R136.ActualStrongContact
import R136.BVAbsoluteValue
import R136.BVFullLocality
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1800000

lemma strongApproxValue_abs {d:ℕ} {u:BVSpace d→ℝ} {x:BVSpace d} {L:ℝ}
    (h:strongApproxValue u x L):strongApproxValue (fun y=>|u y|) x |L|:=by
  unfold strongApproxValue at *
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h (Eventually.of_forall fun _=>zero_le _)
  apply Eventually.of_forall
  intro r
  unfold posBallAvg
  apply mul_le_mul_right'
  apply lintegral_mono
  intro y
  exact ENNReal.ofReal_le_ofReal (abs_abs_sub_abs_le_abs_sub _ _)

lemma strongAbs_locus_subset {d:ℕ} (u:BVSpace d→ℝ):
    strongContinuityLocus u⊆strongContinuityLocus (fun x=>|u x|):=by
  rintro x ⟨L,hL⟩
  exact ⟨_,strongApproxValue_abs hL⟩

/-- The true variation of |u| agrees with that of u on the entire canonical
strong approximate continuity locus, without invoking a BV chain rule. -/
theorem absolute_mass_eq_strongLocus {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:Integrable u volume) (G:PolarGradient univ u) (H:PolarGradient univ (fun x=>|u x|)):
    G.mass.restrict (strongContinuityLocus u)=H.mass.restrict (strongContinuityLocus u):=by
  let S:=strongContinuityLocus u
  let L:=actualPreciseRep u
  let A:=S∩{x|0 ≤ L x}
  let B:=S∩{x|L x<0}
  have hS:MeasurableSet S:=strongContinuityLocus_measurable hu
  have hL:Measurable L:=actualPreciseRep_measurable hu
  have hA:MeasurableSet A:=hS.inter (measurableSet_le measurable_const hL)
  have hB:MeasurableSet B:=hS.inter (measurableSet_lt hL measurable_const)
  have hAB:Disjoint A B:=by
    rw [Set.disjoint_left]
    intro x hx hy
    exact (not_lt_of_ge (show 0≤L x from hx.2)) (show L x<0 from hy.2)
  have hCover:S=A∪B:=by
    ext x
    change x∈S↔(x∈S ∧ 0 ≤ L x) ∨ (x∈S ∧ L x<0)
    rw [←and_or_left]
    exact ⟨fun h=>⟨h,le_or_gt 0 (L x)⟩,And.left⟩
  have hP(x:BVSpace d) (hx:x∈S):strongApproxValue u x (L x):=by
    change x∈strongContinuityLocus u at hx
    rwa [strongContinuityLocus_canonical hu] at hx
  have heA:G.mass.restrict A=H.mass.restrict A:=by
    apply actualBV_mass_eq_on_strongContact hu.locallyIntegrable hu.abs.locallyIntegrable G H hA
    intro x hx
    refine ⟨L x,hP x hx.1,?_⟩
    simpa only [abs_of_nonneg (show 0≤L x from hx.2)] using strongApproxValue_abs (hP x hx.1)
  have heB:G.mass.restrict B=H.mass.restrict B:=by
    change (negativePolar G).mass.restrict B=_
    apply actualBV_mass_eq_on_strongContact hu.neg.locallyIntegrable hu.abs.locallyIntegrable (negativePolar G) H hB
    intro x hx
    refine ⟨-L x,strongApproxValue_neg (hP x hx.1),?_⟩
    simpa only [abs_of_neg (show L x<0 from hx.2)] using strongApproxValue_abs (hP x hx.1)
  change G.mass.restrict S=H.mass.restrict S
  rw [hCover,Measure.restrict_union hAB hB,Measure.restrict_union hAB hB,heA,heB]

/-- Strict noncentred maximal detachment holds for |u| at |Du|-almost every
genuine strong approximate continuity point of any integrable real BV input. -/
theorem absolute_strongLocus_strict_contact {d:ℕ} [Nonempty (Fin d)]
    (α:ℝ) (hα:0<α) {u:BVSpace d→ℝ} (hu:Integrable u volume) (G:PolarGradient univ u):
    ∀ᵐ x ∂G.mass.restrict (strongContinuityLocus u),
      ENNReal.ofReal |actualPreciseRep u x|<posMax α (fun y=>ENNReal.ofReal |u y|) x:=by
  obtain ⟨H,hH⟩:=actualBV_absolute_polar hu.locallyIntegrable G
  rw [absolute_mass_eq_strongLocus hu G H]
  have Hc:=actual_strongContinuity_strict_contact α hα hu.abs (fun _=>abs_nonneg _) H
  have hc:=ae_mono (Measure.restrict_mono (strongAbs_locus_subset u) (le_refl _)) Hc
  filter_upwards [hc,ae_restrict_mem (μ:=H.mass) (strongContinuityLocus_measurable hu)] with x hx hxS
  have hL:strongApproxValue u x (actualPreciseRep u x):=by
    rwa [strongContinuityLocus_canonical hu] at hxS
  rw [←strongApproxValue_eq_preciseRep hu.abs x (strongApproxValue_abs hL)]
  exact hx

end
end R136
