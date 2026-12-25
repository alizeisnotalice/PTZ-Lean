import R136.BVPoincare
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1600000

/-- Approximate on a strictly smaller ball using only variation in the outer
ball; no global variation bound is needed for the estimate. -/
theorem bv_mollification_local_error {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ) (c:BVSpace d) {r R:ℝ}
    (hR:r+(shrinkingBump d n).rOut < R):
    (∫⁻ x in ball c r,ENNReal.ofReal |mollification u n x-u x|) ≤
      ENNReal.ofReal (shrinkingBump d n).rOut*G.mass (ball c R) :=by
  let φ:=shrinkingBump d n
  let k:=φ.normed (volume:Measure (BVSpace d))
  have hkC:Continuous k:=(φ.contDiff_normed (μ:=volume) (n:=0)).continuous
  have hkS:HasCompactSupport k:=φ.hasCompactSupport_normed (μ:=volume)
  have hkI:Integrable k volume:=hkC.integrable_of_hasCompactSupport hkS
  have hm:Measurable k:=hkC.measurable
  have hsub:QuasiMeasurePreserving (fun z:BVSpace d×BVSpace d=>z.1-z.2)
      ((volume:Measure (BVSpace d)).prod volume) (volume:Measure (BVSpace d)):=
    quasiMeasurePreserving_fst.comp (measurePreserving_sub_prod volume volume).quasiMeasurePreserving
  have hprod:AEMeasurable (fun z:BVSpace d×BVSpace d=>ENNReal.ofReal (k z.2)*
      ENNReal.ofReal |u (z.1-z.2)-u z.1|) (volume.prod volume) := by
    exact (hm.comp measurable_snd).ennreal_ofReal.aemeasurable.mul
      ((hu.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving hsub).sub
        (hu.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving quasiMeasurePreserving_fst)).abs.ennreal_ofReal
  have hprod':AEMeasurable (fun z:BVSpace d×BVSpace d=>ENNReal.ofReal (k z.2)*
      ENNReal.ofReal |u (z.1-z.2)-u z.1|) ((volume.restrict (ball c r)).prod volume):=by
    rw [Measure.restrict_prod_eq_prod_univ (μ:=volume) (ν:=volume) (ball c r)]
    exact hprod.mono_measure Measure.restrict_le_self
  calc
    _ ≤ ∫⁻ x in ball c r,∫⁻ y,ENNReal.ofReal (k y)*ENNReal.ofReal |u (x-y)-u x|:=lintegral_mono fun x=>mollification_error_bound_ae hu n x
    _=∫⁻ y,∫⁻ x in ball c r,ENNReal.ofReal (k y)*ENNReal.ofReal |u (x-y)-u x|:=lintegral_lintegral_swap hprod'
    _ ≤ ∫⁻ y,ENNReal.ofReal (k y)*(ENNReal.ofReal φ.rOut*G.mass (ball c R)):=by
      apply lintegral_mono
      intro y
      change (∫⁻ x in ball c r,ENNReal.ofReal (k y)*ENNReal.ofReal |u (x-y)-u x|) ≤ ENNReal.ofReal (k y)*(ENNReal.ofReal φ.rOut*G.mass (ball c R))
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      by_cases hy:y∈Function.support k
      · have hy':‖y‖<φ.rOut:=by
          change y∈Function.support (φ.normed volume) at hy
          rw [φ.support_normed_eq,mem_ball,dist_zero_right] at hy
          exact hy
        apply mul_le_mul_left'
        have hB:ball c r⊆translationDomain c (-y) (r+φ.rOut):=by
          intro x hx
          refine ⟨?_,?_⟩
          · exact (show dist x c< r from hx).trans (lt_add_of_pos_right _ φ.rOut_pos)
          · change dist (x+ -y) c< r+φ.rOut
            have H:=dist_triangle (x+ -y) x c
            rw [show dist (x+ -y) x=‖y‖ by rw [dist_eq_norm,add_sub_cancel_left,norm_neg]] at H
            exact H.trans_lt (by linarith [show dist x c< r from hx])
        calc
          _ ≤ ∫⁻ x in translationDomain c (-y) (r+φ.rOut),ENNReal.ofReal |u (x-y)-u x|:=
            lintegral_mono' (Measure.restrict_mono hB (le_refl _)) (le_refl _)
          _ ≤ ENNReal.ofReal ‖y‖*G.mass (ball c R):=by
            simpa only [sub_eq_add_neg,norm_neg] using bv_translation_local hu G c (-y) hR
          _ ≤ _:=mul_le_mul_right' (ENNReal.ofReal_le_ofReal hy'.le) _
      · have hky:k y=0:=by
          by_contra h
          exact hy h
        simp [hky]
    _ = _ := by
      rw [lintegral_mul_const _ hm.ennreal_ofReal,←ofReal_integral_eq_lintegral_ofReal hkI
        (Eventually.of_forall (φ.nonneg_normed (μ:=volume))),φ.integral_normed,ENNReal.ofReal_one,one_mul]

end
end R136
