import R17.ActualMaximizingPair
import R17.ActualLargeContactGradient
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ}[Nonempty (Fin d)]

/-- Genuine pointwise maximizing-sample theorem, simultaneously for EVERY
maximizing positive ball. No measurable optimizer or uniqueness required. -/
theorem actual_max_every_pair_gradient {g:X d→ℝ}{F H:X d→X d}
    (hg:Integrable g volume)(hN:∀y,0≤g y)(hF:WeakGradient g F)(hmF:Measurable F)
    {α:ℝ}(hα:0<α)
    (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (hH:WeakGradient (actualMaxReal α g) H)(hmH:Measurable H):
    ∀ᵐ x∂(volume:Measure (X d)),∀ r:ℝ,0<r→∀ z:X d,‖z‖≤1→
      ballAvg g (x+(α*r) • z) r=actualMaxReal α g x→
      H x=vectorBallAvg F (x+(α*r) • z) r:=by
  filter_upwards [large_contact_gradient hg hN hF hmF hα hUloc hH hmH,
    posMax_nonnegative_ae_finite hα.le hg hN] with x hx hFin r hr z hz hMax
  obtain ⟨k,hk⟩:=(R136.dyadicRadius_tends.eventually (Iio_mem_nhds hr)).exists
  have ht:=R136.dyadicRadius_pos k
  have hZ:=offset_admissible hα.le hr hz
  have hL:actualMaxReal α g x=largeMax α (R136.dyadicRadius k) g x:=by
    apply le_antisymm
    · rw [←hMax];exact largeMax_ge_avg ht hg x _ hk.le hZ
    · exact largeMax_le_posMax ht hα.le hg hN x hFin
  exact (hx k hL).2.trans (fderiv_sample_eq_of_largeContact hg hF ht hk.le x z hZ
    (hx k hL).1 (hL.symm.trans hMax.symm))

theorem actual_max_gradient_selection {g:X d→ℝ}{F H:X d→X d}
    (hg:Integrable g volume)(hm:Measurable g)(hN:∀y,0≤g y)(hF:WeakGradient g F)(hmF:Measurable F)
    {α:ℝ}(hα:0<α)
    (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (hH:WeakGradient (actualMaxReal α g) H)(hmH:Measurable H):
    ActualTailMaximizerData α g H:=by
  filter_upwards [actual_max_every_pair_gradient hg hN hF hmF hα hUloc hH hmH,
    actual_max_contact_gradient_zero hg hm hN hF hmF hα hUloc hH hmH,
    actualStrongApprox_lebesgue_ae hg.locallyIntegrable,
    posMax_nonnegative_ae_finite hα.le hg hN,posMax_ge_input_ae hg hN hα.le] with x hPair hZero hStrong hFin hLower
  by_cases he:actualMaxReal α g x=g x
  · exact Or.inl (hZero he).2
  · have hLower':g x≤actualMaxReal α g x:=by
      simpa only [actualMaxReal,ENNReal.toReal_ofReal (hN x)] using ENNReal.toReal_mono hFin hLower
    obtain ⟨r,hr,z,hz,hMax⟩:=strict_actual_maximizing_pair hg hm hN hF hα x hStrong
      (hLower'.lt_of_ne (Ne.symm he))
    have hVec:=hPair r hr z hz hMax
    refine Or.inr ⟨r,hr,z,hz,hMax,?_,radialBallAvg F (x+(α*r) • z) r,?_⟩
    · intro s hs w hw
      rw [hMax]
      exact actual_sample_le_max hg hN hα.le hs x w hw hFin
    · rw [hVec]
      change HasFDerivAt (fun v:X d×ℝ=>ballAvg g v.1 v.2) (jointAvgDerivative F (x+(α*r) • z,r)) (x+(α*r) • z,r)
      exact actual_ballAvg_joint_derivative hg hF (x+(α*r) • z,r) hr

end
end R17
