import R17.WeakGradientLocality
namespace R17
open MeasureTheory Set Metric Real Filter ContinuousLinearMap
open R136
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 2200000
variable {d:ℕ} [Nonempty (Fin d)]

/-- True contact gradient zero: the strict-detachment theorem already
proves this for absolutely continuous input variation, avoiding a new
assumed pointwise first-order differentiability theorem. -/
theorem actual_max_contact_gradient_zero {g:X d→ℝ}{F H:X d→X d}
    (hg:Integrable g volume)(hm:Measurable g)(hN:∀x,0≤g x)
    (hF:WeakGradient g F)(hmF:Measurable F)
    {α:ℝ}(hα:0<α)
    (hUloc:LocallyIntegrable (actualMaxReal α g) volume)
    (hH:WeakGradient (actualMaxReal α g) H)(hmH:Measurable H):
    ∀ᵐ x∂volume,actualMaxReal α g x=g x→F x=0∧H x=0:=by
  let U:=actualMaxReal α g
  let G:=densityPolar volume F hmF hF.1 hF.2
  have hGAC:G.mass≪volume:=withDensity_absolutelyContinuous _ _
  let S:=strongContinuityLocus g
  have hS:MeasurableSet S:=strongContinuityLocus_measurable hg
  have hL:∀ᵐ x∂G.mass,strongApproxValue g x (g x):=hGAC.ae_le (actualStrongApprox_lebesgue_ae hg.locallyIntegrable)
  have hSG:∀ᵐ x∂G.mass,x∈S:=hL.mono fun x hx=>⟨g x,hx⟩
  have hR:G.mass.restrict S=G.mass:=Measure.restrict_eq_self_of_ae_mem hSG
  have hStrict:=actual_strongContinuity_strict_contact α hα hg hN G
  rw [show strongContinuityLocus g=S from rfl,hR] at hStrict
  have hGStrict:∀ᵐ x∂G.mass,g x<U x:=by
    filter_upwards [hL,hStrict,hGAC.ae_le (posMax_nonnegative_ae_finite hα.le hg hN)] with x hx hxs hfin
    have he:g x=actualPreciseRep g x:=(strongApproxValue_eq_preciseRep hg x hx).symm
    rw [←he] at hxs
    exact (ENNReal.ofReal_lt_iff_lt_toReal (hN x) hfin).mp hxs
  let A:Set (X d):={x|U x=g x}
  have hA:MeasurableSet A:=measurableSet_eq_fun (actualMaxReal_measurable hα.le g) hm
  have h0:G.mass A=0:=by
    have h:∀ᵐ x∂G.mass,x∉A:=hGStrict.mono fun x hx hy=>(lt_irrefl (g x)) (hy ▸ hx)
    rw [ae_iff] at h
    simpa only [not_not] using h
  have hF0:∀ᵐ x∂(volume:Measure (X d)).restrict A,F x=0:=vectorDensity_zero_ae hmF hA h0
  have hFH:=weakGradient_eq_on_contact hUloc hg.locallyIntegrable hH hF hmH hmF hA
    (ae_restrict_of_forall_mem hA (fun x hx=>hx))
  have H':∀ᵐ x∂(volume:Measure (X d)).restrict A,F x=0∧H x=0:=by
    filter_upwards [hF0,hFH] with x hx he
    exact ⟨hx,he.trans hx⟩
  exact (ae_restrict_iff' hA).mp H'

end
end R17
