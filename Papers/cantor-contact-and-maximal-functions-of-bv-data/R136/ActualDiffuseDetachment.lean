import R136.BVActualDiffuse
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- Actual uniform dyadic detachment on every diffuse measure dominated by
the input variation (sum of a Lebesgue-a.c. and a codimension-one diffuse
measure). Nothing about the strong representative is an extra hypothesis:
it follows from the actual BV layer and Hausdorff arguments. -/
theorem actual_diffuse_detachment_limsup {n:ℕ} (α:ℝ) (hα:0<α):
    ∃ η:ℝ,0<η ∧ ∀ (u:BVSpace (n+1)→ℝ),Integrable u volume→
      ∀ (G:PolarGradient univ u) (μa μc:Measure (BVSpace (n+1))),
        μa≤G.mass→μc≤G.mass→μa≪volume→
        (∀ A:Set (BVSpace (n+1)),μH[(n:ℝ)] A<⊤→μc A=0)→
        ∀ᵐ x ∂(μa+μc),(η:EReal) ≤ limsup (fun k:ℕ=>(((apertureAvg α u (dyadicRadius k) x-actualPreciseRep u x)/
          ((dyadicRadius k/(dyadicRadius k)^(n+1))*(G.mass (ball x (4*dyadicRadius k))).toReal):ℝ):EReal)) atTop:=by
  obtain ⟨η,hη,H⟩:=actual_strongContinuity_detachment_limsup (d:=n+1) α hα
  refine ⟨η,hη,?_⟩
  intro u hu G μa μc ha hc hAa hCc
  have hS:=strongContinuityLocus_measurable hu
  have HH:=H u hu G
  rw [ae_restrict_iff' hS] at HH
  have hA:∀ᵐ x ∂μa,x∈strongContinuityLocus u:=by
    filter_upwards [hAa.ae_le (actualStrongApprox_lebesgue_ae hu.locallyIntegrable)] with x hx
    exact ⟨u x,hx⟩
  have hC:∀ᵐ x ∂μc,x∈strongContinuityLocus u:=actualBV_diffuse_strongApprox_ae hu G μc hCc
  rw [ae_add_measure_iff]
  constructor
  · filter_upwards [ae_mono ha HH,hA] with x hx hs
    exact hx hs
  · filter_upwards [ae_mono hc HH,hC] with x hx hs
    exact hx hs

/-- Real signed BV strict detachment on every codimension-one diffuse
measure dominated by the actual variation. The absolute-value variation
transfer is proved, not assumed. -/
theorem actual_diffuse_absolute_strict_contact {n:ℕ} (α:ℝ) (hα:0<α)
    {u:BVSpace (n+1)→ℝ} (hu:Integrable u volume) (G:PolarGradient univ u)
    (ν:Measure (BVSpace (n+1))) (hν:ν≤G.mass)
    (hH:∀ A:Set (BVSpace (n+1)),μH[(n:ℝ)] A<⊤→ν A=0):
    ∀ᵐ x ∂ν,ENNReal.ofReal |actualPreciseRep u x|<posMax α (fun y=>ENNReal.ofReal |u y|) x:=by
  have HH:=absolute_strongLocus_strict_contact α hα hu G
  rw [ae_restrict_iff' (strongContinuityLocus_measurable hu)] at HH
  filter_upwards [ae_mono hν HH,actualBV_diffuse_strongApprox_ae hu G ν hH] with x hx hs
  exact hx hs

end
end R136
