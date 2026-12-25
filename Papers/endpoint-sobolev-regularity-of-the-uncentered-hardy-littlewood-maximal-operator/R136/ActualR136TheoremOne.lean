import R136.ActualApproxUpper
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

/-- Theorem 1.1, Cantor Contact and Maximal Functions of BV Data.
All dimensions d=n+1, all positive apertures, all actual real integrable
BV inputs; uniform quantitative dyadic detachment and strict contact
for the canonical diffuse singular variation. The BV decomposition's
remaining classical jump identification is separate. -/
theorem actual_R136_theorem_1_1 {n:ℕ} (α:ℝ) (hα:0<α):
    ∃ η:ℝ,0<η ∧ ∀ (u:BVSpace (n+1)→ℝ),Integrable u volume→
      ∀ (G:PolarGradient univ u),
      haveI:IsFiniteMeasure G.mass:=⟨G.finite⟩
      ∃ H:PolarGradient univ (fun y=>|u y|),
        haveI:IsFiniteMeasure H.mass:=⟨H.finite⟩
        (∀ᵐ x ∂(actualACMass H.mass+actualCantorMass H.mass n),
        (η:EReal) ≤ limsup (fun k:ℕ=>(((apertureAvg α (fun y=>|u y|) (dyadicRadius k) x-
          actualPreciseRep (fun y=>|u y|) x)/
          ((dyadicRadius k/(dyadicRadius k)^(n+1))*(H.mass (ball x (4*dyadicRadius k))).toReal):ℝ):EReal)) atTop) ∧
        (∀ᵐ x ∂actualCantorMass G.mass n,
         actualApproxUpperRep (fun y=>|u y|) x < (posMax α (fun y=>ENNReal.ofReal |u y|) x:EReal)):=by
  obtain ⟨η,hη,HH⟩:=actual_diffuse_detachment_limsup (n:=n) α hα
  refine ⟨η,hη,?_⟩
  intro u hu G
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  obtain ⟨H,_⟩:=actualBV_absolute_polar hu.locallyIntegrable G
  letI:IsFiniteMeasure H.mass:=⟨H.finite⟩
  refine ⟨H,?_,?_⟩
  · exact HH _ hu.abs H _ _ (actualACMass_le _) (actualCantorMass_le _ _) (actualACMass_ac _) (actualCantorMass_null _ _)
  · let ν:=actualCantorMass G.mass n
    have hs:=actual_diffuse_absolute_strict_contact α hα hu G ν (actualCantorMass_le _ _) (actualCantorMass_null _ _)
    filter_upwards [hs,actualBV_diffuse_strongApprox_ae hu G ν (actualCantorMass_null _ _)] with x hx hS
    obtain ⟨L,hL⟩:=hS
    rw [strongApproxValue_eq_preciseRep hu x hL] at hx
    rw [actualApproxUpper_eq_strong hu.abs.locallyIntegrable (strongApproxValue_abs hL)]
    have HH:((ENNReal.ofReal |L|:ℝ≥0∞):EReal)<(posMax α (fun y=>ENNReal.ofReal |u y|) x:EReal):=by exact_mod_cast hx
    simpa only [EReal.coe_ennreal_ofReal,max_eq_left (abs_nonneg L)] using HH

end
end R136
