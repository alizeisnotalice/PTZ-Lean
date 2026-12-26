import AcuteSets.InteriorGainBound

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric
open scoped InnerProductSpace ENNReal
variable {n m : ℕ} {S : Finset (Point (n+1))}

/-- The full two-endpoint heat inequality in additive nonnegative form.
Every term is the actual analytic integral of the original body. -/
theorem heat_lower_core (W : Point (n+1) ≃L[ℝ] Point (n+1)) (hn : 1≤n)
    (hS : IsAcute (S:Set (Point (n+1)))) (hfull : (interior (hull S)).Nonempty)
    (hW : ∀ v : Point (n+1),directionalMoment (W '' differenceBody S) v=‖v‖^2)
    (hρ : (1999/2000:ℝ)≤packingRho S) {lam : ℝ} (hlam : 0<lam)
    (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (hN : ∀ i,‖N i‖=1)
    (hCeq : secondBody W lam S=halfspaceBody N b) (hne : ∀ i,(positiveCoeffs N i).Nonempty)
    (hpos : 0<volume.real (secondBody W lam S)) (hb : ∀ i,0<b i)
    (hp : Function.Injective (fun i=>(N i,b i)))
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : ∀ i,B i 0=N i)
    (hA : facetArea N b B=volume.real (halfspaceBody N b)) {t h : ℝ} (ht : 0<t) (hh : 0<h) :
    ENNReal.ofReal (arrowHeat W lam S t)+
      (totalOutGain (radiusLaw N b hne B) (packingRho S) t h+totalInGain (radiusLaw N b hne B) (packingRho S) t h)≤
      rhoE S*ENNReal.ofReal (heatEntry (secondBody W lam S) t)+densityPenaltyE t h := by
  let μ := radiusLaw N b hne B
  have hc : IsCompact (halfspaceBody N b) := hCeq ▸ secondBody_compact W lam
  have hp' : 0<volume.real (halfspaceBody N b) := hCeq ▸ hpos
  letI : IsProbabilityMeasure μ := radiusLaw_probability N b hc hp' hne B hA
  have hm := (actual_radius_estimates N b hN hc hp' hp hne B hB hA).2
  have hd := density_error_bound μ (fun s hs=>(hm s hs).2) (t:=t) hh.le
  have hrho : packingRho S≤1 := by
    unfold packingRho
    exact (div_le_one (by positivity)).mpr (packing_card_full hS (D_positive_of_hull_interior hfull))
  have he : rhoE S≤1 := by
    unfold rhoE
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hrho
  have hext := exterior_gain_bound W hn hS hfull hW hρ hlam N b hN hCeq hne hpos hb hp B hB hA ht hh
  have hint := interior_gain_bound W hn hS hfull hW hρ hlam N b hN hCeq hne hpos hp B hB hA ht hh
  have hfin : interiorTailE μ t h≠∞ := ne_top_of_le_ne_top (exteriorTailE_finite ht hh.le) (interiorTailE_le_exterior μ (t:=t) hh.le)
  have hfin' : rhoE S*interiorTailE μ t h≠∞ := ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top he) hfin
  apply ENNReal.le_of_add_le_add_right hfin'
  rw [arrowHeat_high_low W hlam hS hpos t h]
  change (highHeatE W lam S t h+lowHeatE W lam S t h)+(totalOutGain μ (packingRho S) t h+totalInGain μ (packingRho S) t h)+rhoE S*interiorTailE μ t h≤_
  calc
    _ = (highHeatE W lam S t h+totalOutGain μ (packingRho S) t h)+
       (lowHeatE W lam S t h+totalInGain μ (packingRho S) t h+rhoE S*interiorTailE μ t h) := by abel
    _ ≤ rhoE S*exteriorTailE t h+rhoE S*ENNReal.ofReal (heatEntry (secondBody W lam S) t) := add_le_add hext hint
    _ ≤ rhoE S*(interiorTailE μ t h+densityPenaltyE t h)+rhoE S*ENNReal.ofReal (heatEntry (secondBody W lam S) t) := add_le_add_right (mul_le_mul_left' hd _) _
    _ = rhoE S*ENNReal.ofReal (heatEntry (secondBody W lam S) t)+rhoE S*densityPenaltyE t h+rhoE S*interiorTailE μ t h := by rw [mul_add];abel
    _ ≤ _ := add_le_add_right (add_le_add_left (by simpa only [one_mul] using mul_le_mul_right' he (densityPenaltyE t h)) _) _

end AcuteSets
