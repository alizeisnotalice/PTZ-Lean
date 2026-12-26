import AcuteSets.InteriorExpectationBound

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric
open scoped InnerProductSpace Pointwise ENNReal BigOperators
attribute [local instance] Classical.propDecidable
variable {n m : ℕ} {S : Finset (Point (n+1))}

def interiorChargeSum (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hne : ∀ i,(positiveCoeffs N i).Nonempty) (ρ t h : ℝ) (x : Point (n+1)) : ℝ≥0∞ :=
  ∑ i,(nearestRegion N b i).indicator (innerCharge N b i (hne i) ρ t h) x

theorem interiorChargeSum_measurable (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hC : IsCompact (halfspaceBody N b))
    (hne : ∀ i,(positiveCoeffs N i).Nonempty) (ρ t h : ℝ) :
    Measurable (interiorChargeSum N b hne ρ t h) :=
  Finset.measurable_sum _ (fun i _=>(innerCharge_measurable N b i (hne i) ρ t h).indicator (nearestRegion_measurable N b hC.measurableSet i))

theorem interiorChargeSum_of_none (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hne : ∀ i,(positiveCoeffs N i).Nonempty) (ρ t h : ℝ) (x : Point (n+1))
    (hx : ∀ i,x∉nearestRegion N b i) : interiorChargeSum N b hne ρ t h x=0 := by
  unfold interiorChargeSum
  apply Finset.sum_eq_zero
  intro i _
  exact indicator_of_notMem (hx i) _

theorem interiorChargeSum_of_region (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hne : ∀ i,(positiveCoeffs N i).Nonempty) (ρ t h : ℝ) {x : Point (n+1)}
    (i : Fin (m+1)) (hx : x∈nearestRegion N b i) :
    interiorChargeSum N b hne ρ t h x=innerCharge N b i (hne i) ρ t h x := by
  unfold interiorChargeSum
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem hx _
  · intro j _ hj
    exact indicator_of_notMem (fun hy=>Set.disjoint_left.mp (nearestRegion_pairwise N b (Ne.symm hj)) hx hy) _
  · simp

theorem interiorChargeSum_zero_ge (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hne : ∀ i,(positiveCoeffs N i).Nonempty) (ρ t : ℝ) {h : ℝ} {x : Point (n+1)}
    (hx : h≤minSlack N b x) : interiorChargeSum N b hne ρ t h x=0 := by
  unfold interiorChargeSum
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : x∈nearestRegion N b i
  · rw [indicator_of_mem hi,innerCharge,if_neg (not_lt_of_ge (hx.trans (minSlack_le N b x i)))]
  · exact indicator_of_notMem hi _

theorem interiorChargeSum_integral (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hC : IsCompact (halfspaceBody N b))
    (hne : ∀ i,(positiveCoeffs N i).Nonempty) (ρ t h : ℝ) :
    (∫⁻ x in halfspaceBody N b,interiorChargeSum N b hne ρ t h x ∂ambientNormalized (halfspaceBody N b))=
      (volume (halfspaceBody N b))⁻¹*∑ i,∫⁻ x in nearestRegion N b i,innerCharge N b i (hne i) ρ t h x := by
  rw [ambientNormalized,Measure.restrict_smul,lintegral_smul_measure]
  congr 1
  unfold interiorChargeSum
  rw [lintegral_finset_sum _ (fun i _=>(innerCharge_measurable N b i (hne i) ρ t h).indicator
    (nearestRegion_measurable N b hC.measurableSet i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_indicator (nearestRegion_measurable N b hC.measurableSet i),
    Measure.restrict_restrict (nearestRegion_measurable N b hC.measurableSet i),
    inter_eq_left.mpr (nearestRegion_subset N b i)]

theorem nearestRegion_slack (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (i : Fin (m+1)) {x : Point (n+1)} (hx : x∈nearestRegion N b i) :
    minSlack N b x=slack N b i x := by
  apply le_antisymm (minSlack_le N b x i)
  obtain ⟨j,hj⟩ := minSlack_attained N b x
  rw [hj]
  by_cases he : j=i
  · rw [he]
  · exact (hx.2 j he).le

/-- Complete pointwise interior inequality: actual surviving matching
expectation, true near-endpoint excluded charge and the far-interior
baseline all fit within the actual exiting Gaussian probability. -/
theorem interior_endpoint_pointwise (W : Point (n+1) ≃L[ℝ] Point (n+1)) (hn : 1≤n)
    (hS : IsAcute (S:Set (Point (n+1)))) (hfull : (interior (hull S)).Nonempty)
    (hW : ∀ v : Point (n+1),directionalMoment (W '' differenceBody S) v=‖v‖^2)
    (hρ : (1999/2000:ℝ)≤packingRho S) {lam : ℝ} (hlam : 0<lam)
    (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (hN : ∀ i,‖N i‖=1)
    (hCeq : secondBody W lam S=halfspaceBody N b) (hne : ∀ i,(positiveCoeffs N i).Nonempty)
    {t h : ℝ} (ht : 0<t) (hh : 0<h)
    {x : Point (n+1)} (hx : x∈interior (secondBody W lam S)) :
    survivalExpectationE W lam S t h x+
      interiorChargeSum N b hne (packingRho S) t h x+
      rhoE S*distanceTailE t h (infDist x (frontier (secondBody W lam S)))≤
      rhoE S*exitE (secondBody W lam S) t x := by
  let C := secondBody W lam S
  have hC := secondBody_compact W lam (S:=S)
  have hc : IsCompact (halfspaceBody N b) := hCeq ▸ hC
  have hxC : x∈halfspaceBody N b := hCeq ▸ interior_subset hx
  let u := infDist x (frontier C)
  have hu : u=minSlack N b x := by unfold u C;rw [hCeq];exact minSlack_eq_boundaryDist N b hN hc hxC
  have hu0 : 0≤u := infDist_nonneg
  have hQ : Qe t u≤exitE C t x := by
    unfold Qe exitE
    apply ENNReal.ofReal_le_ofReal
    change normalQ (infDist x (frontier C)/t)≤1-hitProbability C t x
    unfold C
    rw [hCeq]
    exact hitProbability_interior_tail N b hN hc hxC ht
  by_cases hfar : h<u
  · rw [survivalExpectation_E_zero_far W hlam hS hx hfar t,
      interiorChargeSum_zero_ge N b hne _ _ (by rw [←hu];exact hfar.le),zero_add,
      distanceTailE,indicator_of_mem (show u∈Ioi h from hfar),zero_add]
    exact mul_le_mul_left' hQ _
  · rw [distanceTailE,indicator_of_notMem (show u∉Ioi h from hfar),mul_zero,add_zero]
    by_cases hnear : u<h
    · by_cases hreg : ∃ i,x∈nearestRegion N b i
      · obtain ⟨i,hi⟩ := hreg
        rw [interiorChargeSum_of_region N b hne _ _ _ i hi]
        have hm := nearestRegion_slack N b i hi
        have hsi : u=slack N b i x := hu.trans hm
        let y := normalBasePoint N b i x
        let R := normalRadius N b i (hne i) x
        have hcoord := uniqueSlack_normal_coordinates N b hN hxC i hm (fun j hj=>by rw [hm];exact hi.2 j hj)
        rw [hm] at hcoord
        have hy : y∈openFacet N b i := hcoord.1
        have hxe : x=y-u • N i := by rw [hsi];exact hcoord.2.1
        have hRpos : 0<R := tangentRadius_pos N b hN i (hne i) hy
        have hball := (tangentRadius_ball_iff N b hN i (hne i) (openFacet_subset_body N b i hy) hRpos.le).mpr (le_refl R)
        rw [←hCeq] at hball
        have hexp := survivalExpectationE_near_bound W hn hS hfull hW hρ hlam (hN i) hh hu0 hnear.le (hxe ▸ hx) hball t
        rw [←hxe] at hexp
        rw [innerCharge,if_pos (hsi ▸ hnear),←hsi]
        change survivalExpectationE W lam S t h x+Qe t u*ENNReal.ofReal (excludedMass (packingRho S) (h-u) (max (R-h) 0))≤_
        rw [mul_comm (Qe t u)]
        exact (add_le_add_left (mul_le_mul_left' hQ _) _).trans hexp
      · push_neg at hreg
        rw [interiorChargeSum_of_none N b hne _ _ _ x hreg,add_zero]
        exact survivalExpectationE_general_bound W hlam hS hx t h
    · rw [interiorChargeSum_zero_ge N b hne _ _ (by rw [←hu];exact le_of_not_gt hnear),add_zero]
      exact survivalExpectationE_general_bound W hlam hS hx t h

/-- Genuine interior half of Proposition 6.1, including the subtracted
far-interior baseline, in additive nonnegative form. -/
theorem interior_gain_bound (W : Point (n+1) ≃L[ℝ] Point (n+1)) (hn : 1≤n)
    (hS : IsAcute (S:Set (Point (n+1)))) (hfull : (interior (hull S)).Nonempty)
    (hW : ∀ v : Point (n+1),directionalMoment (W '' differenceBody S) v=‖v‖^2)
    (hρ : (1999/2000:ℝ)≤packingRho S) {lam : ℝ} (hlam : 0<lam)
    (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (hN : ∀ i,‖N i‖=1)
    (hCeq : secondBody W lam S=halfspaceBody N b) (hne : ∀ i,(positiveCoeffs N i).Nonempty)
    (hpos : 0<volume.real (secondBody W lam S)) (hp : Function.Injective (fun i=>(N i,b i)))
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : ∀ i,B i 0=N i)
    (hA : facetArea N b B=volume.real (halfspaceBody N b)) {t h : ℝ} (ht : 0<t) (hh : 0<h) :
    lowHeatE W lam S t h+totalInGain (radiusLaw N b hne B) (packingRho S) t h+
      rhoE S*interiorTailE (radiusLaw N b hne B) t h≤rhoE S*ENNReal.ofReal (heatEntry (secondBody W lam S) t) := by
  let C := secondBody W lam S
  have hC := secondBody_compact W lam (S:=S)
  have hc : IsCompact (halfspaceBody N b) := hCeq ▸ hC
  have hp' : 0<volume.real (halfspaceBody N b) := hCeq ▸ hpos
  letI := radiusLaw_probability N b hc hp' hne B hA
  have hG := totalInGain_actual N b hN hc hne B hB (packingRho S) t h hh
  rw [←interiorChargeSum_integral N b hc] at hG
  rw [←hCeq] at hG
  have htail := interior_distance_tail_eq N b hN hc hp' hp hne B hB hA (t:=t) hh.le
  rw [←hCeq] at htail
  have hAE := body_interior_ae hC (secondBody_convex W lam)
  have hrest : (ambientNormalized C).restrict C=(ambientNormalized C).restrict (interior C) := by
    rw [ambientNormalized,Measure.restrict_smul,Measure.restrict_smul,Measure.restrict_congr_set hAE]
  rw [lowHeatE_eq_survival W lam ht h,hG,←htail,←heatExit_E C hC (secondBody_convex W lam) hpos t]
  change (∫⁻ x,survivalExpectationE W lam S t h x ∂(ambientNormalized C).restrict (interior C))+
      (∫⁻ x,interiorChargeSum N b hne (packingRho S) t h x ∂(ambientNormalized C).restrict C)+
      rhoE S*(∫⁻ x,distanceTailE t h (infDist x (frontier C)) ∂(ambientNormalized C).restrict C)≤
      rhoE S*(∫⁻ x,exitE C t x ∂(ambientNormalized C).restrict (interior C))
  have hdm : Measurable (fun x : Point (n+1)=>distanceTailE t h (infDist x (frontier C))) := (distanceTailE_measurable t h).comp (continuous_infDist_pt (frontier C)).measurable
  rw [hrest,←lintegral_const_mul _ hdm,
    ←lintegral_const_mul _ (exitE_measurable hC.measurableSet t),
    ←lintegral_add_right _ (interiorChargeSum_measurable N b hc hne (packingRho S) t h),
    ←lintegral_add_right _ (hdm.const_mul _)]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem isOpen_interior.measurableSet] with x hx
  exact interior_endpoint_pointwise W hn hS hfull hW hρ hlam N b hN hCeq hne ht hh hx

end AcuteSets
