import AcuteSets.DistanceTailE

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric
open scoped InnerProductSpace Pointwise ENNReal BigOperators
attribute [local instance] Classical.propDecidable
variable {n m : ℕ} {S : Finset (Point (n+1))}

def exteriorChargeSum (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hne : ∀ i,(positiveCoeffs N i).Nonempty) (ρ t h : ℝ) (x : Point (n+1)) : ℝ≥0∞ :=
  ∑ i,(outwardRegion N b i).indicator (outerCharge N b i (hne i) ρ t h) x

theorem exteriorChargeSum_measurable (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hne : ∀ i,(positiveCoeffs N i).Nonempty) (ρ t h : ℝ) :
    Measurable (exteriorChargeSum N b hne ρ t h) :=
  Finset.measurable_sum _ (fun i _=>(outerCharge_measurable N b i (hne i) ρ t h).indicator (outwardRegion_measurable N b i))

theorem exteriorChargeSum_of_none (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hne : ∀ i,(positiveCoeffs N i).Nonempty) (ρ t h : ℝ) (x : Point (n+1))
    (hx : ∀ i,x∉outwardRegion N b i) : exteriorChargeSum N b hne ρ t h x=0 := by
  unfold exteriorChargeSum
  apply Finset.sum_eq_zero
  intro i _
  exact indicator_of_notMem (hx i) _

theorem exteriorChargeSum_of_region (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hC : IsCompact (halfspaceBody N b))
    (hne : ∀ i,(positiveCoeffs N i).Nonempty) (ρ t h : ℝ) {x : Point (n+1)}
    (i : Fin (m+1)) (hx : x∈outwardRegion N b i) :
    exteriorChargeSum N b hne ρ t h x=outerCharge N b i (hne i) ρ t h x := by
  unfold exteriorChargeSum
  rw [Finset.sum_eq_single i]
  · exact indicator_of_mem hx _
  · intro j _ hj
    exact indicator_of_notMem (fun hy=>Set.disjoint_left.mp (outwardRegion_pairwise N b hN hC (Ne.symm hj)) hx hy) _
  · simp

theorem exteriorChargeSum_integral (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hne : ∀ i,(positiveCoeffs N i).Nonempty) (ρ t h : ℝ) :
    (∫⁻ x in (halfspaceBody N b)ᶜ,exteriorChargeSum N b hne ρ t h x ∂ambientNormalized (halfspaceBody N b))=
      (volume (halfspaceBody N b))⁻¹*∑ i,∫⁻ x in outwardRegion N b i,outerCharge N b i (hne i) ρ t h x := by
  rw [ambientNormalized,Measure.restrict_smul,lintegral_smul_measure]
  congr 1
  unfold exteriorChargeSum
  rw [lintegral_finset_sum _ (fun i _=>(outerCharge_measurable N b i (hne i) ρ t h).indicator (outwardRegion_measurable N b i))]
  apply Finset.sum_congr rfl
  intro i _
  rw [lintegral_indicator (outwardRegion_measurable N b i),Measure.restrict_restrict (outwardRegion_measurable N b i),
    inter_eq_left.mpr (outwardRegion_subset_compl N b i)]

/-- Pointwise nonnegative exterior inequality: multiply the entire
mass remainder by Q before expanding it. Outside true open-facet
prisms there is no subtracted charge. -/
theorem exterior_endpoint_pointwise (W : Point (n+1) ≃L[ℝ] Point (n+1)) (hn : 1≤n)
    (hS : IsAcute (S:Set (Point (n+1)))) (hfull : (interior (hull S)).Nonempty)
    (hW : ∀ v : Point (n+1),directionalMoment (W '' differenceBody S) v=‖v‖^2)
    (hρ : (1999/2000:ℝ)≤packingRho S) {lam : ℝ} (hlam : 0<lam)
    (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (hN : ∀ i,‖N i‖=1)
    (hCeq : secondBody W lam S=halfspaceBody N b) (hne : ∀ i,(positiveCoeffs N i).Nonempty)
    (hpos : 0<volume.real (secondBody W lam S)) {t h : ℝ} (ht : 0<t) (hh : 0<h)
    {x : Point (n+1)} (hx : x∉secondBody W lam S) :
    matchingMassE (highArrows W lam S x h)*hitE (secondBody W lam S) t x+
      exteriorChargeSum N b hne (packingRho S) t h x≤
      rhoE S*distanceTailE t h (infDist x (secondBody W lam S)) := by
  let C := secondBody W lam S
  have hC := secondBody_compact W lam (S:=S)
  have hc : IsCompact (halfspaceBody N b) := hCeq ▸ hC
  have hCne : C.Nonempty := nonempty_of_measure_ne_zero ((ENNReal.toReal_pos_iff.mp hpos).1.ne')
  let s := infDist x C
  have hpQ : hitE C t x≤Qe t s :=
    ENNReal.ofReal_le_ofReal (hitProbability_exterior_tail hC (secondBody_convex W lam) hCne hx ht)
  by_cases hs : h<s
  · rw [distanceTailE,indicator_of_mem (show infDist x C∈Ioi h from hs)]
    by_cases hR : ∃ i,x∈outwardRegion N b i
    · obtain ⟨i,hi⟩ := hR
      rw [exteriorChargeSum_of_region N b hN hc hne _ _ _ i hi]
      let y := normalBasePoint N b i x
      let R := normalRadius N b i (hne i) x
      have hy : y∈openFacet N b i := hi.2
      have hRpos : 0<R := tangentRadius_pos N b hN i (hne i) hy
      have hd := (outwardRegion_distance N b hN hc i hi).1
      rw [←hCeq] at hd
      have hd' : s= -slack N b i x := hd
      have he : y+s • N i=x := by rw [hd'];dsimp only [y,normalBasePoint];module
      have hball := (tangentRadius_ball_iff N b hN i (hne i) (openFacet_subset_body N b i hy) hRpos.le).mpr (le_refl R)
      rw [←hCeq] at hball
      have hmass := exterior_high_mass_excluded W hn hS hfull hW hρ hlam (hN i) hRpos.le hh hs (he.symm ▸ hx) hball
      rw [he] at hmass
      have hmassE := ENNReal.ofReal_le_ofReal hmass
      rw [ENNReal.ofReal_add (matchingMass_nonneg _) (excludedMass_nonneg _ _ _)] at hmassE
      rw [outerCharge,if_pos (hd' ▸ hs),←hd']
      change matchingMassE (highArrows W lam S x h)*hitE C t x+Qe t s*ENNReal.ofReal (excludedMass (packingRho S) (s-h) R)≤rhoE S*Qe t s
      calc
        _ ≤ matchingMassE (highArrows W lam S x h)*Qe t s+Qe t s*ENNReal.ofReal (excludedMass (packingRho S) (s-h) R) :=
          add_le_add_right (mul_le_mul_left' hpQ _) _
        _ = (matchingMassE (highArrows W lam S x h)+ENNReal.ofReal (excludedMass (packingRho S) (s-h) R))*Qe t s := by rw [add_mul,mul_comm (Qe t s)]
        _ ≤ _ := mul_le_mul_right' hmassE _
    · push_neg at hR
      rw [exteriorChargeSum_of_none N b hne _ _ _ x hR,add_zero]
      exact mul_le_mul' (highMassE_le_rhoE W hlam hS hx h) hpQ
  · rw [distanceTailE,indicator_of_notMem (show infDist x C∉Ioi h from hs),mul_zero,highMassE_zero_of_distance W hlam hS hx (le_of_not_gt hs),zero_mul,zero_add]
    have hzero (i : Fin (m+1)) : (outwardRegion N b i).indicator (outerCharge N b i (hne i) (packingRho S) t h) x=0 := by
      by_cases hi : x∈outwardRegion N b i
      · rw [indicator_of_mem hi,outerCharge]
        have hd := (outwardRegion_distance N b hN hc i hi).1
        rw [←hCeq] at hd
        rw [←hd,if_neg hs]
      · exact indicator_of_notMem hi _
    unfold exteriorChargeSum
    rw [Finset.sum_eq_zero (fun i _=>hzero i)]

/-- Genuine exterior half of Proposition 6.1, written additively in
nonnegative integrals to avoid subtracting an unverified finite term. -/
theorem exterior_gain_bound (W : Point (n+1) ≃L[ℝ] Point (n+1)) (hn : 1≤n)
    (hS : IsAcute (S:Set (Point (n+1)))) (hfull : (interior (hull S)).Nonempty)
    (hW : ∀ v : Point (n+1),directionalMoment (W '' differenceBody S) v=‖v‖^2)
    (hρ : (1999/2000:ℝ)≤packingRho S) {lam : ℝ} (hlam : 0<lam)
    (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (hN : ∀ i,‖N i‖=1)
    (hCeq : secondBody W lam S=halfspaceBody N b) (hne : ∀ i,(positiveCoeffs N i).Nonempty)
    (hpos : 0<volume.real (secondBody W lam S)) (hb : ∀ i,0<b i)
    (hp : Function.Injective (fun i=>(N i,b i)))
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : ∀ i,B i 0=N i)
    (hA : facetArea N b B=volume.real (halfspaceBody N b)) {t h : ℝ} (ht : 0<t) (hh : 0<h) :
    highHeatE W lam S t h+totalOutGain (radiusLaw N b hne B) (packingRho S) t h≤rhoE S*exteriorTailE t h := by
  let C := secondBody W lam S
  have hC := secondBody_compact W lam (S:=S)
  have hc : IsCompact (halfspaceBody N b) := hCeq ▸ hC
  have hp' : 0<volume.real (halfspaceBody N b) := hCeq ▸ hpos
  letI := radiusLaw_probability N b hc hp' hne B hA
  have hG := totalOutGain_actual N b hne B hB (packingRho S) t h hh
  rw [←exteriorChargeSum_integral] at hG
  rw [←hCeq] at hG
  rw [hG,highHeatE,←lintegral_add_right _ (exteriorChargeSum_measurable N b hne (packingRho S) t h)]
  have hm : Measurable (fun x=>distanceTailE t h (infDist x C)) :=
    (distanceTailE_measurable t h).comp (continuous_infDist_pt C).measurable
  have htail := exterior_distance_tail_le N b hN hc hb hp' hp B hB hA (t:=t) hh.le
  rw [←hCeq] at htail
  refine (lintegral_mono_ae (f:=fun x=>matchingMassE (highArrows W lam S x h)*hitE C t x+
      exteriorChargeSum N b hne (packingRho S) t h x) (g:=fun x=>rhoE S*distanceTailE t h (infDist x C)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem hC.measurableSet.compl] with x hx
    exact exterior_endpoint_pointwise W hn hS hfull hW hρ hlam N b hN hCeq hne hpos ht hh hx
  · rw [lintegral_const_mul _ hm]
    exact mul_le_mul_left' htail _

end AcuteSets
