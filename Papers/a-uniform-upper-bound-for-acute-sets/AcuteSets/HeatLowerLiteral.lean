import AcuteSets.BandLiteral

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric
open scoped InnerProductSpace ENNReal
attribute [local irreducible] outGain inGain apertureBeta totalOutGain totalInGain
set_option maxHeartbeats 500000
variable {n m : ℕ} {S : Finset (Point (n+1))}

/-- Original complete f-integral of the two literal expectations. -/
def combinedGain (μ : Measure ℝ) (ρ t h : ℝ) :=
  ∫ f in (1/2:ℝ)..ρ,outGainReal μ t h (apertureBeta f)+inGainReal μ t h (apertureBeta f)

theorem combinedGain_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : ∀ᵐ r ∂μ,0≤r)
    {ρ t h : ℝ} (hρ : (1/2:ℝ)≤ρ) (ht : 0<t) (hh : 0≤h) :
    (totalOutGain μ ρ t h+totalInGain μ ρ t h).toReal=combinedGain μ ρ t h := by
  have ho : Measurable (fun f=>outGain μ t h (apertureBeta f)) := (outGain_measurable μ t h).comp apertureBeta_measurable
  have hi : Measurable (fun f=>inGain μ t h (apertureBeta f)) := (inGain_measurable μ t h).comp apertureBeta_measurable
  have hfo (f : ℝ) : outGain μ t h (apertureBeta f)≠∞ := ne_top_of_le_ne_top (Qe_scaled_finite ht hh) (outGain_le_tail μ t h _)
  have hfi (f : ℝ) : inGain μ t h (apertureBeta f)≠∞ := ne_top_of_le_ne_top (Qe_scaled_finite ht le_rfl) (inGain_le_tail μ t h _)
  have hfin : ∀ᵐ f ∂(volume : Measure ℝ).restrict (Icc (1/2) ρ),outGain μ t h (apertureBeta f)+inGain μ t h (apertureBeta f)<∞ :=
    ae_of_all _ (fun f=>(ENNReal.add_ne_top.mpr ⟨hfo f,hfi f⟩).lt_top)
  rw [totalOutGain,totalInGain,←lintegral_add_right _ hi,←integral_toReal (ho.add hi).aemeasurable hfin,
    combinedGain,intervalIntegral.integral_of_le hρ,Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ:=(volume:Measure ℝ)))]
  apply integral_congr_ae
  exact ae_of_all _ (fun f=>by
    change (outGain μ t h (apertureBeta f)+inGain μ t h (apertureBeta f)).toReal=outGainReal μ t h (apertureBeta f)+inGainReal μ t h (apertureBeta f)
    rw [ENNReal.toReal_add (hfo f) (hfi f),outGainReal_eq μ hμ ht hh (apertureBeta_nonneg f),inGainReal_eq μ ht hh (apertureBeta_nonneg f)])

/-- The exact original Proposition 6.1, with the ordinary real-valued
Gaussian and radius-law integrals in the paper's eta coordinates. -/
theorem heat_lower_literal (W : Point (n+1) ≃L[ℝ] Point (n+1)) (hn : 1≤n)
    (hS : IsAcute (S:Set (Point (n+1)))) (hfull : (interior (hull S)).Nonempty)
    (hW : ∀ v : Point (n+1),directionalMoment (W '' differenceBody S) v=‖v‖^2)
    (hρ : (1999/2000:ℝ)≤packingRho S) {lam : ℝ} (hlam : 0<lam)
    (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ) (hN : ∀ i,‖N i‖=1)
    (hCeq : secondBody W lam S=halfspaceBody N b) (hne : ∀ i,(positiveCoeffs N i).Nonempty)
    (hpos : 0<volume.real (secondBody W lam S)) (hb : ∀ i,0<b i)
    (hp : Function.Injective (fun i=>(N i,b i)))
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : ∀ i,B i 0=N i)
    (hA : facetArea N b B=volume.real (halfspaceBody N b)) {t h : ℝ} (ht : 0<t) (hh : 0<h) :
    packingRho S*heatEntry (secondBody W lam S) t-arrowHeat W lam S t≥
      combinedGain (radiusLaw N b hne B) (packingRho S) t h-densityPenalty t h := by
  let C := secondBody W lam S
  let μ := radiusLaw N b hne B
  have hc : IsCompact (halfspaceBody N b) := hCeq ▸ secondBody_compact W lam
  have hp' : 0<volume.real (halfspaceBody N b) := hCeq ▸ hpos
  letI : IsProbabilityMeasure μ := radiusLaw_probability N b hc hp' hne B hA
  have hμ : ∀ᵐ r ∂μ,0≤r := (radiusLaw_positive_ae N b hN hne B).mono (fun _ h=>h.le)
  have hr : (1/2:ℝ)≤packingRho S := by linarith
  have hJ : 0≤arrowHeat W lam S t := by
    unfold arrowHeat
    exact integral_nonneg (fun x=>mul_nonneg (endpointMass_nonneg W lam S x) (hitProbability_nonneg C t x))
  have hH := heatEntry_nonneg (secondBody_compact W lam) hpos t
  have hD := densityPenaltyE_finite ht hh.le
  have hrhoH : rhoE S*ENNReal.ofReal (heatEntry C t)≠∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hR : rhoE S*ENNReal.ofReal (heatEntry C t)+densityPenaltyE t h≠∞ := ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,hD⟩
  have hhcore := heat_lower_core W hn hS hfull hW hρ hlam N b hN hCeq hne hpos hb hp B hB hA ht hh
  have hGfin : totalOutGain μ (packingRho S) t h+totalInGain μ (packingRho S) t h≠∞ :=
    ne_top_of_le_ne_top hR ((le_add_self : _ ≤ ENNReal.ofReal (arrowHeat W lam S t)+_).trans hhcore)
  have hreal := ENNReal.toReal_mono hR hhcore
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hGfin,ENNReal.toReal_ofReal hJ,
    combinedGain_eq μ hμ hr ht hh.le,
    ENNReal.toReal_add hrhoH hD,
    ENNReal.toReal_mul,rhoE,ENNReal.toReal_ofReal (by linarith : 0≤packingRho S),ENNReal.toReal_ofReal hH,
    densityPenaltyE_eq ht hh.le,ENNReal.toReal_ofReal] at hreal
  · linarith
  · unfold densityPenalty
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0≤s := hh.le.trans hs.le
    exact mul_nonneg (normalQ_nonneg _) (by linarith [Real.add_one_le_exp s])

/-- The positive scaling and the actual finite facet representation are
constructed from the genuine body, not extra hypotheses of Proposition 6.1. -/
theorem exists_area_normalized_heat_lower (W : Point (n+1) ≃L[ℝ] Point (n+1)) (hn : 1≤n)
    (hS : IsAcute (S:Set (Point (n+1)))) (hfull : (interior (hull S)).Nonempty)
    (hW : ∀ v : Point (n+1),directionalMoment (W '' differenceBody S) v=‖v‖^2)
    (hρ : (1999/2000:ℝ)≤packingRho S) :
    ∃ lam : ℝ,0<lam ∧ ∃ m : ℕ,∃ N : Fin (m+1)→Point (n+1),∃ b : Fin (m+1)→ℝ,
      ∃ B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1)),∃ hne : ∀ i,(positiveCoeffs N i).Nonempty,
      (∀ i,‖N i‖=1) ∧ (∀ i,B i 0=N i) ∧ (∀ i,0<b i) ∧ Function.Injective (fun i=>(N i,b i)) ∧
      secondBody W lam S=halfspaceBody N b ∧ 0<volume.real (halfspaceBody N b) ∧
      facetArea N b B=volume.real (halfspaceBody N b) ∧
      ∀ t h,0<t→0<h→packingRho S*heatEntry (secondBody W lam S) t-arrowHeat W lam S t≥
        combinedGain (radiusLaw N b hne B) (packingRho S) t h-densityPenalty t h := by
  obtain ⟨lam,hlam,m,N,b,B,hne,hN,hB,hb,hp,hC,hpos,hA,_⟩ := exists_area_normalized_radius_literal W hfull
  have hpos' : 0<volume.real (secondBody W lam S) := hC.symm ▸ hpos
  exact ⟨lam,hlam,m,N,b,B,hne,hN,hB,hb,hp,hC,hpos,hA,
    fun _ _ ht hh=>heat_lower_literal W hn hS hfull hW hρ hlam N b hN hC hne hpos' hb hp B hB hA ht hh⟩

end AcuteSets
