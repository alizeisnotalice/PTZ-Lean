import AcuteSets.EndpointMassIntegrals

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric
open scoped InnerProductSpace Pointwise ENNReal BigOperators
attribute [local instance] Classical.propDecidable
variable {n m : ℕ}

def distanceTailE (t h : ℝ) (s : ℝ) : ℝ≥0∞ := (Ioi h).indicator (Qe t) s

def exteriorTailE (t h : ℝ) : ℝ≥0∞ := ∫⁻ s in Ioi h,Qe t s*ENNReal.ofReal (Real.exp s)

def interiorTailE (μ : Measure ℝ) (t h : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioi h,Qe t s*μ (Ici s)

def densityPenalty (t h : ℝ) : ℝ :=
  ∫ s in Ioi h,normalQ (s/t)*(Real.exp s-1+s)

def densityPenaltyE (t h : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Ioi h,Qe t s*ENNReal.ofReal (Real.exp s-1+s)

theorem distanceTailE_measurable (t h : ℝ) : Measurable (distanceTailE t h) :=
  (Qe_measurable t).indicator measurableSet_Ioi

theorem exteriorTailE_finite {t h : ℝ} (ht : 0<t) (hh : 0≤h) : exteriorTailE t h≠∞ :=
  Qe_exp_finite ht hh

theorem interiorTailE_le_exterior (μ : Measure ℝ) [IsProbabilityMeasure μ] {t h : ℝ} (hh : 0≤h) :
    interiorTailE μ t h≤exteriorTailE t h := by
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have h1 : μ (Ici s)≤1 := prob_le_one
  have h2 : (1:ℝ≥0∞)≤ENNReal.ofReal (Real.exp s) := by
    rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal (by rw [←Real.exp_zero];exact Real.exp_le_exp.mpr (hh.trans hs.le))
  exact mul_le_mul_left' (h1.trans h2) _

theorem densityPenalty_integrable {t h : ℝ} (ht : 0<t) (hh : 0≤h) :
    IntegrableOn (fun s=>normalQ (s/t)*(Real.exp s-1+s)) (Ioi h) volume := by
  have he : (fun s : ℝ=>normalQ (s/t)*(Real.exp s-1+s))=
      (fun s : ℝ=>normalQ (s/t)*Real.exp s-normalQ (s/t)+normalQ (s/t)*s) := by
    funext s; ring
  rw [he]
  exact ((normalQ_scaled_exp_integrable ht hh).sub (normalQ_scaled_integrable ht hh)).add (normalQ_scaled_s_integrable ht hh)

theorem densityPenaltyE_eq {t h : ℝ} (ht : 0<t) (hh : 0≤h) :
    densityPenaltyE t h=ENNReal.ofReal (densityPenalty t h) := by
  rw [densityPenalty,ofReal_integral_eq_lintegral_ofReal (densityPenalty_integrable ht hh)]
  · apply lintegral_congr
    intro s
    rw [Qe,←ENNReal.ofReal_mul (normalQ_nonneg _)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have he := Real.add_one_le_exp s
    exact mul_nonneg (normalQ_nonneg _) (by linarith [hh.trans hs.le])

theorem densityPenaltyE_finite {t h : ℝ} (ht : 0<t) (hh : 0≤h) : densityPenaltyE t h≠∞ := by
  rw [densityPenaltyE_eq ht hh];exact ENNReal.ofReal_ne_top

/-- The original exterior and interior density errors, keeping the
negative lower estimate 1−s valid on the entire positive half-line. -/
theorem density_error_bound (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : ∀ s,0≤s→1-s≤tailProb μ s) {t h : ℝ} (hh : 0≤h) :
    exteriorTailE t h ≤ interiorTailE μ t h+densityPenaltyE t h := by
  have hm : Measurable (fun s : ℝ=>Qe t s*ENNReal.ofReal (Real.exp s-1+s)) := (Qe_measurable t).mul (((Real.continuous_exp.sub (continuous_const (y:=(1:ℝ)))).add continuous_id).measurable.ennreal_ofReal)
  rw [exteriorTailE,interiorTailE,densityPenaltyE,←lintegral_add_right _ hm]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hs0 := hh.trans hs.le
  have htail := hμ s hs0
  have hpen : 0≤Real.exp s-1+s := by linarith [Real.add_one_le_exp s]
  have hreal : Real.exp s≤tailProb μ s+(Real.exp s-1+s) := by linarith
  have htail' : ENNReal.ofReal (tailProb μ s)=μ (Ici s) := ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [←mul_add,←htail',←ENNReal.ofReal_add (show 0≤tailProb μ s from measureReal_nonneg) hpen]
  exact mul_le_mul_left' (ENNReal.ofReal_le_ofReal hreal) _

/-- The actual exterior baseline integral, from genuine pushforward
domination by the exponential density. -/
theorem exterior_distance_tail_le (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hC : IsCompact (halfspaceBody N b)) (hb : ∀ i,0<b i)
    (hpos : 0<volume.real (halfspaceBody N b)) (hp : Function.Injective (fun i=>(N i,b i)))
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : ∀ i,B i 0=N i)
    (hA : facetArea N b B=volume.real (halfspaceBody N b)) {t h : ℝ} (hh : 0≤h) :
    (∫⁻ x in (halfspaceBody N b)ᶜ,distanceTailE t h (infDist x (halfspaceBody N b)) ∂ambientNormalized (halfspaceBody N b))≤
      exteriorTailE t h := by
  let C := halfspaceBody N b
  change (∫⁻ x,distanceTailE t h (infDist x C) ∂(ambientNormalized C).restrict Cᶜ)≤_
  rw [ambientNormalized,Measure.restrict_smul,←lintegral_map (distanceTailE_measurable t h) (continuous_infDist_pt C).measurable]
  change (∫⁻ s,distanceTailE t h s ∂exteriorDistanceLaw C)≤exteriorTailE t h
  refine (lintegral_mono' (actual_exterior_measure_le N b hN hC hb hpos hp B hB hA) le_rfl).trans_eq ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ expExteriorDensity_measurable (distanceTailE_measurable t h)]
  rw [exteriorTailE,←lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro s
  change expExteriorDensity s*distanceTailE t h s=(Ioi h).indicator (fun s=>Qe t s*ENNReal.ofReal (Real.exp s)) s
  by_cases hs : s∈Ioi h
  · have hs0 : 0<s := hh.trans_lt hs
    rw [distanceTailE,indicator_of_mem hs,indicator_of_mem hs,expExteriorDensity,indicator_of_mem (show s∈Ioi (0:ℝ) from hs0),mul_comm]
  · rw [distanceTailE,indicator_of_notMem hs,indicator_of_notMem hs,mul_zero]

/-- Interior baseline integral against the exact genuine survival density. -/
theorem interior_distance_tail_eq (N : Fin (m+1)→Point (n+1)) (b : Fin (m+1)→ℝ)
    (hN : ∀ i,‖N i‖=1) (hC : IsCompact (halfspaceBody N b)) (hpos : 0<volume.real (halfspaceBody N b))
    (hp : Function.Injective (fun i=>(N i,b i))) (hne : ∀ i,(positiveCoeffs N i).Nonempty)
    (B : Fin (m+1)→OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) (hB : ∀ i,B i 0=N i)
    (hA : facetArea N b B=volume.real (halfspaceBody N b)) {t h : ℝ} (hh : 0≤h) :
    (∫⁻ x in halfspaceBody N b,distanceTailE t h (infDist x (frontier (halfspaceBody N b))) ∂ambientNormalized (halfspaceBody N b))=
      interiorTailE (radiusLaw N b hne B) t h := by
  let C := halfspaceBody N b
  let μ := radiusLaw N b hne B
  change (∫⁻ x,distanceTailE t h (infDist x (frontier C)) ∂(ambientNormalized C).restrict C)=_
  rw [ambientNormalized,Measure.restrict_smul,←lintegral_map (distanceTailE_measurable t h) (continuous_infDist_pt (frontier C)).measurable]
  change (∫⁻ s,distanceTailE t h s ∂Measure.map (fun x=>infDist x (frontier C)) (normalizedBody C))=_
  rw [actual_interior_distance_density N b hN hC hpos hp hne B hB hA,
    lintegral_withDensity_eq_lintegral_mul _ (radiusTailDensity_measurable μ) (distanceTailE_measurable t h)]
  rw [interiorTailE,←lintegral_indicator measurableSet_Ioi]
  apply lintegral_congr
  intro s
  change radiusTailDensity μ s*distanceTailE t h s=(Ioi h).indicator (fun s=>Qe t s*μ (Ici s)) s
  by_cases hs : s∈Ioi h
  · have hs0 : 0≤s := hh.trans hs.le
    rw [distanceTailE,indicator_of_mem hs,indicator_of_mem hs,radiusTailDensity,indicator_of_mem (show s∈Ici (0:ℝ) from hs0),mul_comm]
  · rw [distanceTailE,indicator_of_notMem hs,indicator_of_notMem hs,mul_zero]

end AcuteSets
