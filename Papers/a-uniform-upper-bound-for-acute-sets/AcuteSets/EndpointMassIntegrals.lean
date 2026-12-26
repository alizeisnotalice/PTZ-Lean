import AcuteSets.EndpointGains

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric ProbabilityTheory
open scoped InnerProductSpace Pointwise ENNReal BigOperators
attribute [local instance] Classical.propDecidable
variable {n : ℕ} {S : Finset (Point (n+1))}

def massWeightE (n : ℕ) : ℝ≥0∞ := ENNReal.ofReal (((1/2:ℝ)^(n+1))*2)
def matchingMassE (E : Finset (Edge n)) : ℝ≥0∞ := ENNReal.ofReal (matchingMass E)
def rhoE (S : Finset (Point (n+1))) : ℝ≥0∞ := ENNReal.ofReal (packingRho S)
def hitE (C : Set (Point (n+1))) (t : ℝ) (x : Point (n+1)) := ENNReal.ofReal (hitProbability C t x)

theorem matchingMassE_count (E : Finset (Edge n)) : matchingMassE E=massWeightE n*(E.card:ℝ≥0∞) := by
  unfold matchingMassE matchingMass massWeightE
  rw [←mul_assoc,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]

theorem mass_filter_eq_sum (U : Finset (Edge n)) (p : Edge n→Prop) :
    matchingMassE (U.filter p)=∑ e∈U,(if p e then massWeightE n else 0) := by
  rw [matchingMassE_count,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm]

theorem heatEdgeHeight_continuous (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (S : Finset (Point (n+1))) (e : Edge n) :
    Continuous (fun x=>edgeHeight W lam S x e) := (continuous_const.inner continuous_id).sub continuous_const

theorem highArrows_massE_measurable (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (h : ℝ) :
    Measurable (fun x=>matchingMassE (highArrows W lam S x h)) := by
  have he (x : Point (n+1)) : highArrows W lam S x h=(S.product S).filter
      (fun e=>HasArrow W lam S x e.1 e.2 ∧ h<edgeHeight W lam S x e) := by
    rw [highArrows,arrows,Finset.filter_filter]
  have heq : (fun x=>matchingMassE (highArrows W lam S x h))=(fun x=>∑ e∈S.product S,if HasArrow W lam S x e.1 e.2 ∧ h<edgeHeight W lam S x e then massWeightE n else 0) := by
    funext x
    rw [he]
    convert mass_filter_eq_sum (S.product S) (fun e=>HasArrow W lam S x e.1 e.2 ∧ h<edgeHeight W lam S x e) using 1
    all_goals first | congr 1 | rfl
    all_goals first | (apply Finset.ext; intro e; simp only [Finset.mem_filter]) | (funext e; by_cases hE : HasArrow W lam S x e.1 e.2 ∧ h<edgeHeight W lam S x e <;> simp only [hE,if_true,if_false])
  rw [heq]
  exact Finset.measurable_sum _ (fun (e : Edge n) _=>measurable_const.piecewise
    ((arrow_pred_measurable W lam e.1 e.2).inter (measurableSet_lt measurable_const (heatEdgeHeight_continuous W lam S e).measurable))
    measurable_const)

theorem lowArrows_massE_measurable (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (h : ℝ) :
    Measurable (fun x=>matchingMassE (lowArrows W lam S x h)) := by
  have he (x : Point (n+1)) : lowArrows W lam S x h=(S.product S).filter
      (fun e=>HasArrow W lam S x e.1 e.2 ∧ edgeHeight W lam S x e≤h) := by
    rw [lowArrows,arrows,Finset.filter_filter]
  have heq : (fun x=>matchingMassE (lowArrows W lam S x h))=(fun x=>∑ e∈S.product S,if HasArrow W lam S x e.1 e.2 ∧ edgeHeight W lam S x e≤h then massWeightE n else 0) := by
    funext x
    rw [he]
    convert mass_filter_eq_sum (S.product S) (fun e=>HasArrow W lam S x e.1 e.2 ∧ edgeHeight W lam S x e≤h) using 1
    all_goals first | congr 1 | rfl
    all_goals first | (apply Finset.ext; intro e; simp only [Finset.mem_filter]) | (funext e; by_cases hE : HasArrow W lam S x e.1 e.2 ∧ edgeHeight W lam S x e≤h <;> simp only [hE,if_true,if_false])
  rw [heq]
  exact Finset.measurable_sum _ (fun (e : Edge n) _=>measurable_const.piecewise
    ((arrow_pred_measurable W lam e.1 e.2).inter (measurableSet_le (heatEdgeHeight_continuous W lam S e).measurable measurable_const))
    measurable_const)

theorem high_low_massE_sum (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (x : Point (n+1)) (h : ℝ) :
    matchingMassE (highArrows W lam S x h)+matchingMassE (lowArrows W lam S x h)=
      ENNReal.ofReal (endpointMass W lam S x) := by
  rw [←matchingMass_arrows_eq]
  change matchingMassE (highArrows W lam S x h)+matchingMassE (lowArrows W lam S x h)=matchingMassE (arrows W lam S x)
  rw [highArrows,lowArrows,mass_filter_eq_sum,mass_filter_eq_sum,←Finset.sum_add_distrib]
  have he : matchingMassE (arrows W lam S x)=∑ e∈arrows W lam S x,massWeightE n := by
    rw [matchingMassE_count,Finset.sum_const,nsmul_eq_mul,mul_comm]
  rw [he]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h' : h<edgeHeight W lam S x e
  · simp [h',not_le_of_gt h']
  · simp [h',le_of_not_gt h']

theorem highMassE_le_rhoE (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S:Set (Point (n+1)))) {x : Point (n+1)} (hx : x∉secondBody W lam S) (h : ℝ) :
    matchingMassE (highArrows W lam S x h)≤rhoE S := by
  apply ENNReal.ofReal_le_ofReal
  rw [packingRho_geom]
  exact matching_mass_le_rho (matching_subset (arrows_matching W hlam hS hx) (Finset.filter_subset _ _))

theorem highMassE_zero_of_distance (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S:Set (Point (n+1)))) {x : Point (n+1)} (hx : x∉secondBody W lam S)
    {h : ℝ} (hh : infDist x (secondBody W lam S)≤h) :
    matchingMassE (highArrows W lam S x h)=0 := by
  have he : highArrows W lam S x h=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    have he' := Finset.mem_filter.mp he
    exact not_lt_of_ge ((edgeHeight_bounds W hlam hS hx he'.1).2.2.trans hh) he'.2
  rw [he,matchingMassE_count,Finset.card_empty,Nat.cast_zero,mul_zero]

theorem hitE_measurable {C : Set (Point (n+1))} (hC : MeasurableSet C) (t : ℝ) :
    Measurable (hitE C t) := (hitProbability_measurable hC t).ennreal_ofReal

def highHeatE (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (S : Finset (Point (n+1))) (t h : ℝ) :=
  ∫⁻ x in (secondBody W lam S)ᶜ,matchingMassE (highArrows W lam S x h)*hitE (secondBody W lam S) t x ∂ambientNormalized (secondBody W lam S)

def lowHeatE (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (S : Finset (Point (n+1))) (t h : ℝ) :=
  ∫⁻ x in (secondBody W lam S)ᶜ,matchingMassE (lowArrows W lam S x h)*hitE (secondBody W lam S) t x ∂ambientNormalized (secondBody W lam S)

/-- Both actual high/low terms sum to the original arrow-weighted
Gaussian heat integral, in nonnegative integral notation. -/
theorem arrowHeat_high_low (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S:Set (Point (n+1)))) (hpos : 0<volume.real (secondBody W lam S)) (t h : ℝ) :
    ENNReal.ofReal (arrowHeat W lam S t)=highHeatE W lam S t h+lowHeatE W lam S t h := by
  let C := secondBody W lam S
  have hC := secondBody_compact W lam (S:=S)
  have hi := endpointMass_hit_integrable W hlam hS t
  have hfin : (volume C)⁻¹≠∞ := ENNReal.inv_ne_top.mpr (ENNReal.toReal_pos_iff.mp hpos).1.ne'
  have hi' : IntegrableOn (fun x=>endpointMass W lam S x*hitProbability C t x) Cᶜ (ambientNormalized C) := by
    unfold ambientNormalized
    rw [IntegrableOn,Measure.restrict_smul]
    exact hi.smul_measure hfin
  rw [arrowHeat,ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ fun x=>mul_nonneg (endpointMass_nonneg W lam S x) (hitProbability_nonneg C t x))]
  rw [highHeatE,lowHeatE,←lintegral_add_right _ ((lowArrows_massE_measurable W lam h).mul (hitE_measurable hC.measurableSet t))]
  apply lintegral_congr
  intro x
  rw [←add_mul,high_low_massE_sum,hitE,←ENNReal.ofReal_mul (endpointMass_nonneg W lam S x)]

end AcuteSets
