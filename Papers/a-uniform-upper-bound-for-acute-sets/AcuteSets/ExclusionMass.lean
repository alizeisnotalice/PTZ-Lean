import AcuteSets.InteriorSurvival

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric
open scoped ENNReal Pointwise BigOperators InnerProductSpace
variable {n : ℕ} {S : Finset (Point (n+1))}
attribute [local instance] Classical.propDecidable

theorem L2_measurable : Measurable L2 := by
  let A : Set (ℝ×ℝ) := {p | 0<p.2 ∧ p.2<p.1}
  have hA : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_fst)
  have hl : Measurable laplaceQuantileSq := by
    unfold laplaceQuantileSq
    exact ((((measurable_const.sub measurable_id).log).pow_const _).div_const _)
  have hM : Measurable (A.indicator (fun p=>laplaceQuantileSq p.2)) :=
    (hl.comp measurable_snd).indicator hA
  have hm := (hM.stronglyMeasurable.integral_prod_right' (ν:=(volume : Measure ℝ))).measurable
  have he (f : ℝ) : (fun x=>A.indicator (fun p=>laplaceQuantileSq p.2) (f,x))=
      (Ioo 0 f).indicator laplaceQuantileSq := by
    funext x
    by_cases hx : x∈Ioo 0 f
    · rw [indicator_of_mem hx,indicator_of_mem (show (f,x)∈A from hx)]
    · rw [indicator_of_notMem hx,indicator_of_notMem (show (f,x)∉A from hx)]
  have hE : (fun f=>∫ x,A.indicator (fun p=>laplaceQuantileSq p.2) (f,x))=
      fun f=>∫ x in Ioo 0 f,laplaceQuantileSq x := by
    funext f
    rw [he,integral_indicator measurableSet_Ioo]
  rw [hE] at hm
  exact (hm.const_mul 4).sub measurable_id

theorem L1_measurable : Measurable L1 := by unfold L1;fun_prop

theorem apertureBeta_measurable : Measurable apertureBeta := by
  have hz : Measurable betaZ := by unfold betaZ;exact (L1_measurable.pow_const _).div ((((measurable_const.add measurable_id).add_const _).pow_const _).const_mul _)
  have hv : Measurable betaV := by unfold betaV;exact (L2_measurable.max measurable_const).div_const _
  unfold apertureBeta
  exact ((hz.const_mul 2).div (measurable_const.add hz)).max ((hv.div_const _).add ((hv.pow_const _).const_mul _ |>.div_const _))

/-- Actual set of excluded endpoint mass thresholds in [1/2,ρ]. Its
Lebesgue length is the exact loss of possible endpoint mass. -/
def excludedSet (ρ d r : ℝ) : Set ℝ := {f | f∈Icc (1/2) ρ ∧ d<apertureBeta f*r}

def excludedMass (ρ d r : ℝ) : ℝ := volume.real (excludedSet ρ d r)

theorem excludedSet_measurable (ρ d r : ℝ) : MeasurableSet (excludedSet ρ d r) :=
  measurableSet_Icc.inter (measurableSet_lt measurable_const (apertureBeta_measurable.mul_const r))

theorem excludedSet_finite (ρ d r : ℝ) : volume (excludedSet ρ d r)≠∞ :=
  measure_ne_top_of_subset (fun _ h=>h.1) isCompact_Icc.measure_ne_top

theorem excludedMass_nonneg (ρ d r : ℝ) : 0≤excludedMass ρ d r := measureReal_nonneg

theorem excludedMass_measurable (ρ : ℝ) : Measurable (fun p : ℝ×ℝ=>excludedMass ρ p.1 p.2) := by
  let A : Set ((ℝ×ℝ)×ℝ) := {p | p.2∈Icc (1/2) ρ ∧ p.1.1<apertureBeta p.2*p.1.2}
  have hA : MeasurableSet A := (measurableSet_Icc.preimage measurable_snd).inter
    (measurableSet_lt (measurable_fst.comp measurable_fst) ((apertureBeta_measurable.comp measurable_snd).mul (measurable_snd.comp measurable_fst)))
  exact (measurable_measure_prodMk_left (ν:=(volume : Measure ℝ)) hA).ennreal_toReal

theorem excludedMass_le (ρ d r a : ℝ) (ha : a≤ρ)
    (hn : ∀ f∈excludedSet ρ d r,a≤f) :
    a+excludedMass ρ d r≤ρ := by
  have hs : excludedSet ρ d r⊆Icc a ρ := fun f hf=>⟨hn f hf,hf.1.2⟩
  have h := measureReal_mono (μ:=(volume:Measure ℝ)) hs isCompact_Icc.measure_ne_top
  rw [measureReal_def (s:=Icc a ρ),Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr ha)] at h
  exact (add_le_add_left h a).trans_eq (by ring)

theorem excludedMass_le_rho {ρ d r : ℝ} (hρ : 0≤ρ) : excludedMass ρ d r≤ρ := by
  have h := excludedMass_le ρ d r 0 hρ (fun f hf=>by linarith [hf.1.1])
  simpa only [zero_add] using h

theorem excludedMass_zero_radius {ρ d : ℝ} (hd : 0≤d) : excludedMass ρ d 0=0 := by
  have he : excludedSet ρ d 0=∅ := by
    ext f; simp [excludedSet,not_lt_of_ge hd]
  rw [excludedMass,he,measureReal_empty]

theorem packingRho_geom (S : Finset (Point (n+1))) :
    packingRho S=((1/2:ℝ)^(n+1))*S.card := by unfold packingRho;rw [one_div,inv_pow,div_eq_mul_inv,mul_comm]

theorem matchingMass_arrows_eq (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (S : Finset (Point (n+1))) (x : Point (n+1)) :
    matchingMass (arrows W lam S x)=endpointMass W lam S x := by
  unfold matchingMass endpointMass
  rw [one_div,inv_pow,div_eq_mul_inv,mul_comm]

theorem exterior_high_mass_excluded (W : Point (n+1) ≃L[ℝ] Point (n+1)) (hn : 1≤n)
    (hS : IsAcute (S:Set (Point (n+1)))) (hfull : (interior (hull S)).Nonempty)
    (hW : ∀ v : Point (n+1),directionalMoment (W '' differenceBody S) v=‖v‖^2)
    (hρ : (1999/2000:ℝ)≤packingRho S)
    {lam : ℝ} (hlam : 0<lam) {y a : Point (n+1)} (ha : ‖a‖=1)
    {R h s : ℝ} (hR : 0≤R) (hh : 0<h) (hs : h<s)
    (hx : y+s • a∉secondBody W lam S)
    (hball : closedBall (y-R • a) R⊆secondBody W lam S) :
    matchingMass (highArrows W lam S (y+s • a) h)+excludedMass (packingRho S) (s-h) R≤packingRho S := by
  let E := highArrows W lam S (y+s • a) h
  have hE : IsDirectedMatching S E := matching_subset (arrows_matching W hlam hS hx) (Finset.filter_subset _ _)
  apply excludedMass_le _ _ _ _ (by rw [packingRho_geom];exact matching_mass_le_rho hE)
  intro f hf
  by_contra! h
  have hh' := exterior_high_threshold W hn hS hfull hW (by rwa [←packingRho_geom]) hlam ha hR hh hs hf.1.1 hx hball h
  exact not_lt_of_ge hh' hf.2

theorem interior_survival_mass_excluded (W : Point (n+1) ≃L[ℝ] Point (n+1)) (hn : 1≤n)
    (hS : IsAcute (S:Set (Point (n+1)))) (hfull : (interior (hull S)).Nonempty)
    (hW : ∀ v : Point (n+1),directionalMoment (W '' differenceBody S) v=‖v‖^2)
    (hρ : (1999/2000:ℝ)≤packingRho S)
    {lam : ℝ} (hlam : 0<lam) {y a z : Point (n+1)} (ha : ‖a‖=1)
    {R h u : ℝ} (hh : 0<h) (hu : 0≤u) (huh : u≤h)
    (hx' : y-u • a∈interior (secondBody W lam S))
    (hball : closedBall (y-R • a) R⊆secondBody W lam S) :
    matchingMass (reversedSurvival W lam S (y-u • a) z h)+
      excludedMass (packingRho S) (h-u) (max (R-h) 0)≤packingRho S := by
  apply excludedMass_le _ _ _ _ (by rw [packingRho_geom];exact reversedSurvival_mass_bound W hlam hS hx')
  intro f hf
  by_contra! h
  have hh' := interior_survival_threshold W hn hS hfull hW (by rwa [←packingRho_geom]) hlam ha hh hu huh hf.1.1 hx' hball h
  exact not_lt_of_ge hh' hf.2

end AcuteSets
