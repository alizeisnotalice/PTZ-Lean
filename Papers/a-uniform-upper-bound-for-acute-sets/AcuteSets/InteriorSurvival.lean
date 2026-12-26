import AcuteSets.EndpointCone

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric
open scoped InnerProductSpace Pointwise ENNReal BigOperators
variable {n : ℕ} {S : Finset (Point (n+1))}
attribute [local instance] Classical.propDecidable

/-- Literal low-height pairs at a common interior endpoint x'. Their
original exterior points can differ. -/
def lowCandidates (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (S : Finset (Point (n+1)))
    (x' : Point (n+1)) (h : ℝ) : Finset (Edge n) :=
  (S.product S).filter fun e=>x'+secondMap W lam (e.2-e.1)∉secondBody W lam S ∧
    edgeHeight W lam S (x'+secondMap W lam (e.2-e.1)) e≤h

/-- Both endpoints use the same z=x'+tG for all actual pair survival. -/
def survivalPairs (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (S : Finset (Point (n+1)))
    (x' z : Point (n+1)) (h : ℝ) : Finset (Edge n) :=
  (lowCandidates W lam S x' h).filter fun e=>z+secondMap W lam (e.2-e.1)∈interior (secondBody W lam S)

def reversedSurvival (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (S : Finset (Point (n+1)))
    (x' z : Point (n+1)) (h : ℝ) : Finset (Edge n) :=
  (survivalPairs W lam S x' z h).image Prod.swap

theorem reversedSurvival_card (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (S : Finset (Point (n+1)))
    (x' z : Point (n+1)) (h : ℝ) :
    (reversedSurvival W lam S x' z h).card=(survivalPairs W lam S x' z h).card :=
  Finset.card_image_of_injOn Prod.swap_injective.injOn

theorem mem_lowCandidates_arrow (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ)
    {x' : Point (n+1)} (hx' : x'∈interior (secondBody W lam S)) {h : ℝ} {e : Edge n}
    (he : e∈lowCandidates W lam S x' h) :
    let x := x'+secondMap W lam (e.2-e.1)
    x∉secondBody W lam S ∧ HasArrow W lam S x e.1 e.2 ∧ edgeHeight W lam S x e≤h := by
  have hh := Finset.mem_filter.mp he
  have hS := Finset.mem_product.mp hh.1
  refine ⟨hh.2.1,⟨hS.1,hS.2,?_⟩,hh.2.2⟩
  rw [add_sub_cancel_right];exact hx'

theorem lowCandidates_distance_le (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S:Set (Point (n+1)))) {x' : Point (n+1)} (hx' : x'∈interior (secondBody W lam S))
    {h : ℝ} (hne : (lowCandidates W lam S x' h).Nonempty) :
    infDist x' (frontier (secondBody W lam S))≤h := by
  obtain ⟨e,he⟩ := hne
  obtain ⟨hx,ha,hheight⟩ := mem_lowCandidates_arrow W lam hx' he
  have hh := (edgeHeight_bounds W hlam hS hx (mem_arrows_iff.mpr ha)).2.1
  rw [add_sub_cancel_right] at hh
  exact hh.trans hheight

/-- All surviving pairs reversed belong to the actual single matching
at the SAME exterior point z. In the empty case no outside assertion
is needed. -/
theorem reversedSurvival_subset (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S:Set (Point (n+1)))) {x' : Point (n+1)} (hx' : x'∈interior (secondBody W lam S))
    {z : Point (n+1)} {h : ℝ} :
    reversedSurvival W lam S x' z h⊆arrows W lam S z := by
  intro e he
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
  have hq' := Finset.mem_filter.mp hq
  obtain ⟨hx,ha,hh⟩ := mem_lowCandidates_arrow W lam hx' hq'.1
  have hs := survivor_reversed_arrow W hlam hS ha.1 ha.2.1 (arrow_noloop W hx ha) hq'.2
  exact mem_arrows_iff.mpr hs.2

theorem reversedSurvival_nonempty_exterior (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S:Set (Point (n+1)))) {x' : Point (n+1)} (hx' : x'∈interior (secondBody W lam S))
    {z : Point (n+1)} {h : ℝ} (hne : (reversedSurvival W lam S x' z h).Nonempty) :
    z∉secondBody W lam S := by
  obtain ⟨e,he⟩ := hne
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
  have hq' := Finset.mem_filter.mp hq
  obtain ⟨hx,ha,hh⟩ := mem_lowCandidates_arrow W lam hx' hq'.1
  exact (survivor_reversed_arrow W hlam hS ha.1 ha.2.1 (arrow_noloop W hx ha) hq'.2).1

theorem reversedSurvival_mass_bound (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S:Set (Point (n+1)))) {x' : Point (n+1)} (hx' : x'∈interior (secondBody W lam S))
    {z : Point (n+1)} {h : ℝ} :
    matchingMass (reversedSurvival W lam S x' z h)≤
      ((1/2:ℝ)^(n+1))*S.card := by
  by_cases hne : (reversedSurvival W lam S x' z h).Nonempty
  · have hz := reversedSurvival_nonempty_exterior W hlam hS hx' hne
    exact matching_mass_le_rho (matching_subset (arrows_matching W hlam hS hz) (reversedSurvival_subset W hlam hS hx'))
  · have he := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [he,matchingMass,Finset.card_empty,Nat.cast_zero,mul_zero,mul_zero]
    positivity

/-- Exact low-height interior cone of the common-vector reversed
surviving matching, for actual normal coordinates. -/
theorem interior_survival_threshold (W : Point (n+1) ≃L[ℝ] Point (n+1)) (hn : 1≤n)
    (hS : IsAcute (S:Set (Point (n+1)))) (hfull : (interior (hull S)).Nonempty)
    (hW : ∀ v : Point (n+1),directionalMoment (W '' differenceBody S) v=‖v‖^2)
    (hρ : (1999/2000:ℝ)≤((1/2:ℝ)^(n+1))*S.card)
    {lam : ℝ} (hlam : 0<lam) {y a z : Point (n+1)} (ha : ‖a‖=1)
    {R h u f : ℝ} (hh : 0<h) (hu : 0≤u) (huh : u≤h) (hf : 1/2≤f)
    (hx' : y-u • a∈interior (secondBody W lam S))
    (hball : closedBall (y-R • a) R⊆secondBody W lam S)
    (hmass : f<matchingMass (reversedSurvival W lam S (y-u • a) z h)) :
    apertureBeta f*max (R-h) 0≤h-u := by
  by_cases hRh : h<R
  · have hR : 0≤R := by linarith
    let E := reversedSurvival W lam S (y-u • a) z h
    have hEne : E.Nonempty := by
      by_contra! h
      have he := Finset.not_nonempty_iff_eq_empty.mp h
      change f<matchingMass E at hmass
      rw [he,matchingMass,Finset.card_empty,Nat.cast_zero,mul_zero,mul_zero] at hmass
      linarith
    have hz := reversedSurvival_nonempty_exterior W hlam hS hx' hEne
    have hE : IsDirectedMatching S E := matching_subset (arrows_matching W hlam hS hz) (reversedSurvival_subset W hlam hS hx' (h:=h))
    have hf' : 1/2<matchingMass E := hf.trans_lt hmass
    have hρ1 : ((1/2:ℝ)^(n+1))*S.card≤1 := by
      have h := mul_le_mul_of_nonneg_left (packing_card_full hS (D_positive_of_hull_interior hfull)) (by positivity : 0≤(1/2:ℝ)^(n+1))
      rw [←mul_pow,show (1/2:ℝ)*2=1 by norm_num,one_pow] at h
      exact h
    have hm1 : matchingMass E≤1 := (matching_mass_le_rho hE).trans hρ1
    let c := (R-h)/(R-u)
    let θ := Real.arccos c
    have hc0 : 0<c := div_pos (by linarith) (by linarith)
    have hc1 : c≤1 := (div_le_one (by linarith)).mpr (by linarith)
    have hθ1 : θ<Real.pi/2 := Real.arccos_lt_pi_div_two.mpr hc0
    have hangle (e : Edge n) (he : e∈E) : InnerProductGeometry.angle a (edgeVec W e)≤θ := by
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp he
      have hqc := (Finset.mem_filter.mp hq).1
      obtain ⟨hx,harrow,hh'⟩ := mem_lowCandidates_arrow W lam hx' hqc
      have hEnd := hE.1 _ he
      have hunit := heatEdgeUnit_norm W hEnd.2.2
      have hheight := (edgeHeight_bounds W hlam hS hx (mem_arrows_iff.mpr harrow)).1
      rw [add_sub_cancel_right] at hheight
      have hheight' : supportValue (secondBody W lam S) (heatEdgeUnit W q.swap)-
          ⟪heatEdgeUnit W q.swap,y-u • a⟫_ℝ≤h := by
        change supportValue (secondBody W lam S) (heatEdgeUnit W (q.2,q.1))-⟪heatEdgeUnit W (q.2,q.1),y-u • a⟫_ℝ≤h
        rw [heatEdgeUnit_rev,inner_neg_left,sub_neg_eq_add,←hheight]
        exact hh'
      have hcone := interior_cone hR hunit hball (fun w hw=>heatEdgeUnit_support W hlam hS hEnd.1 hEnd.2.1 hEnd.2.2 w hw) hheight'
      have hdot : c≤⟪a,heatEdgeUnit W q.swap⟫_ℝ := (div_le_iff₀ (by linarith : 0<R-u)).mpr (by linarith)
      rw [←heatEdgeUnit_angle_eq W hEnd.2.2,InnerProductGeometry.angle,ha,hunit,mul_one,div_one]
      exact Real.arccos_le_arccos hdot
    have hβ := matching_aperture_threshold W hn hS hfull hW hρ hE hf' ha hθ1 hangle
    have hβ' := (apertureBeta_mono hf hmass.le hm1).trans hβ
    change apertureBeta f≤(Real.cos (Real.arccos c))⁻¹-1 at hβ'
    rw [Real.cos_arccos (by linarith) hc1] at hβ'
    have he : c⁻¹-1=(h-u)/(R-h) := by dsimp [c];field_simp [show R-h≠0 by linarith,show R-u≠0 by linarith] <;> ring
    rw [he] at hβ'
    rw [max_eq_left (sub_nonneg.mpr hRh.le)]
    exact (le_div_iff₀ (sub_pos.mpr hRh)).mp hβ'
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt hRh)),mul_zero]
    exact sub_nonneg.mpr huh

end AcuteSets
