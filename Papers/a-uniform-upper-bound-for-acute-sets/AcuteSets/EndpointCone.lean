import AcuteSets.OutwardNormal

noncomputable section
namespace AcuteSets
open Set MeasureTheory Metric
open scoped InnerProductSpace ENNReal BigOperators
variable {n m : ℕ} {S : Finset (Point (n+1))}
attribute [local instance] Classical.propDecidable

def heatEdgeUnit (W : Point (n+1) ≃L[ℝ] Point (n+1)) (e : Edge n) : Point (n+1) :=
  ‖W (e.2-e.1)‖⁻¹ • W (e.2-e.1)

def edgeHeight (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (S : Finset (Point (n+1)))
    (x : Point (n+1)) (e : Edge n) : ℝ :=
  ⟪heatEdgeUnit W e,x⟫_ℝ-supportValue (secondBody W lam S) (heatEdgeUnit W e)

def highArrows (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (S : Finset (Point (n+1)))
    (x : Point (n+1)) (h : ℝ) : Finset (Edge n) :=
  (arrows W lam S x).filter fun e=>h<edgeHeight W lam S x e

def lowArrows (W : Point (n+1) ≃L[ℝ] Point (n+1)) (lam : ℝ) (S : Finset (Point (n+1)))
    (x : Point (n+1)) (h : ℝ) : Finset (Edge n) :=
  (arrows W lam S x).filter fun e=>edgeHeight W lam S x e≤h

def matchingMass (E : Finset (Edge n)) : ℝ := ((1/2:ℝ)^(n+1))*(2*E.card)

theorem matchingMass_nonneg (E : Finset (Edge n)) : 0≤matchingMass E := by unfold matchingMass;positivity

theorem arrows_matching (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S:Set (Point (n+1)))) {x : Point (n+1)} (hx : x∉secondBody W lam S) :
    IsDirectedMatching S (arrows W lam S x) := by
  refine ⟨?_,arrows_pairwise_endpoints W hlam hS hx⟩
  intro e he
  have hh := mem_arrows_iff.mp he
  exact ⟨hh.1,hh.2.1,arrow_noloop W hx hh⟩

theorem matching_subset {E F : Finset (Edge n)} (hF : IsDirectedMatching S F) (hEF : E⊆F) :
    IsDirectedMatching S E :=
  ⟨fun e he=>hF.1 e (hEF he),fun e he f hf hne=>hF.2 (hEF he) (hEF hf) hne⟩

theorem heatEdgeUnit_norm (W : Point (n+1) ≃L[ℝ] Point (n+1)) {e : Edge n} (hne : e.1≠e.2) :
    ‖heatEdgeUnit W e‖=1 := by
  have hn : 0<‖W (e.2-e.1)‖ := norm_pos_iff.mpr (W_sub_ne_zero W hne)
  rw [heatEdgeUnit,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne']

theorem heatEdgeUnit_support (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S:Set (Point (n+1)))) {e : Edge n} (hp : e.1∈S) (hq : e.2∈S) (hne : e.1≠e.2)
    (z : Point (n+1)) (hz : z∈secondBody W lam S) :
    ⟪heatEdgeUnit W e,z⟫_ℝ≤supportValue (secondBody W lam S) (heatEdgeUnit W e) := by
  have h := (unit_support_both W hlam hS hp hq hne).1
  change supportValue (secondBody W lam S) (heatEdgeUnit W e)=lam*‖e.2-e.1‖^2/(2*‖W (e.2-e.1)‖) at h
  rw [h,heatEdgeUnit,real_inner_smul_left]
  have h0 : 0<‖W (e.2-e.1)‖ := norm_pos_iff.mpr (W_sub_ne_zero W hne)
  calc
    _ ≤ ‖W (e.2-e.1)‖⁻¹*(lam*‖e.2-e.1‖^2/2) :=
      mul_le_mul_of_nonneg_left ((second_support W hlam hS hp hq hne).1 z hz) (inv_nonneg.mpr h0.le)
    _ = _ := by ring

theorem heatEdgeUnit_rev (W : Point (n+1) ≃L[ℝ] Point (n+1)) (e : Edge n) :
    heatEdgeUnit W (e.2,e.1)=-heatEdgeUnit W e := by
  unfold heatEdgeUnit
  change ‖W (e.1-e.2)‖⁻¹ • W (e.1-e.2)=-(‖W (e.2-e.1)‖⁻¹ • W (e.2-e.1))
  rw [show e.1-e.2=-(e.2-e.1) by abel,map_neg,norm_neg,smul_neg]

theorem heatEdgeUnit_angle_eq (W : Point (n+1) ≃L[ℝ] Point (n+1)) {e : Edge n} (hne : e.1≠e.2)
    (a : Point (n+1)) :
    InnerProductGeometry.angle a (heatEdgeUnit W e)=InnerProductGeometry.angle a (edgeVec W e) := by
  rw [heatEdgeUnit,InnerProductGeometry.angle_smul_right_of_pos _ _ (inv_pos.mpr (norm_pos_iff.mpr (W_sub_ne_zero W hne)))]
  rw [edgeVec,map_sub]

theorem edgeHeight_bounds (W : Point (n+1) ≃L[ℝ] Point (n+1)) {lam : ℝ} (hlam : 0<lam)
    (hS : IsAcute (S:Set (Point (n+1)))) {x : Point (n+1)} (hx : x∉secondBody W lam S)
    {e : Edge n} (he : e∈arrows W lam S x) :
    edgeHeight W lam S x e=supportValue (secondBody W lam S) (-heatEdgeUnit W e)+
      ⟪heatEdgeUnit W e,x-secondMap W lam (e.2-e.1)⟫_ℝ ∧
    infDist (x-secondMap W lam (e.2-e.1)) (frontier (secondBody W lam S))≤edgeHeight W lam S x e ∧
    edgeHeight W lam S x e ≤ infDist x (secondBody W lam S) :=
  (arrow_height_literal W hlam hS hx (mem_arrows_iff.mp he)).2

/-- Exact outer cone counting: if the endpoint mass is larger than a
threshold f, a true tangent-ball exterior height needs the original
β(f) radial excess. This is the actual high-arrow submatching. -/
theorem exterior_high_threshold (W : Point (n+1) ≃L[ℝ] Point (n+1)) (hn : 1≤n)
    (hS : IsAcute (S:Set (Point (n+1)))) (hfull : (interior (hull S)).Nonempty)
    (hW : ∀ v : Point (n+1),directionalMoment (W '' differenceBody S) v=‖v‖^2)
    (hρ : (1999/2000:ℝ)≤((1/2:ℝ)^(n+1))*S.card)
    {lam : ℝ} (hlam : 0<lam) {y a : Point (n+1)} (ha : ‖a‖=1)
    {R h s f : ℝ} (hR : 0≤R) (hh : 0<h) (hs : h<s) (hf : 1/2≤f)
    (hx : y+s • a∉secondBody W lam S)
    (hball : closedBall (y-R • a) R⊆secondBody W lam S)
    (hmass : f<matchingMass (highArrows W lam S (y+s • a) h)) :
    apertureBeta f*R≤s-h := by
  let E := highArrows W lam S (y+s • a) h
  have hE := matching_subset (arrows_matching W hlam hS hx) (Finset.filter_subset _ _ : E⊆arrows W lam S (y+s • a))
  have hf' : 1/2<matchingMass E := hf.trans_lt hmass
  have hρ1 : ((1/2:ℝ)^(n+1))*S.card≤1 := by
    have h := mul_le_mul_of_nonneg_left (packing_card_full hS (D_positive_of_hull_interior hfull)) (by positivity : 0≤(1/2:ℝ)^(n+1))
    rw [←mul_pow,show (1/2:ℝ)*2=1 by norm_num,one_pow] at h
    exact h
  have hm1 : matchingMass E≤1 := (matching_mass_le_rho hE).trans hρ1
  let c := (R+h)/(R+s)
  let θ := Real.arccos c
  have hc0 : 0<c := div_pos (by linarith) (by linarith)
  have hc1 : c≤1 := (div_le_one (by linarith)).mpr (by linarith)
  have hθ1 : θ<Real.pi/2 := Real.arccos_lt_pi_div_two.mpr hc0
  have hangle (e : Edge n) (he : e∈E) : InnerProductGeometry.angle a (edgeVec W e)≤θ := by
    have harrow := (Finset.mem_filter.mp he).1
    have hheight := (Finset.mem_filter.mp he).2
    have hEnd := hE.1 e he
    have hunit := heatEdgeUnit_norm W hEnd.2.2
    have hc := exterior_cone hR hunit hball (fun z hz=>heatEdgeUnit_support W hlam hS hEnd.1 hEnd.2.1 hEnd.2.2 z hz) hheight
    have hdot : c≤⟪a,heatEdgeUnit W e⟫_ℝ := (div_le_iff₀ (by linarith : 0<R+s)).mpr (by linarith [hc.le])
    rw [←heatEdgeUnit_angle_eq W hEnd.2.2,InnerProductGeometry.angle,ha,hunit,mul_one,div_one]
    exact Real.arccos_le_arccos hdot
  have hβ := matching_aperture_threshold W hn hS hfull hW hρ hE hf' ha hθ1 hangle
  have hβ' := (apertureBeta_mono hf hmass.le hm1).trans hβ
  change apertureBeta f≤(Real.cos (Real.arccos c))⁻¹-1 at hβ'
  rw [Real.cos_arccos (by linarith) hc1] at hβ'
  have he : c⁻¹-1=(s-h)/(R+h) := by dsimp [c];field_simp [show R+h≠0 by linarith,show R+s≠0 by linarith] <;> ring
  rw [he] at hβ'
  have hh' := (le_div_iff₀ (by linarith : 0<R+h)).mp hβ'
  have hnon := mul_nonneg (apertureBeta_nonneg f) hh.le
  nlinarith

end AcuteSets
