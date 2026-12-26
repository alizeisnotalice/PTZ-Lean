import AcuteSets.BetaMonotone

noncomputable section
namespace AcuteSets
open Set MeasureTheory
open scoped InnerProductSpace
variable {n : ℕ} {S : Finset (Point (n+1))}

/-- Exact scalar implication of the two actual cone inequalities; both
branches of the original aperture cutoff are retained. -/
theorem apertureBeta_from_cone {f ρ θ : ℝ} (hf : 1/2≤f) (hf1 : f≤1)
    (hρ : (1999/2000:ℝ)≤ρ) (hθ : 0≤θ) (hθ1 : θ<Real.pi/2)
    (hL : L1 f≤Real.sqrt 6*(2-ρ+f)*Real.tan θ)
    (hL2 : θ≤Real.pi/4→L2 f≤8*(4/ρ-ρ)*Real.sin θ^2) :
    apertureBeta f≤(Real.cos θ)⁻¹-1 := by
  have hc : 0<Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hθ1⟩
  have ht : 0≤Real.tan θ := Real.tan_nonneg_of_nonneg_of_le_pi_div_two hθ hθ1.le
  have hsize : 2-ρ+f≤1+f+1/2000 := by linarith
  have hL' := hL.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize (Real.sqrt_nonneg _)) ht)
  have hsq := pow_le_pow_left₀ (L1_nonneg hf) hL' 2
  have hz : betaZ f≤Real.tan θ^2 := by
    unfold betaZ
    apply (div_le_iff₀ (by positivity : 0<6*(1+f+1/2000)^2)).mpr
    rw [mul_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤6)] at hsq
    nlinarith
  have hsec : Real.sqrt (1+Real.tan θ^2)=(Real.cos θ)⁻¹ := by
    have he : 1+Real.tan θ^2=((Real.cos θ)⁻¹)^2 := by
      rw [Real.tan_eq_sin_div_cos]
      field_simp [hc.ne']
    rw [he,Real.sqrt_sq_eq_abs,abs_of_nonneg (inv_nonneg.mpr hc.le)]
  have hfirst : 2*betaZ f/(4+betaZ f)≤(Real.cos θ)⁻¹-1 := by
    refine (sqrt_excess_minorant (betaZ_nonneg f)).trans ?_
    rw [←hsec]
    exact sub_le_sub_right (Real.sqrt_le_sqrt (add_le_add_left hz 1)) 1
  have hv : 0≤betaV f := betaV_nonneg f
  have hsecond : betaV f/2+3*(betaV f)^2/8≤(Real.cos θ)⁻¹-1 := by
    by_cases hθ2 : θ≤Real.pi/4
    · have hd := variance_denominator hρ
      have hsmall : max (L2 f) 0≤(2403/100:ℝ)*Real.sin θ^2 := max_le
        ((hL2 hθ2).trans (mul_le_mul_of_nonneg_right hd.le (sq_nonneg _))) (by positivity)
      have hv1 : betaV f≤Real.sin θ^2 := (div_le_iff₀ (by norm_num)).mpr (by nlinarith [hsmall])
      have htrig := Real.sin_sq_add_cos_sq θ
      have hs1 : Real.sin θ^2<1 := by nlinarith [sq_pos_of_pos hc]
      have hminor := reciprocal_sqrt_minorant hv (hv1.trans_lt hs1)
      have he : Real.cos θ≤Real.sqrt (1-betaV f) := by
        apply (sq_le_sq₀ hc.le (Real.sqrt_nonneg _)).mp
        rw [Real.sq_sqrt (by linarith [hv1.trans_lt hs1])]
        linarith
      have hInv : (Real.sqrt (1-betaV f))⁻¹≤(Real.cos θ)⁻¹ := inv_le_inv₀ (Real.sqrt_pos.2 (by linarith [hv1.trans_lt hs1])) hc |>.mpr he
      linarith
    · have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity : 0≤Real.pi/4) (by linarith [Real.pi_pos]) (le_of_not_ge hθ2)
      rw [Real.cos_pi_div_four] at hcos
      have hroot : Real.sqrt 2≤3/2 := (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp (by rw [Real.sq_sqrt (by norm_num)];norm_num)
      have hc3 : Real.cos θ≤3/4 := by linarith
      have hInv : (4/3:ℝ)≤(Real.cos θ)⁻¹ := by
        rw [←one_div]
        apply (le_div_iff₀ hc).mpr
        linarith
      have hvsmall : betaV f≤1/8 := (betaV_upper hf hf1).trans (by norm_num)
      have hsq := pow_le_pow_left₀ hv hvsmall 2
      linarith
  exact max_le hfirst hsecond

/-- Real original acute matching cardinality lies below the total
packing mass, itself at most one. -/
theorem matching_mass_le_rho {E : Finset (Edge n)} (hE : IsDirectedMatching S E) :
    ((1/2:ℝ)^(n+1))*(2*E.card)≤((1/2:ℝ)^(n+1))*S.card := by
  have hc := Finset.card_le_card (matchingEndpoints_subset hE)
  rw [matchingEndpoints_card hE] at hc
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast hc

/-- Actual aperture threshold under the exact density assumption,
for every genuine finite directed matching, not a supplied cone
condition divorced from the geometry. -/
theorem matching_aperture_threshold (W : Point (n+1) ≃L[ℝ] Point (n+1)) (hn : 1≤n)
    (hS : IsAcute (S:Set (Point (n+1)))) (hfull : (interior (hull S)).Nonempty)
    (hW : ∀ v : Point (n+1),directionalMoment (W '' differenceBody S) v=‖v‖^2)
    (hρ : (1999/2000:ℝ)≤((1/2:ℝ)^(n+1))*S.card)
    {E : Finset (Edge n)} (hE : IsDirectedMatching S E)
    (hf : 1/2<((1/2:ℝ)^(n+1))*(2*E.card)) {a : Point (n+1)} (ha : ‖a‖=1)
    {θ : ℝ} (hθ1 : θ<Real.pi/2)
    (hangle : ∀ e∈E,InnerProductGeometry.angle a (edgeVec W e)≤θ) :
    apertureBeta (((1/2:ℝ)^(n+1))*(2*E.card))≤(Real.cos θ)⁻¹-1 := by
  let ρ := ((1/2:ℝ)^(n+1))*S.card
  let f := ((1/2:ℝ)^(n+1))*(2*E.card)
  have hrho1 : ρ≤1 := by
    have h := packing_card_full hS (D_positive_of_hull_interior hfull)
    unfold ρ
    have hh := mul_le_mul_of_nonneg_left h (by positivity : 0≤(1/2:ℝ)^(n+1))
    rw [←mul_pow,show (1/2:ℝ)*2=1 by norm_num,one_pow] at hh
    exact hh
  have hf1 := (matching_mass_le_rho hE).trans hrho1
  obtain ⟨i,j,hi,hj,hij⟩ := matchingMass_two_edges hn hf
  have hθ := (InnerProductGeometry.angle_nonneg a (edgeVec W i)).trans (hangle i hi)
  obtain ⟨hL,hL2⟩ := matching_cone_literal W hn hS hfull hW hE hf ha hθ1 hangle
  exact apertureBeta_from_cone hf.le hf1 hρ hθ hθ1 hL hL2

end AcuteSets
