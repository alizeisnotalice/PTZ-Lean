import AcuteSets.MarginalLower

noncomputable section
namespace AcuteSets
open Set MeasureTheory Real
open scoped InnerProductSpace Pointwise ENNReal
variable {n : ℕ}

/-- The true compact-body marginal has an integrable second moment in
real density notation, by actual measure transport and with-density. -/
theorem sectionDensity_second_integrable {C : Set (R193.Actual.RealCoords (n+1))}
    (hC : IsCompact C) (hpos : 0<volume.real C) :
    Integrable (fun t : ℝ=>t^2*sectionDensity C t) volume := by
  have h0 : IntegrableOn (fun x : R193.Actual.RealCoords (n+1)=>x 0^2) C volume :=
    ((continuous_apply 0).pow 2).continuousOn.integrableOn_compact hC
  have hi : Integrable (fun x : R193.Actual.RealCoords (n+1)=>x 0^2) (normalizedPi C) :=
    h0.smul_measure (ENNReal.inv_ne_top.mpr (ENNReal.toReal_pos_iff.mp hpos).1.ne')
  have hf : StronglyMeasurable (fun t : ℝ=>t^2) := (continuous_id.pow 2).stronglyMeasurable
  have h : Integrable (fun t : ℝ=>t^2) (Measure.map (fun x : R193.Actual.RealCoords (n+1)=>x 0) (normalizedPi C)) :=
    (integrable_map_measure hf.aestronglyMeasurable (measurable_pi_apply 0).aemeasurable).mpr hi
  rw [normalizedPi_first_law hC.measurableSet] at h
  have hh := (integrable_withDensity_iff_integrable_smul' (sectionDensityENN_measurable hC.measurableSet)
    (ae_of_all _ (sectionDensityENN_lt_top hC hpos))).mp h
  simpa only [sectionDensityENN_toReal,smul_eq_mul,mul_comm] using hh

/-- Orthonormal product coordinates transport the actual second moment
along the first basis vector to its real section density. -/
theorem basisCoords_density_second {C : Set (Point (n+1))} (hC : IsCompact C)
    (hpos : 0<volume.real C) (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1))) :
    (∫ t : ℝ, t^2*sectionDensity (basisCoords B '' C) t) = directionalMoment C (B 0) := by
  let D := basisCoords B '' C
  have hD : IsCompact D := hC.image (basisCoords B).continuous
  have hm := basisCoords_preserving B
  have he : (basisCoords B) ⁻¹' D=C := preimage_image_eq _ (basisCoords B).injective
  have hvol : volume D=volume C := by rw [←hm.measure_preimage hD.measurableSet.nullMeasurableSet,he]
  have hDpos : 0<volume.real D := by rw [measureReal_def,hvol,←measureReal_def]; exact hpos
  have hh := projection_integral_density hD hDpos (fun t : ℝ=>t^2) (continuous_id.pow 2).stronglyMeasurable
  have hmap := basisCoords_map_normalized B hC.measurableSet
  change (∫ x, x 0^2 ∂normalizedPi D) = ∫ t : ℝ, sectionDensity D t*t^2 at hh
  rw [←hmap,integral_map_of_stronglyMeasurable (basisCoords B).continuous.measurable
    ((continuous_apply 0).pow 2).stronglyMeasurable] at hh
  simp_rw [basisCoords_first,normalizedBody_secondMoment] at hh
  simpa [D,mul_comm] using hh.symm

/-- Exact tangent-line minorant in the published first-moment proof.
The 0≤z≤2/5 condition ensures the affine bound is nonpositive beyond
|x|=1; inside use the proven scalar exponential lower envelope. -/
theorem marginal_tangent {g : ℝ→ℝ} (hg : ∀ t, 0≤g t) (heven : ∀ t, g (-t)=g t)
    (hlower : ∀ u, 0≤u → u≤1 → g 0*Real.exp (-(Real.sqrt 2)*u)≤g u)
    {z : ℝ} (hz : 0≤z) (hz1 : z≤2/5) :
    ∀ x, g 0*Real.exp (-z)*(1+z-Real.sqrt 2*|x|)≤g x := by
  intro x
  by_cases hx : |x|≤1
  · have hh := hlower |x| (abs_nonneg x) hx
    have hge : 1+z-Real.sqrt 2*|x|≤Real.exp (z-Real.sqrt 2*|x|) := by
      linarith [Real.add_one_le_exp (z-Real.sqrt 2*|x|)]
    have hmul := mul_le_mul_of_nonneg_left hge (mul_nonneg (hg 0) (Real.exp_nonneg (-z)))
    have hp : g 0*Real.exp (-z)*Real.exp (z-Real.sqrt 2*|x|)=g 0*Real.exp (-(Real.sqrt 2)*|x|) := by
      rw [mul_assoc,←Real.exp_add,show -z+(z-Real.sqrt 2*|x|)=-(Real.sqrt 2)*|x| by ring]
    rw [hp] at hmul
    apply hmul.trans (hh.trans_eq _)
    rcases le_or_gt 0 x with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h,heven]
  · have hx1 : 1 < |x| := lt_of_not_ge hx
    have hsq : (7/5:ℝ)^2 < (Real.sqrt 2)^2 := by rw [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]; norm_num
    have hrt : (7/5:ℝ)<Real.sqrt 2 := (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp hsq
    have hm := mul_nonneg (hg 0) (Real.exp_nonneg (-z))
    have hneg : 1+z-Real.sqrt 2*|x|≤0 := by nlinarith [mul_pos (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)) (sub_pos.mpr hx1)]
    exact (mul_nonpos_of_nonneg_of_nonpos hm hneg).trans (hg x)

/-- The actual normalized marginal of a symmetric compact convex body
with the manuscript's established covariance identity has every tangent
minorant required for the arbitrary-subset first-moment estimate. -/
theorem actual_direction_tangents {C : Set (Point (n+1))} (hC : IsCompact C)
    (hconv : Convex ℝ C) (hpos : 0<volume.real C) (hsym : -C=C)
    (hvariance : ∀ v : Point (n+1), directionalMoment C v=‖v‖^2)
    {a : Point (n+1)} (ha : ‖a‖=1) :
    ∃ B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1)), B 0=a ∧
      0<sectionDensity (basisCoords B '' C) 0 ∧
      ∀ z, 0≤z → z≤2/5 → ∀ x,
        sectionDensity (basisCoords B '' C) 0*Real.exp (-z)*(1+z-Real.sqrt 2*|x|)≤
          sectionDensity (basisCoords B '' C) x := by
  obtain ⟨B,hB⟩ := exists_directional_basis ha
  let D := basisCoords B '' C
  have hD : IsCompact D := hC.image (basisCoords B).continuous
  have hDv : Convex ℝ D := hconv.linear_image (basisCoords B).toLinearMap
  have hDsym : -D=D := by
    ext x; constructor
    · intro hx
      have hnx : -x∈D := by simpa using hx
      obtain ⟨y,hy,he⟩ := hnx
      have hny : -y∈C := by rw [←hsym]; simpa using hy
      exact ⟨-y,hny,by rw [map_neg,he,neg_neg]⟩
    · rintro ⟨y,hy,rfl⟩
      have hny : -y∈C := by rw [←hsym]; simpa using hy
      have hx : -(basisCoords B y)∈D := ⟨-y,hny,map_neg _ _⟩
      simpa using hx
  have hvol : volume D=volume C := by
    rw [←(basisCoords_preserving B).measure_preimage hD.measurableSet.nullMeasurableSet,
      show (basisCoords B) ⁻¹' D=C from preimage_image_eq _ (basisCoords B).injective]
  have hDpos : 0<volume.real D := by rw [measureReal_def,hvol,←measureReal_def]; exact hpos
  have hvar : ∫ t : ℝ, t^2*sectionDensity D t=1 := by
    rw [basisCoords_density_second hC hpos B,hvariance,hB,ha]; norm_num
  have hg := sectionDensity_nonneg D
  have hev := sectionDensity_even hDsym
  have hmono := sectionDensity_antitone hD hDv hDsym
  have hi := sectionDensity_integrable hD hDpos
  have hi2 := sectionDensity_second_integrable hD hDpos
  have hint := sectionDensity_integral_one hD hDpos
  have hG := density_positive_unit_interval hg hev hmono hi hi2 hint hvar le_rfl zero_le_one
  have hlog : LogConcaveDensity (sectionDensity D) := sectionDensity_logconcave hD hDv
  have hlow := marginal_exponential_lower hg hlog hev hmono hi hi2 hint hvar
  exact ⟨B,hB,hG,fun z hz hz1=>marginal_tangent hg hev hlow hz hz1⟩

end AcuteSets
