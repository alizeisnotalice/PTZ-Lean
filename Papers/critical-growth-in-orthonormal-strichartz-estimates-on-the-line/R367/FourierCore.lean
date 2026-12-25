import Mathlib
namespace R367F
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform Classical RealInnerProductSpace SchwartzMap
noncomputable section
set_option maxHeartbeats 2000000
abbrev RealInput := ℝ → ℂ

/-- Actual Fourier bilinear duality, directly via Mathlib's Fubini theorem. -/
lemma actual_fourier_bilinear {f g : RealInput} (hf : Integrable f) (hg : Integrable g) :
    (∫ ξ, 𝓕 f ξ * g ξ) = ∫ x, f x * 𝓕 g x := by
  have he : (innerₗ (ℝ)).flip = innerₗ (ℝ) := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact real_inner_comm x y
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ (ℝ)) Real.continuous_fourierChar continuous_inner hf hg
  simpa [Real.fourierIntegral,he,smul_eq_mul] using h

lemma actual_fourier_conj_inverse (g : RealInput) (x : ℝ) :
    𝓕 (fun ξ => star (g ξ)) x = star (𝓕⁻ g x) := by
  rw [Real.fourierIntegral_eq', Real.fourierIntegralInv_eq']
  change (∫ ξ, Complex.exp (↑(-2 * Real.pi * ⟪ξ,x⟫) * Complex.I) • star (g ξ)) =
    (starRingEnd ℂ) (∫ ξ, Complex.exp (↑(2 * Real.pi * ⟪ξ,x⟫) * Complex.I) • g ξ)
  rw [← integral_conj]
  congr 1
  funext ξ
  simp [smul_eq_mul, ← Complex.exp_conj, Complex.conj_I, map_ofNat]

/-- Parseval on the true Schwartz core, proved from actual Fubini and inversion. -/
theorem actual_schwartz_parseval (f : 𝓢(ℝ, ℂ)) :
    (∫ ξ, 𝓕 (⇑f) ξ * star (𝓕 (⇑f) ξ)) =
      ∫ x, f x * star (f x) := by
  let F : 𝓢(ℝ, ℂ) := SchwartzMap.fourierTransformCLM ℂ f
  have hF : Integrable (𝓕 (⇑f)) := F.integrable
  have hc : Integrable (fun x => star (𝓕 (⇑f) x)) :=
    (hF.norm).mono' (by exact (F.continuous.star).aestronglyMeasurable) (by filter_upwards; simp)
  rw [actual_fourier_bilinear f.integrable hc]
  congr 1
  funext x
  rw [actual_fourier_conj_inverse, Continuous.fourier_inversion f.continuous f.integrable hF]

/-- The actual squared norm of Schwartz functions is integrable. -/
lemma actual_schwartz_norm_sq_integrable (f : 𝓢(ℝ, ℂ)) :
    Integrable (fun x => ‖f x‖^2) := by
  have hbd := SchwartzMap.norm_le_seminorm ℝ f
  apply (f.integrable.norm.const_mul ((SchwartzMap.seminorm ℝ 0 0) f)).mono'
    ((f.continuous.norm.pow 2).aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_two]
  exact mul_le_mul_of_nonneg_right (hbd x) (norm_nonneg _)

/-- Actual Euclidean L² squared energy preservation on every Schwartz input.
This is not merely a stipulated unitary transform. -/
theorem actual_schwartz_energy (f : 𝓢(ℝ, ℂ)) :
    (∫⁻ ξ, ‖𝓕 (⇑f) ξ‖ₑ ^ 2) = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  let F : 𝓢(ℝ, ℂ) := SchwartzMap.fourierTransformCLM ℂ f
  have h1 := actual_schwartz_parseval f
  simp_rw [show ∀ z : ℂ, z * star z = ((‖z‖^2:ℝ):ℂ) by
    intro z; rw [Complex.ofReal_pow]; exact Complex.mul_conj' z] at h1
  have hr := congrArg Complex.re h1
  simp_rw [integral_complex_ofReal, Complex.ofReal_re] at hr
  have hE (g : 𝓢(ℝ, ℂ)) : (∫⁻ x, ‖g x‖ₑ ^ 2) =
      ENNReal.ofReal (∫ x, ‖g x‖^2) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg ‖g x‖)
      (actual_schwartz_norm_sq_integrable g).aestronglyMeasurable]
    have heq : (∫⁻ x, ENNReal.ofReal (‖g x‖^2)) = ∫⁻ x, ‖g x‖ₑ ^ 2 := by
      apply lintegral_congr
      intro x
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [heq, ENNReal.ofReal_toReal]
    have hn := (hasFiniteIntegral_iff_enorm.mp (actual_schwartz_norm_sq_integrable g).2).ne
    have heq2 : (∫⁻ x, ‖(‖g x‖^2:ℝ)‖ₑ) = ∫⁻ x, ‖g x‖ₑ ^ 2 := by
      apply lintegral_congr
      intro x
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rwa [heq2] at hn
  change (∫⁻ x, ‖F x‖ₑ ^ 2) = _
  change (∫ x, ‖F x‖^2) = _ at hr
  rw [hE F,hE f,hr]


/-- Smooth compactly supported functions, genuinely embedded in Schwartz space. -/
def actualSchwartzOfCompact (f : RealInput)
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hcs : HasCompactSupport f) : 𝓢(ℝ, ℂ) where
  toFun := f
  smooth' := hf
  decay' k j := by
    let g : ℝ → ℝ := fun x => ‖x‖^k * ‖iteratedFDeriv ℝ j f x‖
    have hg : Continuous g :=
      (continuous_norm.pow k).mul ((hf.continuous_iteratedFDeriv (m := j) (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))).norm)
    have hcs' : HasCompactSupport (iteratedFDeriv ℝ j f) := hcs.iteratedFDeriv j
    obtain ⟨C,hC⟩ := hcs'.isCompact.bddAbove_image hg.continuousOn
    refine ⟨max C 0,fun x => ?_⟩
    by_cases hx : x ∈ tsupport (iteratedFDeriv ℝ j f)
    · exact (hC ⟨x,hx,rfl⟩).trans (le_max_left _ _)
    · have hzero : iteratedFDeriv ℝ j f x = 0 :=
        Function.notMem_support.mp (fun hh => hx (subset_tsupport _ hh))
      simp [hzero]

abbrev RealL2 := Lp ℂ 2 (volume : Measure ℝ)

/-- True Schwartz approximation in L²: compact-support regularity followed by
smooth uniform approximation and a compactly supported cutoff. -/
theorem actualSchwartz_dense :
    DenseRange (fun f : 𝓢(ℝ, ℂ) => f.toLp 2 volume) := by
  rw [Metric.denseRange_iff]
  intro X ε hε
  have hε4 : 0 < ε/4 := by positivity
  obtain ⟨g,hgcs,hgdist,hgcont,hgmem⟩ := (Lp.memLp X).exists_hasCompactSupport_eLpNorm_sub_le
    (by norm_num : (2:ℝ≥0∞) ≠ ⊤)
    (ENNReal.ofReal_ne_zero_iff.mpr hε4)
  obtain ⟨R,hR⟩ := hgcs.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R' := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hRsub : tsupport g ⊆ Metric.closedBall (0 : ℝ) R' :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let φ : ContDiffBump (0 : ℝ) := ⟨R',R'+1,hR',by linarith⟩
  let K := Metric.closedBall (0 : ℝ) (R'+1)
  let C : ℝ≥0∞ := (volume K) ^ (1/2:ℝ)
  have hC : C ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ((isCompact_closedBall (0 : ℝ) (R'+1)).measure_ne_top)
  let η := ε/(4*(1+C.toReal))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨h,hhsmooth,hhnear⟩ := (hgcs.uniformContinuous_of_continuous hgcont).exists_contDiff_dist_le hη
  let h' : RealInput := fun x => φ x • h x
  have hh'smooth : ContDiff ℝ (↑(⊤ : ℕ∞)) h' := φ.contDiff.smul hhsmooth
  have hh'cs : HasCompactSupport h' := φ.hasCompactSupport.smul_right
  let S := actualSchwartzOfCompact h' hh'smooth hh'cs
  have hS : (⇑S : RealInput) = h' := rfl
  have hbound : ∀ x, ‖h' x-g x‖ ≤ ‖K.indicator (fun _ => η) x‖ := by
    intro x
    have hfix : φ x • g x = g x := by
      by_cases hx : x ∈ Metric.closedBall (0:ℝ) R'
      · rw [φ.one_of_mem_closedBall hx,one_smul]
      · have hz : g x = 0 := Function.notMem_support.mp (fun hh => hx (hRsub (subset_tsupport _ hh)))
        simp [hz]
    have hhform : h' x-g x = φ x • (h x-g x) := by
      rw [smul_sub,hfix]
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx,Real.norm_eq_abs,abs_of_pos hη,hhform,norm_smul,
        Real.norm_eq_abs,abs_of_nonneg φ.nonneg]
      have hdiff : ‖h x-g x‖ ≤ η := by
        rw [← dist_eq_norm]
        exact (hhnear x).le
      exact (mul_le_mul_of_nonneg_right φ.le_one (norm_nonneg _)).trans (by simpa using hdiff)
    · have hx' : R'+1 ≤ dist x 0 := by
        exact le_of_lt (lt_of_not_ge (fun h => hx h))
      have hφ : φ x = 0 := φ.zero_of_le_dist hx'
      rw [Set.indicator_of_notMem hx,hhform,hφ,zero_smul,norm_zero,norm_zero]
  have hclose : eLpNorm (h' - g) 2 volume ≤ ENNReal.ofReal (ε/4) := by
    calc eLpNorm (h'-g) 2 volume ≤ eLpNorm (K.indicator (fun _ => η)) 2 volume :=
        eLpNorm_mono hbound
      _ = ENNReal.ofReal η * C := by
        rw [eLpNorm_indicator_const measurableSet_closedBall (by norm_num) (by norm_num)]
        simp [C,K,← ofReal_norm,Real.norm_eq_abs,abs_of_pos hη]
      _ ≤ ENNReal.ofReal (ε/4) := by
        rw [← ENNReal.ofReal_toReal hC, ← ENNReal.ofReal_mul hη.le]
        apply ENNReal.ofReal_le_ofReal
        dsimp [η]
        have hden : 0 < 4*(1+C.toReal) := by positivity
        rw [div_mul_eq_mul_div, div_le_iff₀ hden]
        nlinarith [ENNReal.toReal_nonneg (a := C)]
  have hgLp : edist X (hgmem.toLp g) ≤ ENNReal.ofReal (ε/4) := by
    rw [← Lp.toLp_coeFn X (Lp.memLp X), Lp.edist_toLp_toLp]
    exact hgdist
  have hSLp : edist (S.toLp 2 volume) (hgmem.toLp g) ≤ ENNReal.ofReal (ε/4) := by
    rw [SchwartzMap.toLp, Lp.edist_toLp_toLp,hS]
    exact hclose
  refine ⟨S,?_⟩
  have hlt : edist X (S.toLp 2 volume) < ENNReal.ofReal ε := calc
    edist X (S.toLp 2 volume) ≤ edist X (hgmem.toLp g) + edist (hgmem.toLp g) (S.toLp 2 volume) :=
      edist_triangle _ _ _
    _ ≤ ENNReal.ofReal (ε/4)+ENNReal.ofReal (ε/4) := add_le_add hgLp (by simpa [edist_comm] using hSLp)
    _ < ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add hε4.le hε4.le, ENNReal.ofReal_lt_ofReal_iff hε]
      linarith
  rw [edist_dist, ENNReal.ofReal_lt_ofReal_iff hε] at hlt
  exact hlt


/-- The actual Schwartz L² embedding and its range. -/
def schwartzEmbed : 𝓢(ℝ, ℂ) →L[ℂ] RealL2 :=
  SchwartzMap.toLpCLM ℂ ℂ 2 volume

def schwartzRange : Submodule ℂ (RealL2) := LinearMap.range (schwartzEmbed).toLinearMap

def schwartzCoreEquiv : 𝓢(ℝ, ℂ) ≃ₗ[ℂ] schwartzRange :=
  LinearEquiv.ofInjective (schwartzEmbed).toLinearMap (SchwartzMap.injective_toLp 2 volume)

lemma actual_schwartz_fourier_norm (f : 𝓢(ℝ, ℂ)) :
    ‖schwartzEmbed (SchwartzMap.fourierTransformCLM ℂ f)‖ = ‖schwartzEmbed f‖ := by
  change ‖(SchwartzMap.fourierTransformCLM ℂ f).toLp 2 volume‖ = ‖f.toLp 2 volume‖
  rw [SchwartzMap.norm_toLp,SchwartzMap.norm_toLp]
  simp only [eLpNorm_eq_eLpNorm' (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num : (2:ℝ≥0∞) ≠ ⊤),
    ENNReal.toReal_ofNat, eLpNorm']
  simpa only [← ENNReal.rpow_natCast _ (2:ℕ), Nat.cast_ofNat] using congrArg (fun e : ℝ≥0∞ => (e ^ (1/2:ℝ)).toReal) (actual_schwartz_energy f)

def actualCoreFourier : schwartzRange →ₗᵢ[ℂ] RealL2 where
  toLinearMap := (schwartzEmbed).toLinearMap.comp
    ((SchwartzMap.fourierTransformCLM ℂ).toLinearMap.comp (schwartzCoreEquiv).symm.toLinearMap)
  norm_map' x := by
    let f := (schwartzCoreEquiv).symm x
    have hx : schwartzEmbed f = (x : RealL2) := by
      change (schwartzEmbed) ((schwartzCoreEquiv).symm x) = _
      calc schwartzEmbed ((schwartzCoreEquiv).symm x)
          = ↑(schwartzCoreEquiv ((schwartzCoreEquiv).symm x)) := rfl
        _ = _ := by rw [LinearEquiv.apply_symm_apply]
    change ‖schwartzEmbed (SchwartzMap.fourierTransformCLM ℂ f)‖ = ‖x‖
    rw [actual_schwartz_fourier_norm, hx]
    rfl

lemma schwartzRange_dense :
    DenseRange (schwartzRange).subtypeL := by
  have hr : Set.range (schwartzRange).subtypeL = Set.range (schwartzEmbed) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      exact y.property
    · rintro ⟨f,rfl⟩
      exact ⟨⟨schwartzEmbed f,⟨f,rfl⟩⟩,rfl⟩
  change Dense (Set.range (schwartzRange).subtypeL)
  rw [hr]
  exact actualSchwartz_dense

lemma schwartzRange_subtype_isometry :
    Isometry (schwartzRange).subtypeL := fun _ _ => rfl

/-- The L² Fourier map is the genuine completion of the Schwartz Fourier
integral. There is no assumed unitary Fourier transform. -/
def actualFourierL2CLM : RealL2 →L[ℂ] RealL2 :=
  (actualCoreFourier).toContinuousLinearMap.extend (schwartzRange).subtypeL
    (schwartzRange_dense) (schwartzRange_subtype_isometry).isUniformInducing

lemma actualFourierL2CLM_eq_core (x : schwartzRange) :
    actualFourierL2CLM x = actualCoreFourier x :=
  ContinuousLinearMap.extend_eq _ _ _ _ x

def actualFourierL2Iso : RealL2 →ₗᵢ[ℂ] RealL2 where
  toLinearMap := (actualFourierL2CLM).toLinearMap
  norm_map' x := by
    refine (schwartzRange_dense).induction_on x
      (isClosed_eq ((actualFourierL2CLM).continuous.norm) continuous_norm) ?_
    intro s
    change ‖actualFourierL2CLM (s:RealL2)‖ = ‖s‖
    rw [actualFourierL2CLM_eq_core]
    exact (actualCoreFourier).norm_map s

lemma actualFourierL2Iso_eq_schwartz (f : 𝓢(ℝ, ℂ)) :
    actualFourierL2Iso (schwartzEmbed f) =
      schwartzEmbed (SchwartzMap.fourierTransformCLM ℂ f) := by
  let x := (schwartzCoreEquiv) f
  have hx : (x : RealL2) = schwartzEmbed f := rfl
  rw [← hx]
  change actualFourierL2CLM x = _
  rw [actualFourierL2CLM_eq_core]
  change schwartzEmbed (SchwartzMap.fourierTransformCLM ℂ ((schwartzCoreEquiv).symm x)) = _
  rw [LinearEquiv.symm_apply_apply]

lemma actualFourierL2Iso_surjective : Function.Surjective (actualFourierL2Iso) := by
  have hc : IsClosed (Set.range (actualFourierL2Iso)) :=
    (actualFourierL2Iso).isometry.isClosedEmbedding.isClosed_range
  have hsub : Set.range (schwartzEmbed) ⊆ Set.range (actualFourierL2Iso) := by
    rintro _ ⟨f,rfl⟩
    refine ⟨schwartzEmbed ((SchwartzMap.fourierTransformCLE ℂ).symm f),?_⟩
    rw [actualFourierL2Iso_eq_schwartz]
    congr 1
    exact (SchwartzMap.fourierTransformCLE ℂ).apply_symm_apply f
  have hd : DenseRange (schwartzEmbed) := actualSchwartz_dense
  have hclosure := closure_mono hsub
  rw [hd.closure_range, hc.closure_eq] at hclosure
  intro x
  exact hclosure (Set.mem_univ x)

/-- Full L² unitary Fourier transform, with exact Schwartz restriction. -/
def actualFourierL2 : RealL2 ≃ₗᵢ[ℂ] RealL2 :=
  LinearIsometryEquiv.ofSurjective (actualFourierL2Iso) (actualFourierL2Iso_surjective)

theorem actualFourierL2_on_schwartz (f : 𝓢(ℝ, ℂ)) :
    actualFourierL2 (schwartzEmbed f) = schwartzEmbed (SchwartzMap.fourierTransformCLM ℂ f) :=
  actualFourierL2Iso_eq_schwartz f



end
end R367F
