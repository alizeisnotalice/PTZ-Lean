import AcuteSets.ActualSlices
import AcuteSets.WhiteningTransport
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
namespace AcuteSets
open Set MeasureTheory
open scoped InnerProductSpace Pointwise ENNReal
variable {n : ℕ}

def normalizedPi (C : Set (R193.Actual.RealCoords (n+1))) : Measure (R193.Actual.RealCoords (n+1)) :=
  (volume C)⁻¹ • volume.restrict C

def sectionDensityENN (C : Set (R193.Actual.RealCoords (n+1))) (t : ℝ) : ℝ≥0∞ :=
  (volume C)⁻¹ * volume (sectionAt C t)

def sectionDensity (C : Set (R193.Actual.RealCoords (n+1))) (t : ℝ) : ℝ :=
  (volume.real C)⁻¹ * volume.real (sectionAt C t)

theorem sectionVolume_measurable {C : Set (R193.Actual.RealCoords (n+1))} (hC : MeasurableSet C) :
    Measurable (fun t : ℝ=>volume (sectionAt C t)) := by
  exact measurable_measure_prodMk_left (ν:=volume)
    ((cons_preserving (n:=n)).measurable hC)

theorem sectionDensityENN_measurable {C : Set (R193.Actual.RealCoords (n+1))} (hC : MeasurableSet C) :
    Measurable (sectionDensityENN C) := measurable_const.mul (sectionVolume_measurable hC)

theorem sectionDensityENN_toReal (C : Set (R193.Actual.RealCoords (n+1))) (t : ℝ) :
    (sectionDensityENN C t).toReal=sectionDensity C t := by
  rw [sectionDensityENN,sectionDensity,ENNReal.toReal_mul,ENNReal.toReal_inv]; rfl

theorem sectionDensityENN_lt_top {C : Set (R193.Actual.RealCoords (n+1))} (hC : IsCompact C)
    (hpos : 0<volume.real C) (t : ℝ) : sectionDensityENN C t<∞ := by
  have hz : (volume C)≠0 := (ENNReal.toReal_pos_iff.mp hpos).1.ne'
  exact ENNReal.mul_lt_top (ENNReal.inv_ne_top.mpr hz).lt_top (sectionAt_compact hC t).measure_lt_top

/-- A true first-coordinate marginal of normalized volume equals the
actual section-density measure on the real line. -/
theorem normalizedPi_first_law {C : Set (R193.Actual.RealCoords (n+1))} (hC : MeasurableSet C) :
    Measure.map (fun x => x 0) (normalizedPi C)=volume.withDensity (sectionDensityENN C) := by
  ext A hA
  rw [Measure.map_apply (measurable_pi_apply 0) hA,normalizedPi,Measure.smul_apply,smul_eq_mul,
    Measure.restrict_apply ((measurable_pi_apply 0) hA),withDensity_apply _ hA]
  rw [inter_comm]
  change (volume C)⁻¹*volume (C∩{x | x 0∈A}) = _
  rw [sectionAt_height_mass hC hA]
  unfold sectionDensityENN
  rw [lintegral_const_mul _ (sectionVolume_measurable hC)]

theorem projection_integral_density {C : Set (R193.Actual.RealCoords (n+1))} (hC : IsCompact C)
    (hpos : 0<volume.real C) (f : ℝ→ℝ) (hf : StronglyMeasurable f) :
    ∫ x, f (x 0) ∂normalizedPi C = ∫ t, sectionDensity C t*f t := by
  rw [←integral_map_of_stronglyMeasurable (measurable_pi_apply 0) hf, normalizedPi_first_law hC.measurableSet,
    integral_withDensity_eq_integral_toReal_smul (sectionDensityENN_measurable hC.measurableSet)
      (ae_of_all _ (sectionDensityENN_lt_top hC hpos))]
  simp_rw [sectionDensityENN_toReal,smul_eq_mul]

/-- Direct measure preservation of normalized Lebesgue under the
actual orthonormal-basis coordinates, even though the target uses the
ordinary finite-product norm rather than Euclidean norm. -/
theorem basisCoords_map_normalized (B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1)))
    {C : Set (Point (n+1))} (hC : MeasurableSet C) :
    Measure.map (basisCoords B) (normalizedBody C)=normalizedPi (basisCoords B '' C) := by
  let W := basisCoords B
  have hm := W.toHomeomorph.measurableEmbedding
  have hWC : MeasurableSet (W '' C) := hm.measurableSet_image.mpr hC
  have hpres := basisCoords_preserving B
  have he : W ⁻¹' (W '' C)=C := preimage_image_eq _ W.injective
  have hvol : volume (W '' C)=volume C := by
    rw [←hpres.measure_preimage hWC.nullMeasurableSet,he]
  ext A hA
  rw [Measure.map_apply W.continuous.measurable hA,normalizedBody,normalizedPi,
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (W.continuous.measurable hA),
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply hA,hvol]
  congr 1
  rw [←hpres.measure_preimage (hA.inter hWC).nullMeasurableSet,preimage_inter,he]

/-- Actual marginal distribution in every unit direction, with a literal
section-density function, not an assumed one-dimensional law. -/
theorem directional_marginal_law {a : Point (n+1)} (ha : ‖a‖=1)
    {C : Set (Point (n+1))} (hC : MeasurableSet C) :
    ∃ B : OrthonormalBasis (Fin (n+1)) ℝ (Point (n+1)), B 0=a ∧
      Measure.map (fun x => ⟪a,x⟫_ℝ) (normalizedBody C)=
        volume.withDensity (sectionDensityENN (basisCoords B '' C)) := by
  obtain ⟨B,hB⟩ := exists_directional_basis ha
  refine ⟨B,hB,?_⟩
  have hBmap := basisCoords_map_normalized B hC
  have hBset : MeasurableSet (basisCoords B '' C) :=
    (basisCoords B).toHomeomorph.measurableEmbedding.measurableSet_image.mpr hC
  rw [←normalizedPi_first_law hBset,←hBmap,
    Measure.map_map (measurable_pi_apply 0) (basisCoords B).continuous.measurable]
  congr 1
  funext x
  change ⟪a,x⟫_ℝ=basisCoords B x 0
  rw [basisCoords_first,hB]

/-- Symmetry of the true section sets and actual Euclidean product volume. -/
theorem symmetric_section {C : Set (R193.Actual.RealCoords (n+1))} (hC : -C=C) (t : ℝ) :
    sectionAt C (-t)= -sectionAt C t := by
  ext z
  change Fin.cons (-t) z ∈ C ↔ _
  have he : -(Fin.cons (-t) z : R193.Actual.RealCoords (n+1))=Fin.cons t (-z) := by
    ext i; refine Fin.cases ?_ (fun j=>?_) i <;> simp
  constructor
  · intro hz
    have hneg : -(Fin.cons (-t) z : R193.Actual.RealCoords (n+1))∈C := by
      rw [←hC]; simpa using hz
    rw [he] at hneg
    have hh : -z∈sectionAt C t := hneg
    simpa using hh
  · intro hz
    have hh : -z∈sectionAt C t := by simpa using hz
    have hn : Fin.cons t (-z)∈C := hh
    rw [←he] at hn
    rw [←hC] at hn
    simpa using hn

theorem sectionVolume_reflect (C : Set (R193.Actual.RealCoords n)) : volume (-C)=volume C := by
  have he : -C=(-1:ℝ) • C := by ext x; simp
  rw [he,Measure.addHaar_smul,abs_pow,abs_neg,abs_one,one_pow,ENNReal.ofReal_one,one_mul]

theorem sectionDensity_even {C : Set (R193.Actual.RealCoords (n+1))} (hC : -C=C) (t : ℝ) :
    sectionDensity C (-t)=sectionDensity C t := by
  rw [sectionDensity,sectionDensity,symmetric_section hC]
  simp only [measureReal_def,sectionVolume_reflect]

/-- Log-concavity of the true real normalized height density, expressed
in multiplicative form for all nonnegative density values. -/
theorem sectionDensity_logconcave {C : Set (R193.Actual.RealCoords (n+1))} (hC : IsCompact C)
    (hconv : Convex ℝ C) (s t a b : ℝ) (ha : 0<a) (hb : 0<b) (hab : a+b=1) :
    (sectionDensity C s)^a*(sectionDensity C t)^b≤sectionDensity C (a*s+b*t) := by
  have H := R193.Actual.actual_BM_mul_real (sectionAt_compact hC s) (sectionAt_compact hC t)
    (sectionAt_compact hC _) ha hb hab (sectionAt_mix hconv s t a b ha.le hb.le hab)
  unfold sectionDensity
  rw [Real.mul_rpow (inv_nonneg.mpr measureReal_nonneg) measureReal_nonneg,
    Real.mul_rpow (inv_nonneg.mpr measureReal_nonneg) measureReal_nonneg]
  rw [mul_mul_mul_comm,←Real.rpow_add_of_nonneg (inv_nonneg.mpr measureReal_nonneg) ha.le hb.le,
    hab,Real.rpow_one]
  exact mul_le_mul_of_nonneg_left H (inv_nonneg.mpr measureReal_nonneg)

end AcuteSets
