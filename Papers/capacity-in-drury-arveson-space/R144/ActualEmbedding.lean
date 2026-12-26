import R144.ActualDyadic
import R144.ActualProbabilityEnergy
import Mathlib.MeasureTheory.Measure.RegularityCompacts

/-! Actual Radon-measure embedding theorem for the true Drury Hilbert
space and true probability-energy infimum capacity. -/
namespace R144.Actual
open MeasureTheory Set Complex Filter
open scoped BigOperators InnerProductSpace ComplexConjugate ENNReal Topology
noncomputable section
set_option maxHeartbeats 1500000

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable [MeasurableSpace H] [BorelSpace H] [TopologicalSpace.SeparableSpace H]

lemma hullCapacity_mono {E F : Set (Ball H)} (hEF : E⊆F) :
    hullCapacity E≤hullCapacity F := by
  classical
  by_cases hE : E.Nonempty
  · obtain ⟨p,hp,hmin,hU,hpos,hcap⟩ := exists_hull_projection hE
    obtain ⟨q,hq,hqmin,hqU,hqpos,hqcap⟩ := exists_hull_projection (hE.mono hEF)
    have hpF : p∈closedKernelHull F := closure_mono (convexHull_mono (image_subset _ hEF)) hp
    rw [hcap,hqcap]
    exact inv_anti₀ hqpos (pow_le_pow_left₀ (norm_nonneg _) (hqmin p hpF) 2)
  · rw [hullCapacity,if_neg hE]
    exact hullCapacity_nonneg F

def compactCapacityBound (μ : Measure (Ball H)) (B : ℝ) : Prop :=
  ∀ E : Set (Ball H), IsCompact E → μ E≤ENNReal.ofReal (B*probabilityCapacity E)

def realLevel (f : DruryHilbert H) (j : ℤ) : Set (Ball H) :=
  {x | (2:ℝ)^j≤|(druryEval f x).re|}

lemma realLevel_measurable (f : DruryHilbert H) (j : ℤ) : MeasurableSet (realLevel f j) :=
  measurableSet_le measurable_const (Complex.continuous_re.comp (druryEval_continuous f)).abs.measurable

/-- Radon regularity extends compact testing to all measurable subsets with
the monotone hull-capacity. Completeness and separability of H ensure the
open ball is Polish, so no additional measure assumption. -/
theorem actual_measurable_capacity_bound (μ : Measure (Ball H)) [IsFiniteMeasure μ]
    {B : ℝ} (hB : 0≤B) (h : compactCapacityBound μ B)
    {E : Set (Ball H)} (hE : MeasurableSet E) :
    μ E≤ENNReal.ofReal (B*hullCapacity E) := by
  letI : PolishSpace (Ball H) := (isOpen_lt continuous_norm continuous_const : IsOpen (openUnitBall H)).polishSpace
  letI : μ.InnerRegular := inferInstance
  rw [hE.measure_eq_iSup_isCompact μ]
  refine iSup_le (fun K=>iSup_le (fun hKE=>iSup_le (fun hK=>?_)))
  exact (h K hK).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (by rw [actual_capacity_eq_hull hK]; exact hullCapacity_mono hKE) hB))

/-- Actual finite weighted distribution estimate. -/
lemma actual_level_sum_bound (μ : Measure (Ball H)) [IsFiniteMeasure μ]
    {B : ℝ} (hB : 0≤B) (h : compactCapacityBound μ B)
    (f : DruryHilbert H) (J : Finset ℤ) :
    ∑ j∈J,ENNReal.ofReal ((4:ℝ)^j)*μ (realLevel f j)≤ENNReal.ofReal (B*2881*‖f‖^2) := by
  have hcap := actual_dyadic_capacity J f (realLevel f) (fun _ _ _ hx=>hx)
  calc
    _ ≤ ∑ j∈J,ENNReal.ofReal ((4:ℝ)^j)*ENNReal.ofReal (B*hullCapacity (realLevel f j)) :=
      Finset.sum_le_sum (fun j hj=>mul_le_mul_left' (actual_measurable_capacity_bound μ hB h (realLevel_measurable f j)) _)
    _ = ENNReal.ofReal (B*∑ j∈J,(4:ℝ)^j*hullCapacity (realLevel f j)) := by
      rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg (fun j _=>mul_nonneg hB (mul_nonneg (by positivity) (hullCapacity_nonneg (realLevel f j))))]
      apply Finset.sum_congr rfl
      intro j hj
      rw [←ENNReal.ofReal_mul (by positivity : 0≤(4:ℝ)^j)]
      congr 1
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [mul_le_mul_of_nonneg_left hcap hB])

/-- Dyadic scalar comparison directly in ENNReal. -/
lemma dyadic_ennreal_pointwise (x : ℝ) (hx : 0≤x) :
    ENNReal.ofReal (x^2)≤3*∑' j : ℤ,if (2:ℝ)^j≤x then ENNReal.ofReal ((4:ℝ)^j) else 0 := by
  classical
  let g : ℤ→ℝ := fun j=>if (2:ℝ)^j≤x then (4:ℝ)^j else 0
  have h := sq_le_three_mul_dyadic_sum hx
  have hg : ∀ j,0≤g j := fun j=>by unfold g; split_ifs <;> positivity
  have hle := ENNReal.ofReal_le_ofReal h
  change ENNReal.ofReal (x^2)≤ENNReal.ofReal (3*∑' j,g j) at hle
  rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3),ENNReal.ofReal_ofNat] at hle
  by_cases hsum : Summable g
  · rw [ENNReal.ofReal_tsum_of_nonneg hg hsum] at hle
    simpa [g,apply_ite ENNReal.ofReal] using hle
  · rw [tsum_eq_zero_of_not_summable hsum,ENNReal.ofReal_zero,mul_zero] at hle
    exact hle.trans (zero_le _)

/-- Actual real-evaluation L² embedding from compact probability capacity,
including possibly unbounded functions by the nonnegative integral. -/
theorem actual_real_embedding (μ : Measure (Ball H)) [IsFiniteMeasure μ]
    {B : ℝ} (hB : 0≤B) (h : compactCapacityBound μ B) (f : DruryHilbert H) :
    ∫⁻ x, ENNReal.ofReal ((druryEval f x).re^2) ∂μ≤
      ENNReal.ofReal (8643*B*‖f‖^2) := by
  classical
  let g : ℤ→Ball H→ℝ≥0∞ := fun j x=>
    (realLevel f j).indicator (fun _=>ENNReal.ofReal ((4:ℝ)^j)) x
  have hgM : ∀ j,Measurable (g j) := fun j=>measurable_const.indicator (realLevel_measurable f j)
  have hgInt : ∀ j, (∫⁻ x,g j x ∂μ)=ENNReal.ofReal ((4:ℝ)^j)*μ (realLevel f j) := by
    intro j
    unfold g
    rw [lintegral_indicator (realLevel_measurable f j),lintegral_const,Measure.restrict_apply_univ]
  have hsum : (∑' j : ℤ, ENNReal.ofReal ((4:ℝ)^j)*μ (realLevel f j))≤
      ENNReal.ofReal (B*2881*‖f‖^2) := by
    rw [ENNReal.tsum_eq_iSup_sum]
    exact iSup_le (fun J=>actual_level_sum_bound μ hB h f J)
  calc
    _ ≤ ∫⁻ x,3*(∑' j,g j x) ∂μ := lintegral_mono (fun x=>by
      have hh := dyadic_ennreal_pointwise |(druryEval f x).re| (abs_nonneg _)
      rw [sq_abs] at hh
      simpa [g,realLevel,Set.indicator] using hh)
    _ = 3*(∑' j,∫⁻ x,g j x ∂μ) := by
      rw [lintegral_const_mul'' _ (Measurable.ennreal_tsum hgM).aemeasurable,lintegral_tsum (fun i=>(hgM i).aemeasurable)]
    _ ≤ 3*ENNReal.ofReal (B*2881*‖f‖^2) := by rw [show (∑' j,∫⁻ x,g j x ∂μ)=_ from tsum_congr hgInt]; exact mul_le_mul_left' hsum _
    _ = _ := by rw [←ENNReal.ofReal_ofNat (n:=3),←ENNReal.ofReal_mul (by positivity)]; congr 1; ring

def actualEmbeddingBound (μ : Measure (Ball H)) (C : ℝ) : Prop :=
  ∀ f : DruryHilbert H, (∫⁻ x,ENNReal.ofReal (‖druryEval f x‖^2) ∂μ)≤ENNReal.ofReal (C*‖f‖^2)

/-- Full upper inequality for the actual squared embedding norm bound,
and the exact coefficient 17286, with the genuine probability infimum
capacity rather than any presumed model constant. -/
theorem actual_complex_embedding (μ : Measure (Ball H)) [IsFiniteMeasure μ]
    {B : ℝ} (hB : 0≤B) (h : compactCapacityBound μ B) :
    actualEmbeddingBound μ (17286*B) := by
  intro f
  have h1 := actual_real_embedding μ hB h f
  have h2 := actual_real_embedding μ hB h (Complex.I • f)
  have heval : ∀ x : Ball H,(druryEval (Complex.I • f) x).re=-(druryEval f x).im := by
    intro x
    simp [druryEval,inner_smul_right,Complex.mul_re]
  simp_rw [heval,neg_sq,norm_smul,Complex.norm_I,one_mul] at h2
  have hre : AEMeasurable (fun x : Ball H=>ENNReal.ofReal ((druryEval f x).re^2)) μ :=
    (Complex.continuous_re.comp (druryEval_continuous f)).pow 2 |>.measurable.ennreal_ofReal |>.aemeasurable
  have him : AEMeasurable (fun x : Ball H=>ENNReal.ofReal ((druryEval f x).im^2)) μ :=
    (Complex.continuous_im.comp (druryEval_continuous f)).pow 2 |>.measurable.ennreal_ofReal |>.aemeasurable
  calc
    _ = ∫⁻ x,(ENNReal.ofReal ((druryEval f x).re^2)+ENNReal.ofReal ((druryEval f x).im^2)) ∂μ := by
      apply lintegral_congr
      intro x
      rw [Complex.sq_norm,Complex.normSq_apply,←ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    _ = _ := lintegral_add_left' hre _
    _ ≤ ENNReal.ofReal (8643*B*‖f‖^2)+ENNReal.ofReal (8643*B*‖f‖^2) := add_le_add h1 h2
    _ = _ := by rw [←ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- Exact necessity: any actual embedding bound controls every compact-set
probability capacity with coefficient one. The test function is the actual
normalized Hilbert projection onto the closed kernel hull. -/
theorem actual_capacity_necessary (μ : Measure (Ball H)) {C : ℝ}
    (hC : 0≤C) (h : actualEmbeddingBound μ C) : compactCapacityBound μ C := by
  classical
  intro E hE
  by_cases hne : E.Nonempty
  · obtain ⟨p,hp,hpmin,hpU,he,hcap⟩ := exists_hull_projection hne
    let c : ℝ := (‖p‖^2)⁻¹
    have hc : 0<c := inv_pos.mpr he
    let f := (c:ℂ) • p
    have hf : ‖f‖^2=c := by
      unfold f
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hc.le,mul_pow]
      dsimp only [c]
      field_simp [ne_of_gt he]
      ring
    have htest : ∀ x∈E,1≤(druryEval f x).re := by
      intro x hx
      unfold f druryEval
      rw [inner_smul_right,Complex.re_ofReal_mul]
      have hmul := mul_le_mul_of_nonneg_left (hpU x hx) hc.le
      rw [show c*‖p‖^2=1 from inv_mul_cancel₀ he.ne'] at hmul
      exact hmul
    have hlam : μ E≤∫⁻ x,ENNReal.ofReal (‖druryEval f x‖^2) ∂μ := by
      rw [←one_mul (μ E),←lintegral_indicator_const hE.measurableSet 1]
      apply lintegral_mono
      intro x
      by_cases hx : x∈E
      · rw [Set.indicator_of_mem hx,←ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        have hh := (htest x hx).trans (Complex.re_le_norm _)
        nlinarith
      · simp [Set.indicator_of_notMem hx]
    have hbound := hlam.trans (h f)
    rw [hf] at hbound
    rwa [actual_capacity_eq_hull hE,hcap]
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp

/-- Actual squared embedding norm, extended to infinity. The denominator
is the genuine constructed Hilbert norm. -/
def embeddingNormSq (μ : Measure (Ball H)) : ℝ≥0∞ :=
  ⨆ f : DruryHilbert H,(∫⁻ x,ENNReal.ofReal (‖druryEval f x‖^2) ∂μ)/
    ENNReal.ofReal (‖f‖^2)

/-- The true compact-capacity supremum, with infinite values allowed. -/
def capacityConstant (μ : Measure (Ball H)) : ℝ≥0∞ :=
  ⨆ E : {E : Set (Ball H) // IsCompact E ∧ E.Nonempty},
    μ E.val / ENNReal.ofReal (probabilityCapacity E.val)

lemma probabilityCapacity_pos_of_ne {E : Set (Ball H)} (hE : IsCompact E) (hne : E.Nonempty) :
    0<probabilityCapacity E := by
  obtain ⟨p,hp,hpmin,hpU,he,hcap⟩ := exists_hull_projection hne
  rw [actual_capacity_eq_hull hE,hcap]
  exact inv_pos.mpr he

lemma embeddingBound_iff (μ : Measure (Ball H)) {C : ℝ} (hC : 0≤C) :
    actualEmbeddingBound μ C ↔ embeddingNormSq μ≤ENNReal.ofReal C := by
  unfold actualEmbeddingBound embeddingNormSq
  constructor
  · intro h
    apply iSup_le
    intro f
    by_cases hf : f=0
    · subst f
      simp [druryEval]
    have hpos : 0<‖f‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
    have hne : ENNReal.ofReal (‖f‖^2)≠0 := (ENNReal.ofReal_pos.mpr hpos).ne'
    have hh := h f
    rw [ENNReal.ofReal_mul hC] at hh
    exact (ENNReal.div_le_iff hne ENNReal.ofReal_ne_top).mpr hh
  · intro h f
    by_cases hf : f=0
    · subst f
      simp [druryEval]
    have hpos : 0<‖f‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
    have hne : ENNReal.ofReal (‖f‖^2)≠0 := (ENNReal.ofReal_pos.mpr hpos).ne'
    rw [ENNReal.ofReal_mul hC]
    exact (ENNReal.div_le_iff hne ENNReal.ofReal_ne_top).mp ((le_iSup _ f).trans h)

lemma compactCapacityBound_iff (μ : Measure (Ball H)) {B : ℝ} (hB : 0≤B) :
    compactCapacityBound μ B ↔ capacityConstant μ≤ENNReal.ofReal B := by
  unfold compactCapacityBound capacityConstant
  constructor
  · intro h
    apply iSup_le
    intro E
    have hpos := probabilityCapacity_pos_of_ne E.prop.1 E.prop.2
    have hh := h E.val E.prop.1
    rw [ENNReal.ofReal_mul hB] at hh
    exact (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top).mpr hh
  · intro h E hE
    by_cases hne : E.Nonempty
    · have hpos := probabilityCapacity_pos_of_ne hE hne
      rw [ENNReal.ofReal_mul hB]
      exact (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top).mp
        ((le_iSup _ (⟨E,hE,hne⟩ : {E : Set (Ball H) // IsCompact E ∧ E.Nonempty})).trans h)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      simp

/-- R144 Theorem 1.1: the actual extended squared embedding norm and
actual compact probability-energy infimum capacity have the claimed
comparison, on a genuine separable complex Hilbert unit ball.
The standard definition by minimum agrees whenever the probability
energy infimum is attained; attainment is an additional theorem. -/
theorem actual_R144_main (μ : Measure (Ball H)) [IsFiniteMeasure μ] :
    capacityConstant μ≤embeddingNormSq μ ∧
      embeddingNormSq μ≤17286*capacityConstant μ := by
  constructor
  · by_cases he : embeddingNormSq μ=⊤
    · rw [he]
      exact le_top
    let C := (embeddingNormSq μ).toReal
    have hc : 0≤C := ENNReal.toReal_nonneg
    have heq : ENNReal.ofReal C=embeddingNormSq μ := ENNReal.ofReal_toReal he
    rw [←heq]
    exact (compactCapacityBound_iff μ hc).mp
      (actual_capacity_necessary μ hc ((embeddingBound_iff μ hc).mpr heq.ge))
  · by_cases hb : capacityConstant μ=⊤
    · rw [hb,ENNReal.mul_top (by norm_num)]
      exact le_top
    let B := (capacityConstant μ).toReal
    have hb0 : 0≤B := ENNReal.toReal_nonneg
    have heq : ENNReal.ofReal B=capacityConstant μ := ENNReal.ofReal_toReal hb
    have h := (embeddingBound_iff μ (show 0≤17286*B by positivity)).mp
      (actual_complex_embedding μ hb0 ((compactCapacityBound_iff μ hb0).mpr heq.ge))
    rwa [ENNReal.ofReal_mul (by norm_num),ENNReal.ofReal_ofNat,heq] at h

end
end R144.Actual
