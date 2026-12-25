import R411.ThinFiberLift
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 3500000

def thinDiskProbability {k m : ℕ} (W : ActualGrassmannian k m) (r : ℝ) : Measure (DVec m) :=
  Measure.map (actualPlaneFrame W) ((volume (ball (0:DVec k) r))⁻¹ • volume.restrict (ball (0:DVec k) r))

def lineIntervalProbability (r : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1/(2*r)) • volume.restrict (Icc (-r) r)

/-- Common Haar geometric measure law. Each parameter chooses one actual
a-dimensional isometric frame (common to the entire finite family).
Every direction is unit and belongs to its own actual plane; the last
field is the geometric probability-distribution domination, independent
of any function or maximal norm inequality. Existence of this structure
is the still-unproved random-intersection and polar-law input. -/
structure ActualCommonThinSlicing (a k m : ℕ) (V : Finset (ActualGrassmannian k m)) where
  Ω : Type
  [mΩ : MeasurableSpace Ω]
  μ : Measure Ω
  [prob : IsProbabilityMeasure μ]
  frame : Ω→(DVec a→ₗᵢ[ℝ] DVec m)
  direction : Ω→{W // W∈V}→DVec a
  unit : ∀ ω j,‖direction ω j‖=1
  belongs : ∀ ω j,frame ω (direction ω j)∈j.val.val
  measurableDirection : ∀ j,Measurable (fun ω=>frame ω (direction ω j))
  domination : ∀ (j : {W // W∈V}) (r : ℝ),0<r→
    thinDiskProbability j.val r ≤ (k:ℝ≥0∞) • Measure.map
      (fun z : Ω×ℝ=> -z.2 • frame z.1 (direction z.1 j)) (μ.prod (lineIntervalProbability r))

/-- This is the finite-family geometric existence assertion from the
common Haar slicing paragraph, in actual linear algebra and measures.
It does not contain a maximal operator or norm estimate. -/
def ActualThinGeometricLaw (a k m : ℕ) : Prop :=
  ∀ V : Finset (ActualGrassmannian k m), Nonempty (ActualCommonThinSlicing a k m V)

lemma thinDiskProbability_integral {k m : ℕ} (W : ActualGrassmannian k m) (r : ℝ)
    {f : DInput m} (hf : Measurable f) (x : DVec m) :
    actualThinAverage W r f x=∫⁻ y,‖f (x+y)‖ₑ ∂thinDiskProbability W r := by
  unfold thinDiskProbability actualThinAverage
  have hG : Measurable (fun y : DVec m=>‖f (x+y)‖ₑ) := hf.enorm.comp (measurable_const.add measurable_id)
  rw [lintegral_map hG (actualPlaneFrame W).continuous.measurable]
  rw [lintegral_smul_measure]
  rfl

lemma actualThinAverage_le_common {a k m : ℕ} {V : Finset (ActualGrassmannian k m)}
    (D : ActualCommonThinSlicing a k m V) (j : {W//W∈V}) {r : ℝ} (hr : 0<r)
    {f : DInput m} (hf : Measurable f) (x : DVec m) :
    actualThinAverage j.val r f x≤(k:ℝ≥0∞)*
      ∫⁻ ω,actualLineAverage (D.frame ω (D.direction ω j)) r f x ∂D.μ := by
  letI := D.mΩ
  letI := D.prob
  have hG : Measurable (fun y : DVec m=>‖f (x+y)‖ₑ) := hf.enorm.comp (measurable_const.add measurable_id)
  rw [thinDiskProbability_integral j.val r hf x]
  refine (lintegral_mono' (D.domination j r hr) (fun _=>le_rfl)).trans_eq ?_
  have hDir : Measurable (fun z : D.Ω×ℝ=> -z.2 • D.frame z.1 (D.direction z.1 j)) := measurable_snd.neg.smul ((D.measurableDirection j).comp measurable_fst)
  rw [lintegral_smul_measure,lintegral_map hG hDir,smul_eq_mul]
  have hM : Measurable (fun z : D.Ω×ℝ=>‖f (x+(-z.2)•D.frame z.1 (D.direction z.1 j))‖ₑ) :=
    hG.comp (measurable_snd.neg.smul ((D.measurableDirection j).comp measurable_fst))
  letI : IsFiniteMeasure (lineIntervalProbability r) := ⟨by
    unfold lineIntervalProbability
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  rw [lintegral_prod _ hM.aemeasurable]
  congr 1
  apply lintegral_congr
  intro ω
  unfold lineIntervalProbability actualLineAverage
  rw [lintegral_smul_measure]
  simp [neg_smul,sub_eq_add_neg]

lemma actualLineAverage_joint_measurable {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (v : Ω→DVec m) (hv : Measurable v) (r : ℝ) {f : DInput m} (hf : Measurable f) :
    Measurable (fun z : Ω×DVec m=>actualLineAverage (v z.1) r f z.2) := by
  unfold actualLineAverage
  apply measurable_const.mul
  have hG : Measurable (fun z : (Ω×DVec m)×ℝ=>‖f (z.1.2-z.2•v z.1.1)‖ₑ) := hf.enorm.comp (by exact (measurable_snd.comp measurable_fst).sub (measurable_snd.smul (hv.comp (measurable_fst.comp measurable_fst))))
  exact hG.lintegral_prod_right'

lemma actualCommonMax_joint_measurable {a k m : ℕ} {V : Finset (ActualGrassmannian k m)}
    (D : ActualCommonThinSlicing a k m V) {f : DInput m} (hf : Measurable f) :
    letI := D.mΩ
    Measurable (fun z : D.Ω×DVec m=>actualLabelPositive (fun j=>D.frame z.1 (D.direction z.1 j)) f z.2) := by
  letI := D.mΩ
  unfold actualLabelPositive
  apply Measurable.iSup
  intro j
  simp_rw [actualLineMax_eq_ratSup]
  apply Measurable.iSup
  intro k
  unfold actualRatLineMaxBounded
  apply Measurable.iSup
  intro q
  exact actualLineAverage_joint_measurable _ (D.measurableDirection j) _ hf

/-- Actual thin maximum dominated pointwise at every positive radius,
by a common expectation of line maxima in one a-frame each. -/
theorem actualThinMax_le_common {a k m : ℕ} {V : Finset (ActualGrassmannian k m)}
    (D : ActualCommonThinSlicing a k m V) {S : Set ℝ} (hS : S⊆Ioi 0)
    {f : DInput m} (hf : Measurable f) (x : DVec m) :
    actualThinMax V S f x≤(k:ℝ≥0∞)*
      ∫⁻ ω,actualLabelPositive (fun j=>D.frame ω (D.direction ω j)) f x ∂D.μ := by
  apply iSup_le
  intro j
  apply iSup_le
  intro r
  refine (actualThinAverage_le_common D j (hS r.property) hf x).trans (mul_le_mul_left' (lintegral_mono (fun ω=>?_)) _)
  exact (le_iSup (fun r : {r : ℝ//0<r}=>actualLineAverage (D.frame ω (D.direction ω j)) r.val f x)
    ⟨r.val,hS r.property⟩).trans (le_iSup (fun j=>actualLineMax (D.frame ω (D.direction ω j)) f x) j)

lemma probability_lintegral_rpow_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Ω→ℝ≥0∞) (hg : Measurable g) {p : ℝ} (hp : 1<p) :
    (∫⁻ ω,g ω ∂μ)^p≤∫⁻ ω,g ω^p ∂μ := by
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq μ ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl)
    hg.aemeasurable (measurable_const (a:=(1:ℝ≥0∞))).aemeasurable
  simp only [Pi.mul_apply,mul_one,ENNReal.one_rpow,lintegral_const,measure_univ,mul_one] at H
  have H' := ENNReal.rpow_le_rpow H (show 0≤p by linarith)
  rw [← ENNReal.rpow_mul,show 1/p*p=1 by field_simp [show p≠0 by linarith],ENNReal.rpow_one] at H'
  exact H'

/-- Genuine Minkowski/Jensen receiver for common Haar geometry. All
arbitrary measurable inputs, real radii and actual Euclidean dimensions
are retained, with exactly k times the a-dimensional line norm. -/
theorem actualThin_strong_from_frame_law {a k m : ℕ} {V : Finset (ActualGrassmannian k m)}
    (D : ActualCommonThinSlicing a k m V) {p K : ℝ} (hp : 1<p) (hK : 0≤K)
    (hB : ∀ v : {W // W∈V}→DVec a,(∀ j,v j≠0)→∀ f : DInput a,Measurable f→actualInputLp p f<⊤→
      actualOutputLp p (actualLabelPositive v f)≤ENNReal.ofReal K*actualInputLp p f)
    {S : Set ℝ} (hS : S⊆Ioi 0) (f : DInput m) (hf : Measurable f) (hL : actualInputLp p f<⊤) :
    actualOutputLp p (actualThinMax V S f)≤ENNReal.ofReal (k*K)*actualInputLp p f := by
  letI := D.mΩ
  letI := D.prob
  have hp0 : 0<p := by linarith
  let F (ω : D.Ω) (x : DVec m) := actualLabelPositive (fun j=>D.frame ω (D.direction ω j)) f x
  have hF : Measurable (Function.uncurry F) := actualCommonMax_joint_measurable D hf
  have hpF : Measurable (fun z : D.Ω×DVec m=>(Function.uncurry F z)^p) :=
    (show Monotone (fun z : ℝ≥0∞=>z^p) from fun x y h=>ENNReal.rpow_le_rpow h hp0.le).measurable.comp hF
  let I := ∫⁻ x,‖f x‖ₑ^p
  have hNorm (ω : D.Ω) : (∫⁻ x,F ω x^p)≤(ENNReal.ofReal K)^p*I := by
    have hv : ∀ j,D.direction ω j≠0 := fun j=>by
      intro h
      have H := D.unit ω j
      rw [h,norm_zero] at H
      norm_num at H
    have H := actualLabelPositive_frame_bound (D.frame ω) (D.direction ω) hp0 hK (hB _ hv) f hf hL
    simp only [actualInputLp,actualOutputLp] at H
    have H' := ENNReal.rpow_le_rpow H hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le,← ENNReal.rpow_mul,← ENNReal.rpow_mul,
      show 1/p*p=1 by field_simp [hp0.ne'],ENNReal.rpow_one,ENNReal.rpow_one] at H'
    exact H'
  have H (x : DVec m) : (actualThinMax V S f x)^p≤(k:ℝ≥0∞)^p*∫⁻ ω,F ω x^p ∂D.μ := by
    have H₀ := ENNReal.rpow_le_rpow (actualThinMax_le_common D hS hf x) hp0.le
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le] at H₀
    exact H₀.trans (mul_le_mul_left' (probability_lintegral_rpow_le D.μ _ (hF.comp (by fun_prop : Measurable (fun ω : D.Ω=>(ω,x)))) hp) _)
  have H' := lintegral_mono (μ:=(volume:Measure (DVec m))) H
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_lt_top_of_nonneg hp0.le (ENNReal.natCast_ne_top k)).ne,
    lintegral_lintegral_swap (f:=fun (x : DVec m) (ω : D.Ω)=>F ω x^p) (hpF.comp measurable_swap).aemeasurable] at H'
  have HB : (∫⁻ x,(actualThinMax V S f x)^p)≤((k:ℝ≥0∞)*ENNReal.ofReal K)^p*I := by
    refine (H'.trans (mul_le_mul_left' (lintegral_mono hNorm) _)).trans_eq ?_
    rw [lintegral_const,measure_univ,mul_one,ENNReal.mul_rpow_of_nonneg _ _ hp0.le,mul_assoc]
  have Hfinal := ENNReal.rpow_le_rpow HB (show 0≤1/p by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),← ENNReal.rpow_mul,show p*(1/p)=1 by field_simp [hp0.ne'],
    ENNReal.rpow_one,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)] at Hfinal
  exact Hfinal

/-- The complete original Theorem 1.3. The sole additional external
ingredient beyond Theorem 1.1 is the actual geometric common-frame law;
the positive fiber lifting, probability moment estimate, lower witnesses,
and complete weak endpoint have all been proved. -/
theorem paper_thin_theorem_from_common_geom (hLine : PaperLineTheorem)
    (hGeo : ∀ m k : ℕ, 1 ≤ k → k+2 ≤ m →ActualThinGeometricLaw (m-k+1) k m) :
    PaperThinTheorem := by
  intro m k hk hm
  refine ⟨?_,paper_thin_weak_sharp m k hk hm⟩
  intro p hp hp2
  let a := m-k+1
  have ha : 3≤a := by omega
  obtain ⟨cl,C,hcl,hC,hL⟩ := (hLine a ha).2.1 DirectionalKind.positive p hp hp2
  obtain ⟨c,hc,hLower⟩ := paper_thin_strong_lower m k hk hm p hp hp2
  refine ⟨c,k*C,hc,mul_pos (by exact_mod_cast (show 0<k by omega)) hC,?_⟩
  intro N hN S hS hSpos
  refine ⟨?_,hLower N hN S hS hSpos⟩
  intro V hV f hf hfl
  have D := Classical.choice (hGeo m k hk hm V)
  let K := C*(N:ℝ)^(en a p)
  have hK : 0≤K := by positivity
  have hB (v : {W//W∈V}→DVec a) (hv : ∀ j,v j≠0) (g : DInput a)
      (hg : Measurable g) (hgl : actualInputLp p g<⊤) :
      actualOutputLp p (actualLabelPositive v g)≤ENNReal.ofReal K*actualInputLp p g := by
    let A := Finset.univ.image v
    have hA : AdmissibleDirections A N := by
      constructor
      · exact (Finset.card_image_le.trans (by simpa using hV))
      · intro w hw
        obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hw
        exact hv j
    have H := (hL N hN).1 A hA g hg hgl
    have he : actualLabelPositive v g=actualFiniteMax DirectionalKind.positive A g :=
      funext (actualLabelPositive_eq_finset v g)
    rw [he]
    exact H
  have H := actualThin_strong_from_frame_law D hp hK hB hSpos f hf hfl
  unfold K at H
  rw [show en a p=((m-k+1:ℕ)/p-1)/(m-k:ℕ) by
    unfold en a
    rw [Nat.cast_add,Nat.cast_one]
    congr 1
    ring] at H
  convert H using 2 <;> ring

end
end R411
