import AcuteSets.GaussianSurface

noncomputable section
namespace AcuteSets
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Pointwise BigOperators
variable {n : ℕ}

/-- Actual joint Gaussian entry event. -/
def hitEvent (C : Set (Point (n+1))) (t : ℝ) : Set (Point (n+1)×Point (n+1)) :=
  {p | p.1+t • p.2∈C}

def hitProbability (C : Set (Point (n+1))) (t : ℝ) (x : Point (n+1)) : ℝ :=
  (standardGaussian (n+1)).real ((fun g=>x+t • g) ⁻¹' C)

theorem hitEvent_measurable {C : Set (Point (n+1))} (hC : MeasurableSet C) (t : ℝ) :
    MeasurableSet (hitEvent C t) := hC.preimage (continuous_fst.add (continuous_const.smul continuous_snd)).measurable

theorem hitProbability_measurable {C : Set (Point (n+1))} (hC : MeasurableSet C) (t : ℝ) :
    Measurable (hitProbability C t) :=
  (measurable_measure_prodMk_left (ν:=standardGaussian (n+1)) (hitEvent_measurable hC t)).ennreal_toReal

theorem hitProbability_nonneg (C : Set (Point (n+1))) (t : ℝ) (x : Point (n+1)) :
    0≤hitProbability C t x := measureReal_nonneg

theorem hitProbability_le_one (C : Set (Point (n+1))) (t : ℝ) (x : Point (n+1)) :
    hitProbability C t x≤1 := by
  unfold hitProbability
  exact measureReal_le_one

theorem hitEvent_right_fiber (C : Set (Point (n+1))) (t : ℝ) (v : Point (n+1)) :
    (fun x : Point (n+1)=>(x,v)) ⁻¹' hitEvent C t=shiftedBody C (-v) t := by
  ext x;constructor
  · intro hx
    refine ⟨t • (-v),mem_singleton _,x+t • v,hx,?_⟩
    change t • (-v)+(x+t • v)=x
    module
  · rintro ⟨u,hu,y,hy,rfl⟩
    have huu := mem_singleton_iff.mp hu;subst u
    change t • (-v)+y+t • v∈C
    rwa [show t • (-v)+y+t • v=y by module]

theorem shiftedBody_volume (C : Set (Point (n+1))) (t : ℝ) (v : Point (n+1)) :
    volume (shiftedBody C v t)=volume C := volume_translate _ _

/-- Finite genuine Gaussian event mass even when the source region is
unbounded, by real translation-invariance of the target C. -/
theorem heat_event_finite {C : Set (Point (n+1))} (hC : IsCompact C) {A : Set (Point (n+1))}
    (hA : MeasurableSet A) (t : ℝ) :
    (((volume : Measure (Point (n+1))).restrict A).prod (standardGaussian (n+1))) (hitEvent C t)≠∞ := by
  rw [Measure.prod_apply_symm (hitEvent_measurable hC.measurableSet t)]
  have hh (v : Point (n+1)) : (volume.restrict A) ((fun x=>(x,v)) ⁻¹' hitEvent C t)≤volume C := by
    rw [hitEvent_right_fiber,Measure.restrict_apply (shiftedBody_compact hC (-v) t).measurableSet]
    exact (measure_mono inter_subset_left).trans (le_of_eq (shiftedBody_volume C t (-v)))
  have h := lintegral_mono (μ:=standardGaussian (n+1)) hh
  rw [lintegral_const,measure_univ,mul_one] at h
  exact ne_top_of_le_ne_top hC.measure_ne_top h

theorem hitProbability_integrable {C : Set (Point (n+1))} (hC : IsCompact C) {A : Set (Point (n+1))}
    (hA : MeasurableSet A) (t : ℝ) : IntegrableOn (hitProbability C t) A volume :=
  Measure.integrable_measure_prodMk_left (hitEvent_measurable hC.measurableSet t) (heat_event_finite hC hA t)

/-- Unnormalized genuine hit integral over any measurable region:
Fubini equates it to the directional translated intersection volume. -/
theorem hitIntegral_fubini {C : Set (Point (n+1))} (hC : IsCompact C) {A : Set (Point (n+1))}
    (hA : MeasurableSet A) (t : ℝ) :
    (∫ x in A,hitProbability C t x)=
      ∫ v,volume.real (shiftedBody C (-v) t∩A) ∂standardGaussian (n+1) := by
  let μ := (volume : Measure (Point (n+1))).restrict A
  let ν := standardGaussian (n+1)
  let S := hitEvent C t
  have hS := hitEvent_measurable hC.measurableSet t
  have hfin := heat_event_finite hC hA t
  have hL : ∀ᵐ x ∂μ,ν (Prod.mk x ⁻¹' S)<∞ := ae_of_all _ fun x=>measure_lt_top _ _
  have hR : ∀ᵐ v ∂ν,μ ((fun x=>(x,v)) ⁻¹' S)<∞ := by
    apply ae_of_all
    intro v
    rw [hitEvent_right_fiber,Measure.restrict_apply (shiftedBody_compact hC (-v) t).measurableSet]
    exact (measure_mono inter_subset_left).trans_lt (shiftedBody_compact hC (-v) t).measure_lt_top
  have hh1 := integral_toReal (measurable_measure_prodMk_left (ν:=ν) hS).aemeasurable hL
  have hh2 := integral_toReal (measurable_measure_prodMk_right (μ:=μ) hS).aemeasurable hR
  rw [←Measure.prod_apply hS] at hh1
  rw [←Measure.prod_apply_symm hS] at hh2
  calc
    _ = ((μ.prod ν) S).toReal := hh1
    _ = ∫ v,μ.real ((fun x=>(x,v)) ⁻¹' S) ∂ν := hh2.symm
    _ = _ := by
      apply integral_congr_ae
      apply ae_of_all
      intro v
      change μ.real ((fun x=>(x,v)) ⁻¹' hitEvent C t)=volume.real (shiftedBody C (-v) t∩A)
      rw [measureReal_def,hitEvent_right_fiber,Measure.restrict_apply (shiftedBody_compact hC (-v) t).measurableSet,←measureReal_def]

/-- The actual normalized Lebesgue measure used for both interior and
exterior heat integrals. -/
def ambientNormalized (C : Set (Point (n+1))) : Measure (Point (n+1)) :=
  (volume C)⁻¹ • volume

def heatEntry (C : Set (Point (n+1))) (t : ℝ) : ℝ :=
  ∫ x in Cᶜ,hitProbability C t x ∂ambientNormalized C

def heatExit (C : Set (Point (n+1))) (t : ℝ) : ℝ :=
  ∫ x in C,1-hitProbability C t x ∂ambientNormalized C

theorem directionalLoss_measurable {C : Set (Point (n+1))} (hC : IsCompact C) (t : ℝ) :
    Measurable (fun v=>directionalLoss C v t) := by
  let μ := (volume : Measure (Point (n+1))).restrict C
  have hm := (measurable_measure_prodMk_right (μ:=μ) (hitEvent_measurable hC.measurableSet t)).ennreal_toReal
  have he : (fun v=>(μ.real ((fun x=>(x,-v)) ⁻¹' hitEvent C t)))=
      (fun v=>volume.real (overlapBody C v t)) := by
    funext v
    rw [measureReal_def,hitEvent_right_fiber,neg_neg,Measure.restrict_apply (shiftedBody_compact hC v t).measurableSet,
      inter_comm,←measureReal_def]
    rfl
  have hm' : Measurable (fun v=>μ.real ((fun x=>(x,-v)) ⁻¹' hitEvent C t)) := hm.comp measurable_neg
  rw [he] at hm'
  exact measurable_const.sub (hm'.div_const _)

theorem directionalLoss_nonneg {C : Set (Point (n+1))} (hC : IsCompact C) (hpos : 0<volume.real C)
    (v : Point (n+1)) (t : ℝ) : 0≤directionalLoss C v t := by
  rw [directionalLoss_literal hC hpos]
  positivity

theorem directionalLoss_le_one {C : Set (Point (n+1))} (hC : IsCompact C) (hpos : 0<volume.real C)
    (v : Point (n+1)) (t : ℝ) : directionalLoss C v t≤1 := by
  unfold directionalLoss
  have h : 0≤volume.real (overlapBody C v t)/volume.real C := by positivity
  linarith

theorem directionalLoss_integrable {C : Set (Point (n+1))} (hC : IsCompact C) (hpos : 0<volume.real C)
    (t : ℝ) :
    Integrable (fun v=>directionalLoss C v t) (standardGaussian (n+1)) := by
  apply (integrable_const (1:ℝ)).mono' (directionalLoss_measurable hC t).aestronglyMeasurable
  apply ae_of_all
  intro v
  rw [Real.norm_eq_abs,abs_of_nonneg (directionalLoss_nonneg hC hpos v t)]
  exact directionalLoss_le_one hC hpos v t

/-- Literal entering heat equals the actual Gaussian expectation of
deterministic normalized loss, on the whole exterior. -/
theorem heatEntry_eq_expectation {C : Set (Point (n+1))} (hC : IsCompact C) (hpos : 0<volume.real C)
    (t : ℝ) :
    heatEntry C t=∫ v,directionalLoss C v t ∂standardGaussian (n+1) := by
  rw [heatEntry,ambientNormalized,Measure.restrict_smul,integral_smul_measure,ENNReal.toReal_inv,←measureReal_def,smul_eq_mul,
    hitIntegral_fubini hC hC.measurableSet.compl,←integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro v
  have he : shiftedBody C (-v) t∩Cᶜ=shiftedBody C (-v) t\C := rfl
  have hvol := measureReal_diff_add_inter (μ:=volume) (s:=shiftedBody C (-v) t) hC.measurableSet
    (shiftedBody_compact hC (-v) t).measure_ne_top
  rw [measureReal_def (s:=shiftedBody C (-v) t),shiftedBody_volume,←measureReal_def,inter_comm] at hvol
  change (volume.real C)⁻¹*volume.real (shiftedBody C (-v) t∩Cᶜ)=directionalLoss C v t
  rw [he,directionalLoss_reverse (C:=C) v t]
  unfold directionalLoss
  have he' : volume.real (shiftedBody C (-v) t\C)=volume.real C-volume.real (overlapBody C (-v) t) := by
    change volume.real (shiftedBody C (-v) t\C)+volume.real (overlapBody C (-v) t)=volume.real C at hvol
    linarith
  rw [he']
  field_simp [hpos.ne']

end AcuteSets
