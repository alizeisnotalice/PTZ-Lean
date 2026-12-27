import Caloric.ActualStaticPairMeasure
import Caloric.ActualKernelJensen

/-! Actual release-to-static-attempt law. The Gaussian position is
the physical √2 Brownian position at the residual time; the whole
shifted continuous future is independent under the already proved
deterministic frame law. Output densities are genuine mixtures. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real

def lineSpaceTime (x:ℝ) : SpaceTime 1 := (WithLp.toLp 2 (fun _=>x),timeMake 0)

lemma lineSpaceTime_coord (x:ℝ) : (lineSpaceTime x).1 0=x := rfl

lemma lineSpaceTime_measurable : Measurable lineSpaceTime := by
  unfold lineSpaceTime
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin 1=>ℝ)).comp (continuous_pi fun _=>continuous_id)).measurable.prodMk measurable_const

def releaseFrame (x:ℝ) (h:ℝ≥0) (p:SpatialPath 1) : ℝ×SpatialPath 1 :=
  ((physicalPos (lineSpaceTime x).1 h p) 0,spatialPathShift h p)

theorem releaseFrame_measurable (x:ℝ) (h:ℝ≥0) : Measurable (releaseFrame x h) :=
  (physical_coordinate_measurable (lineSpaceTime x).1 h).prodMk
    ((spatialPathShift_joint_continuous 1).measurable.comp (measurable_const.prodMk measurable_id))

theorem actual_releaseFrame_law (x:ℝ) (h:ℝ≥0) :
    Measure.map (releaseFrame x h) (wienerMeasure 1)=
      (gaussianReal x (2*h)).prod (wienerMeasure 1) := by
  let P := wienerMeasure 1
  let X := (lineSpaceTime x).1
  let V (p:SpatialPath 1) := actualState X p h
  let F (p:SpatialPath 1) := actualFrame X p h
  let C (s:StopState 1) := s.2 0
  let G := Prod.map C (id:SpatialPath 1→SpatialPath 1)
  have hC : Measurable C :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1=>ℝ) 0).measurable.comp measurable_snd
  have hG : Measurable G := hC.prodMap measurable_id
  have hV : Measurable V := (actualState_joint_continuous X).measurable.comp
    (measurable_id.prodMk measurable_const)
  have hF : Measurable F := (actualFrame_joint_continuous X).measurable.comp
    (measurable_id.prodMk measurable_const)
  have hLaw := deterministic_full_frame_law (wienerLaw_actual 1) X h
    (A:=univ) MeasurableSet.univ
  simp only [preimage_univ,Measure.restrict_univ] at hLaw
  change Measure.map F P=(Measure.map V P).prod P at hLaw
  have hm := congrArg (Measure.map G) hLaw
  change Measure.map (Prod.map C id) (Measure.map F P)=
    Measure.map (Prod.map C id) ((Measure.map V P).prod P) at hm
  rw [Measure.map_map hG hF,←Measure.map_prod_map _ _ hC measurable_id,
    Measure.map_id,Measure.map_map hC hV] at hm
  change Measure.map (releaseFrame x h) P=
    (Measure.map (fun p:SpatialPath 1=>(physicalPos X h p) 0) P).prod P at hm
  rw [physical_coordinate_map,lineSpaceTime_coord] at hm
  exact hm

def lineJoint (w:ℝ×SpatialPath 1) : SpaceTime 1×SpatialPath 1 := (lineSpaceTime w.1,w.2)
lemma lineJoint_measurable : Measurable lineJoint := (lineSpaceTime_measurable.comp measurable_fst).prodMk measurable_snd

def releaseJointTime (a b:ℝ) : ℝ×SpatialPath 1→ℝ≥0∞ := (fun w:SpaceTime 1×SpatialPath 1=>staticPairTime a b w.1 w.2)∘lineJoint
def releaseJointEnd (a b:ℝ) : ℝ×SpatialPath 1→ℝ := (fun w:SpaceTime 1×SpatialPath 1=>staticPairEnd a b w.1 w.2)∘lineJoint
lemma releaseJointTime_measurable (a b:ℝ) : Measurable (releaseJointTime a b) := by
  unfold releaseJointTime
  exact (staticPairTime_joint_measurable a b).comp lineJoint_measurable
lemma releaseJointEnd_measurable (a b:ℝ) : Measurable (releaseJointEnd a b) := by
  unfold releaseJointEnd
  exact (staticPairEnd_joint_measurable a b).comp lineJoint_measurable

def actualReleaseAttemptLaw (a b y x:ℝ) (h:ℝ≥0) : Measure ℝ :=
  Measure.map (fun w=>(releaseJointTime a b w).toReal)
    ((Measure.map (releaseFrame x h) (wienerMeasure 1)).restrict
      {w|releaseJointTime a b w≠⊤∧releaseJointEnd a b w=y})

/-- Actual joint-frame law equals the original physical same-path law,
by transport of the selected finite endpoint event before taking time. -/
theorem actual_releaseAttempt_same_path (a b y x:ℝ) (h:ℝ≥0) :
    actualReleaseAttemptLaw a b y x h=
      Measure.map (fun p=>(releaseJointTime a b (releaseFrame x h p)).toReal)
        ((wienerMeasure 1).restrict {p|releaseJointTime a b (releaseFrame x h p)≠⊤∧
          releaseJointEnd a b (releaseFrame x h p)=y}) := by
  let T := fun w=>(releaseJointTime a b w).toReal
  let A := {w|releaseJointTime a b w≠⊤∧releaseJointEnd a b w=y}
  let F := releaseFrame x h
  have hF : Measurable F := releaseFrame_measurable x h
  have hT : Measurable T := ENNReal.measurable_toReal.comp (releaseJointTime_measurable a b)
  have hA : MeasurableSet A := ((measurableSet_eq_fun (releaseJointTime_measurable a b) measurable_const).compl).inter
    (measurableSet_eq_fun (releaseJointEnd_measurable a b) measurable_const)
  change Measure.map T ((Measure.map F (wienerMeasure 1)).restrict A)=
    Measure.map (T∘F) ((wienerMeasure 1).restrict (F ⁻¹' A))
  rw [Measure.restrict_map hF hA,Measure.map_map hT hF]

set_option maxHeartbeats 300000 in
theorem actual_release_law_apply (a b y x:ℝ) (h:ℝ≥0)
    {B:Set ℝ} (hB:MeasurableSet B) :
    actualReleaseAttemptLaw a b y x h B=
      ∫⁻ z,staticPairLaw a b y (lineSpaceTime z) B ∂gaussianReal x (2*h) := by
  let J := releaseJointTime a b
  let E := releaseJointEnd a b
  let A := {w|J w≠⊤∧E w=y}
  let T := fun w=>(J w).toReal
  have hJ : Measurable J := releaseJointTime_measurable a b
  have hE : Measurable E := releaseJointEnd_measurable a b
  have hT : Measurable T := ENNReal.measurable_toReal.comp hJ
  have hA : MeasurableSet A := (measurableSet_eq_fun hJ measurable_const).compl.inter
    (measurableSet_eq_fun hE measurable_const)
  change Measure.map T ((Measure.map (releaseFrame x h) (wienerMeasure 1)).restrict A) B=_
  rw [actual_releaseFrame_law,Measure.map_apply hT hB,Measure.restrict_apply (hT hB),
    Measure.prod_apply ((hT hB).inter hA)]
  apply lintegral_congr
  intro z
  unfold staticPairLaw
  have hτ : Measurable (fun p:SpatialPath 1=>(staticPairTime a b (lineSpaceTime z) p).toReal) := by
    unfold staticPairTime
    exact ENNReal.measurable_toReal.comp (exitTime_measurable (c:=.forward) (staticPairDomain_open a b) (lineSpaceTime z))
  rw [Measure.map_apply hτ hB,Measure.restrict_apply (hτ hB)]
  rfl

def releaseRightDensity (a b x:ℝ) (h:ℝ≥0) (t:ℝ) : ℝ≥0∞ :=
  ∫⁻ z,staticPairRightDensity a b (lineSpaceTime z) t ∂gaussianReal x (2*h)

def releaseLeftDensity (a b x:ℝ) (h:ℝ≥0) (t:ℝ) : ℝ≥0∞ :=
  ∫⁻ z,staticPairLeftDensity a b (lineSpaceTime z) t ∂gaussianReal x (2*h)

lemma gaussian_ae_static_pair (a b x:ℝ) {h:ℝ≥0} (hh:0<h) :
    ∀ᵐ z ∂gaussianReal x (2*h),lineSpaceTime z∈staticPairDomain a b := by
  have hV : (2*h:ℝ≥0)≠0 := by positivity
  letI : NullSingletonClass (gaussianReal x (2*h)) := nullSingletonClass_gaussianReal hV
  have h1 : ∀ᵐ z ∂gaussianReal x (2*h),z≠a := by simp [ae_iff,measure_singleton]
  have h2 : ∀ᵐ z ∂gaussianReal x (2*h),z≠b := by simp [ae_iff,measure_singleton]
  filter_upwards [h1,h2] with z hz1 hz2
  exact ⟨hz1,hz2⟩

theorem releaseRightDensity_measurable (a b x:ℝ) (h:ℝ≥0) :
    Measurable (releaseRightDensity a b x h) := by
  unfold releaseRightDensity
  exact ((staticPairRightDensity_measurable a b).comp
    ((lineSpaceTime_measurable.comp measurable_snd).prodMk measurable_fst)).lintegral_prod_right'

theorem releaseLeftDensity_measurable (a b x:ℝ) (h:ℝ≥0) :
    Measurable (releaseLeftDensity a b x h) := by
  unfold releaseLeftDensity
  exact ((staticPairLeftDensity_measurable a b).comp
    ((lineSpaceTime_measurable.comp measurable_snd).prodMk measurable_fst)).lintegral_prod_right'

theorem actual_release_right_density {a b x:ℝ} (hab:a<b) {h:ℝ≥0} (hh:0<h) :
    volume.withDensity (releaseRightDensity a b x h)=actualReleaseAttemptLaw a b b x h := by
  ext B hB
  rw [withDensity_apply _ hB,actual_release_law_apply _ _ _ _ _ hB]
  unfold releaseRightDensity
  have hm : Measurable (fun v:ℝ×ℝ=>staticPairRightDensity a b (lineSpaceTime v.2) v.1) :=
    (staticPairRightDensity_measurable a b).comp ((lineSpaceTime_measurable.comp measurable_snd).prodMk measurable_fst)
  rw [lintegral_lintegral_swap (f:=fun r z=>staticPairRightDensity a b (lineSpaceTime z) r) hm.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [gaussian_ae_static_pair a b x hh] with z hz
  rw [←withDensity_apply _ hB,staticPairRightDensity_actual hab hz]

theorem actual_release_left_density {a b x:ℝ} (hab:a<b) {h:ℝ≥0} (hh:0<h) :
    volume.withDensity (releaseLeftDensity a b x h)=actualReleaseAttemptLaw a b a x h := by
  ext B hB
  rw [withDensity_apply _ hB,actual_release_law_apply _ _ _ _ _ hB]
  unfold releaseLeftDensity
  have hm : Measurable (fun v:ℝ×ℝ=>staticPairLeftDensity a b (lineSpaceTime v.2) v.1) :=
    (staticPairLeftDensity_measurable a b).comp ((lineSpaceTime_measurable.comp measurable_snd).prodMk measurable_fst)
  rw [lintegral_lintegral_swap (f:=fun r z=>staticPairLeftDensity a b (lineSpaceTime z) r) hm.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [gaussian_ae_static_pair a b x hh] with z hz
  rw [←withDensity_apply _ hB,staticPairLeftDensity_actual hab hz]

end Caloric.Actual
