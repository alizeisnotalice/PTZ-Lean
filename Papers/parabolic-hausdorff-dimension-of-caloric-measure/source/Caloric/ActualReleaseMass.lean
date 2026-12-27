import Caloric.ActualReleaseAttempt

/-! Exact conservation for a physical static attempt and its Gaussian
release mixture. Label mass adds to one, via the true finite exit and
its actual endpoint rather than assumed stochastic normalization. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real

theorem actual_staticPair_mass_one {a b:ℝ} (hab:a<b) (z:SpaceTime 1) :
    staticPairLaw a b a z univ+staticPairLaw a b b z univ=1 := by
  let P := wienerMeasure 1
  let F (p:SpatialPath 1) := (z,p)
  let T := (fun w:SpaceTime 1×SpatialPath 1=>staticPairTime a b w.1 w.2)∘F
  let X := (fun w:SpaceTime 1×SpatialPath 1=>staticPairEnd a b w.1 w.2)∘F
  let A : Set (SpatialPath 1) := {p|T p≠⊤∧X p=a}
  let B : Set (SpatialPath 1) := {p|T p≠⊤∧X p=b}
  have hF : Measurable F := measurable_const.prodMk measurable_id
  have hT : Measurable T := (staticPairTime_joint_measurable a b).comp hF
  have hX : Measurable X := (staticPairEnd_joint_measurable a b).comp hF
  have hA : MeasurableSet A := (measurableSet_eq_fun hT measurable_const).compl.inter
    (measurableSet_eq_fun hX measurable_const)
  have hB : MeasurableSet B := (measurableSet_eq_fun hT measurable_const).compl.inter
    (measurableSet_eq_fun hX measurable_const)
  have hdis : Disjoint A B := Set.disjoint_left.2 fun p hp hq=>hab.ne (hp.2.symm.trans hq.2)
  have hU : A∪B=ᵐ[P]Set.univ := by
    filter_upwards [staticPairTime_finite a b z] with p hp
    have hx := staticPairEnd_at_point hp
    simp [A,B,T,X,F,hp,hx]
  have hTr : Measurable (fun p=>(T p).toReal) := ENNReal.measurable_toReal.comp hT
  change Measure.map (fun p=>(T p).toReal) (P.restrict A) univ+Measure.map (fun p=>(T p).toReal) (P.restrict B) univ=1
  rw [Measure.map_apply hTr MeasurableSet.univ,
    Measure.map_apply hTr MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ,Measure.restrict_apply_univ]
  change P A+P B=1
  rw [←measure_union hdis hB,measure_congr hU,measure_univ]

theorem actual_release_mass_one {a b:ℝ} (hab:a<b) (x:ℝ) (h:ℝ≥0) :
    actualReleaseAttemptLaw a b a x h univ+actualReleaseAttemptLaw a b b x h univ=1 := by
  rw [actual_release_law_apply _ _ _ _ _ MeasurableSet.univ,
    actual_release_law_apply _ _ _ _ _ MeasurableSet.univ]
  have hA : Measurable (fun z:ℝ=>staticPairLaw a b a (lineSpaceTime z) univ) := (Measure.measurable_coe MeasurableSet.univ).comp
      ((staticPairLaw_measurable a b a).comp lineSpaceTime_measurable)
  have hB : Measurable (fun z:ℝ=>staticPairLaw a b b (lineSpaceTime z) univ) := (Measure.measurable_coe MeasurableSet.univ).comp
      ((staticPairLaw_measurable a b b).comp lineSpaceTime_measurable)
  rw [←lintegral_add_left hA]
  simp only [Pi.add_apply,actual_staticPair_mass_one hab,lintegral_const,measure_univ,mul_one]

theorem actual_release_density_mass_one {a b x:ℝ} (hab:a<b) {h:ℝ≥0} (hh:0<h) :
    (∫⁻ t,releaseLeftDensity a b x h t)+(∫⁻ t,releaseRightDensity a b x h t)=1 := by
  have h := actual_release_mass_one hab x h
  rw [←actual_release_left_density hab hh,←actual_release_right_density hab hh,
    withDensity_apply _ MeasurableSet.univ,withDensity_apply _ MeasurableSet.univ,
    ] at h
  simpa only [Measure.restrict_univ] using h

end Caloric.Actual
