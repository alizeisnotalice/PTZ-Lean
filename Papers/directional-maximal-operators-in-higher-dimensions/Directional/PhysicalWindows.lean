import Directional.Nonresonance
import Mathlib.MeasureTheory.Integral.DominatedConvergence
namespace Directional
open MeasureTheory Set Filter
open scoped ENNReal BigOperators Topology
noncomputable section
set_option maxHeartbeats 1800000
attribute [local instance] Real.fact_zero_lt_one

def jointAccessible (n:ℕ) (e:ℝ):Set (ℝ × IndexedPhase n) :=
  {z | z.2∈indexedAccessible n e z.1}

theorem jointAccessible_open (n:ℕ) (e:ℝ):IsOpen (jointAccessible n e):=by
  induction n with
  |zero=>
    have he:jointAccessible 0 e=univ:=by ext z;simp [jointAccessible,indexedAccessible_zero]
    rw [he]
    exact isOpen_univ
  |succ n ih=>
    let A:Set (ℝ×IndexedPhase (n+1)) :=
      (fun z:ℝ×IndexedPhase (n+1)=>z.2 none) ⁻¹' phaseArc e (1/2-e)
    let B:Set (ℝ×IndexedPhase (n+1)) :=
      (fun z:ℝ×IndexedPhase (n+1)=>z.2 none-(z.1:Phase)) ⁻¹' phaseArc (1/2+e) (1-e)
    let L := fun z:ℝ×IndexedPhase (n+1)=>(z.1,fun i:NodeIndex n=>z.2 (some (Sum.inl i)))
    let R := fun z:ℝ×IndexedPhase (n+1)=>(z.1,fun i:NodeIndex n=>z.2 (some (Sum.inr i)))
    have hA:IsOpen A:=(phaseArc_open _ _).preimage ((continuous_apply none).comp continuous_snd)
    have hB:IsOpen B:=(phaseArc_open _ _).preimage
      (((continuous_apply none).comp continuous_snd).sub ((AddCircle.continuous_mk' (1:ℝ)).comp continuous_fst))
    have hL:Continuous L:=continuous_fst.prodMk (continuous_pi (fun _=>(continuous_apply _).comp continuous_snd))
    have hR:Continuous R:=continuous_fst.prodMk (continuous_pi (fun _=>(continuous_apply _).comp continuous_snd))
    have he:jointAccessible (n+1) e=(A∩L ⁻¹' jointAccessible n e)∪(B∩R ⁻¹' jointAccessible n e):=by
      ext z
      simp [jointAccessible,indexedAccessible_succ,A,B,L,R,edgeArc]
    rw [he]
    exact (hA.inter (ih.preimage hL)).union (hB.inter (ih.preimage hR))

def physicalAccessible {d n:ℕ} (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ) (e:ℝ):
    Set (ℝ×(Fin d→ℝ)) :=
  {z | phaseLinearMap a ξ z.1 z.2∈indexedAccessible n e z.1}

theorem phaseLinearMap_joint_continuous {I:Type*} [Fintype I] {d:ℕ}
    (a:I→ℝ) (ξ:I→Fin d→ℝ):
    Continuous (fun z:ℝ×(Fin d→ℝ)=>phaseLinearMap a ξ z.1 z.2):=by
  apply continuous_pi
  intro v
  exact (AddCircle.continuous_mk' (1:ℝ)).comp
    ((continuous_const.mul continuous_fst).add (continuous_finset_sum _ fun j _=>
      continuous_const.mul ((continuous_apply j).comp continuous_snd)))

theorem physicalAccessible_open {d n:ℕ} (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ) (e:ℝ):
    IsOpen (physicalAccessible a ξ e):=
  (jointAccessible_open n e).preimage (continuous_fst.prodMk (phaseLinearMap_joint_continuous a ξ))

def physicalWindow {d n:ℕ} (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ)
    (e R:ℝ) (J:Set ℝ):Set (ℝ×(Fin d→ℝ)):=
  (J ×ˢ actualBox d R) ∩ physicalAccessible a ξ e

lemma actualBox_open (d:ℕ) (R:ℝ):IsOpen (actualBox d R):=
  isOpen_set_pi finite_univ (fun _ _=>isOpen_Ioo)

theorem physicalWindow_open {d n:ℕ} (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ)
    (e R:ℝ) {J:Set ℝ} (hJ:IsOpen J):IsOpen (physicalWindow a ξ e R J):=
  (hJ.prod (actualBox_open d R)).inter (physicalAccessible_open a ξ e)

def normalizedWindowMass {d n:ℕ} (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ)
    (e R:ℝ) (J:Set ℝ):ℝ:=
  ((volume.restrict J).prod (boxLaw d R)).real (physicalAccessible a ξ e)

def sectionSurvival {d n:ℕ} (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ)
    (e R x:ℝ):ℝ:=(phasePush a ξ x R).toMeasure.real (indexedAccessible n e x)

lemma sectionSurvival_eq {d n:ℕ} (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ)
    (e R x:ℝ):
    sectionSurvival a ξ e R x=(boxLaw d R).real ((fun y=>(x,y)) ⁻¹' physicalAccessible a ξ e):=by
  unfold sectionSurvival
  simp only [measureReal_def,phasePush,ProbabilityMeasure.toMeasure]
  rw [Measure.map_apply (phaseLinearMap_continuous a ξ x).measurable
    (indexedAccessible_open n e x).measurableSet]
  rfl

lemma sectionSurvival_measurable {d n:ℕ} (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ)
    (e R:ℝ):Measurable (sectionSurvival a ξ e R):=by
  change Measurable (fun x=>sectionSurvival a ξ e R x)
  simp_rw [sectionSurvival_eq,measureReal_def]
  exact (measurable_measure_prodMk_left (ν:=boxLaw d R) (physicalAccessible_open a ξ e).measurableSet).ennreal_toReal

lemma sectionSurvival_unit {d n:ℕ} (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ)
    (e R x:ℝ):0≤sectionSurvival a ξ e R x ∧ sectionSurvival a ξ e R x≤1:=by
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  unfold sectionSurvival
  exact (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans_eq (by simp)

theorem normalizedWindowMass_integral {d n:ℕ} (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ)
    (e R:ℝ) (J:Set ℝ):
    normalizedWindowMass a ξ e R J=∫ x in J,sectionSurvival a ξ e R x:=by
  unfold normalizedWindowMass
  simp_rw [sectionSurvival_eq,measureReal_def]
  rw [Measure.prod_apply (physicalAccessible_open a ξ e).measurableSet]
  rw [integral_toReal]
  · exact (measurable_measure_prodMk_left (ν:=boxLaw d R) (physicalAccessible_open a ξ e).measurableSet).aemeasurable
  · exact ae_of_all _ fun x=>measure_lt_top _ _

theorem normalizedWindowMass_volume {d n:ℕ} (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ)
    (e:ℝ) {R:ℝ} (hR:0<R) (J:Set ℝ):
    normalizedWindowMass a ξ e R J=
      volume.real (physicalWindow a ξ e R J)/volume.real (actualBox d R):=by
  unfold normalizedWindowMass
  rw [actualBoxLaw_eq hR,Measure.prod_smul_right,Measure.prod_restrict,measureReal_def,
    Measure.smul_apply,smul_eq_mul,Measure.restrict_apply (physicalAccessible_open a ξ e).measurableSet]
  change ((volume (actualBox d R))⁻¹*volume (physicalAccessible a ξ e∩(J×ˢ actualBox d R))).toReal=_
  rw [ENNReal.toReal_mul,ENNReal.toReal_inv,inter_comm,←physicalWindow,←measureReal_def,
    ←measureReal_def,div_eq_mul_inv,mul_comm]

theorem actual_window_mass_tendsto {d n:ℕ}
    (a:NodeIndex n→ℝ) (ξ:NodeIndex n→Fin d→ℝ) (hξ:Nonresonant ξ)
    (e:ℝ) (J:Set ℝ) (hJ:volume J≠⊤):
    Tendsto (fun R=>normalizedWindowMass a ξ e R J) atTop
      (𝓝 (∫ x in J,survivalProb e x n)):=by
  simp_rw [normalizedWindowMass_integral]
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>1)
  · exact Eventually.of_forall (fun R=>(sectionSurvival_measurable a ξ e R).aestronglyMeasurable)
  · exact Eventually.of_forall (fun R=>ae_of_all _ fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (sectionSurvival_unit a ξ e R x).1]
      exact (sectionSurvival_unit a ξ e R x).2)
  · exact integrableOn_const hJ
  · exact ae_of_all _ fun x=>actual_accessible_equidistribution a ξ hξ e x

end
end Directional
