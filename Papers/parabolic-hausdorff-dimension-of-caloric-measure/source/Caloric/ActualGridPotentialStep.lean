import Caloric.ActualPotentialRealStep
import Caloric.ActualCappedGridStop

/-! Actual one-step stopped-grid expectation bound, deduced from the
true deterministic Brownian Markov theorem and actual source-defect
bound at positive distance from the complement. Draft. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction
namespace Caloric.Actual
open Set Filter Metric Real MeasureTheory ProbabilityTheory

def originST (n : ℕ) : SpaceTime n := paraMake (0,0)

theorem trajectory_origin_forward {n : ℕ} (p : SpatialPath n) (t : ℝ≥0) :
    trajectory .forward (originST n) p t=paraMake (physicalPos 0 t p,(t:ℝ)) := by
  unfold trajectory originST clockTime physicalPos paraMake
  simp

def preExitEvent {n : ℕ} (D : Set (SpaceTime n)) (u : ℝ≥0) : Set (SpatialPath n) :=
  {p | (u:ℝ≥0∞)<exitTime .forward D (originST n) p}

theorem preExitEvent_measurable {n : ℕ} {D : Set (SpaceTime n)} (hD : IsOpen D) (u : ℝ≥0) :
    MeasurableSet (preExitEvent D u) :=
  measurableSet_lt measurable_const (exitTime_measurable hD (originST n))

theorem preExitEvent_actual_past {n : ℕ} {D : Set (SpaceTime n)}
    (hD : IsOpen D) (hC : Dᶜ.Nonempty) (u : ℝ≥0) :
    preExitEvent D u=coordPast u ⁻¹' (pastHitEvent .forward D (originST n) u)ᶜ := by
  rw [preimage_compl,←finite_exit_event_past_preimage hD hC (originST n)]
  ext p
  simp [preExitEvent,not_le]

/-- Before the true exit from the δ-interior, the spatial-time
position is in the δ-interior and hence at least δ away from every
point of the source carrier K in the actual complementary domain. -/
theorem preExitEvent_distance {n : ℕ} {Ω K : Set (SpaceTime n)} (hK : K⊆Ωᶜ)
    {δ : ℝ} {u : ℝ≥0} {p : SpatialPath n}
    (hp : p∈preExitEvent (innerDistanceDomain Ω δ) u) :
    ∀ w∈K,δ≤dist w (paraMake (physicalPos 0 u p,(u:ℝ))) := by
  have hu : trajectory .forward (originST n) p u∈innerDistanceDomain Ω δ := by
    by_contra! h
    have he := (exitTime_le_iff_hit (innerDistanceDomain_open Ω δ) (originST n) p u).2
      ⟨u,le_rfl,h⟩
    exact hp.not_ge he
  rw [trajectory_origin_forward] at hu
  change δ < infDist (paraMake (physicalPos 0 u p,(u:ℝ))) Ωᶜ at hu
  intro w hw
  rw [dist_comm]
  exact hu.le.trans (infDist_le_dist_of_mem (hK hw))

def actualPotentialPath {n : ℕ} (μ : Measure (SpaceTime n)) (t : ℝ≥0) (p : SpatialPath n) :=
  actualPotentialReal μ (paraMake (physicalPos 0 t p,(t:ℝ)))

/-- True expectation lost during one step on paths not yet exited
from the δ-interior is nonnegative, and O(h^(3/2)). The only
geometric assumptions are the real source carrier and growth.
There is no stochastic-integral/martingale axiom. -/
theorem actualPotential_preExit_step {n : ℕ} {P : Measure (SpatialPath n)} (hP : WienerLaw P)
    (μ : Measure (SpaceTime n)) [IsFiniteMeasure μ] {s : ℝ} (hs : (n:ℝ)<s)
    {C : ℝ≥0∞} (hC : C≠∞) {R : ℝ} (hR : 0<R) (hG : uniformMassGrowth μ s C R)
    {Ω K : Set (SpaceTime n)} (hΩC : Ωᶜ.Nonempty) (hK : K⊆Ωᶜ) (hμK : μ Kᶜ=0)
    {δ : ℝ} (hδ : 0<δ) (u : ℝ≥0) {h : ℝ≥0} (hh : 0<h) (hsmall : √(h:ℝ)<δ) :
    let A := preExitEvent (innerDistanceDomain Ω δ) u
    0≤(∫ p in A,actualPotentialPath μ u p-actualPotentialPath μ (u+h) p ∂P) ∧
    (∫ p in A,actualPotentialPath μ u p-actualPotentialPath μ (u+h) p ∂P)≤
      (heatTailConstant n*(√(h:ℝ))^3/δ^(n+3))*(μ univ).toReal := by
  letI := hP.probability
  let D := innerDistanceDomain Ω δ
  let A := preExitEvent D u
  let φ := potentialBCF μ hs hC hR hG ((u:ℝ)+(h:ℝ))
  let U := actualPotentialPath μ u
  let V := actualPotentialPath μ (u+h)
  let H (p : SpatialPath n) := heatTest φ (physicalPos 0 u p) h
  let E := (heatTailConstant n*(√(h:ℝ))^3/δ^(n+3))*(μ univ).toReal
  have hE : 0≤E := by
    unfold E
    exact mul_nonneg (div_nonneg (mul_nonneg (heatTailConstant_pos _).le (by positivity)) (by positivity)) ENNReal.toReal_nonneg
  obtain ⟨M,hM,hI⟩ := heatSource_integrable_uniform μ hs hC hR hG
  have hUF (t : ℝ≥0) : Integrable (actualPotentialPath μ t) P := by
    have hpos : Measurable (physicalPos (0:Spatial n) t) := physicalPos_variable_measurable _ measurable_const
    let F (x : Spatial n) := actualPotentialReal μ (paraMake (x,(t:ℝ)))
    have hF : Measurable F := (actualPotential_continuous μ hs hC hR hG).measurable.comp
      (continuous_paraMake.measurable.comp (measurable_id.prodMk measurable_const))
    have hm : Measurable (actualPotentialPath μ t) := by
      change Measurable (F∘physicalPos (0:Spatial n) t)
      exact hF.comp hpos
    exact Integrable.of_bound hm.aestronglyMeasurable M (ae_of_all _ (fun p=>by
      have hbound := hI (paraMake (physicalPos (0:Spatial n) t p,(t:ℝ)))
      unfold actualPotentialPath
      rw [Real.norm_of_nonneg hbound.2.1]
      exact hbound.2.2))
  have hU : Integrable U P := hUF u
  have hV : Integrable V P := hUF (u+h)
  have hH : Integrable H P := by
    let F (w : Spatial n×ℝ≥0) := heatTest φ w.1 w.2
    let g (p : SpatialPath n) := (physicalPos 0 u p,h)
    have hF : Measurable F := (heatTest_continuous φ).measurable
    have hg : Measurable g := (physicalPos_variable_measurable _ measurable_const).prodMk measurable_const
    have hm : Measurable H := by change Measurable (F∘g);exact hF.comp hg
    exact Integrable.of_bound hm.aestronglyMeasurable ‖φ‖ (ae_of_all _ fun _=>heatTest_norm_le _ _ _)
  have hD : IsOpen D := innerDistanceDomain_open Ω δ
  have hDC : Dᶜ.Nonempty := hΩC.mono (compl_subset_compl.mpr (innerDistanceDomain_subset Ω hδ.le))
  have hA : MeasurableSet A := preExitEvent_measurable hD u
  have hEq : (∫ p in A,V p ∂P)=∫ p in A,H p ∂P := by
    let B := (pastHitEvent .forward D (originST n) u)ᶜ
    have hB : MeasurableSet B := (pastHitEvent_measurable _ _ _ _).compl
    have he := preExitEvent_actual_past hD hDC u
    change A=coordPast u ⁻¹' B at he
    rw [he]
    have hm := deterministic_markov_heatTest hP (0:Spatial n) u hh φ hB
    simpa [V,H,φ,physicalPos,actualPotentialPath] using hm
  have hLoss (p : SpatialPath n) (hp : p∈A) : 0≤U p-H p ∧ U p-H p≤E := by
    have hsep := preExitEvent_distance hK hp
    have ha := actualPotential_real_loss μ hs hC hR hG (physicalPos (0:Spatial n) u p) (u:ℝ) hh
    have hb := actualPotential_real_passed_source_bound μ hs hC hR hG hμK
      (physicalPos (0:Spatial n) u p) (u:ℝ) hh hδ hsmall hsep
    change U p=H p+_ at ha
    constructor
    · linarith [hb.1]
    · unfold E
      linarith [hb.2]
  have hDiff : (∫ p in A,U p-V p ∂P)=∫ p in A,U p-H p ∂P := by
    rw [integral_sub hU.integrableOn hV.integrableOn,
      integral_sub hU.integrableOn hH.integrableOn,hEq]
  change 0≤(∫ p in A,U p-V p ∂P) ∧ (∫ p in A,U p-V p ∂P)≤E
  rw [hDiff]
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem hA] with p hp
    exact (hLoss p hp).1
  · calc
      _≤∫ _ in A,E ∂P := by
        apply integral_mono_ae (hU.integrableOn.sub hH.integrableOn) (integrable_const _)
        filter_upwards [ae_restrict_mem hA] with p hp
        exact (hLoss p hp).2
      _=E*(P A).toReal := by simp [integral_const,Measure.real,mul_comm]
      _≤E := mul_le_of_le_one_right hE (by
        have hp : P A≤1 := (measure_mono (subset_univ _)).trans_eq (measure_univ : P univ=1)
        simpa using ENNReal.toReal_mono (by norm_num : (1:ℝ≥0∞)≠∞) hp)

end Caloric.Actual
