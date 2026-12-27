import Caloric.ActualStaticPhaseLaw
import Caloric.ActualStaticPhaseCells
import Caloric.ActualSpatialCoverBridge
import Caloric.ActualUnitSurvivorUpper

/-! A fixed-phase literal row estimate against the actual whole-past
unit input. This connects the genuine Markov law and true surviving
measure to the actual Gaussian row bound for every Borel test. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Finset Metric

def unitPhaseRowAction {k:ℕ}(Ω:Set (SpaceTime 1))(U:Set (Spatial 1))
    (a:ℝ)(v:ℝ≥0)(opened:Set ℝ)(κ:(Fin k→ Bool)→ Kernel ℝ (Spatial 1))(g:ℝ→ℝ≥0∞):ℝ≥0∞ :=
  ∑e,∫⁻z,∫⁻p,phaseGroupHitTest Ω U z.1 z.2 (a-z.1).toNNReal v g p∂wienerMeasure 1∂unitInjectionInput a opened (κ e)

lemma staticGroupEnvelope_action_measurable (U:Set (Spatial 1)){g:ℝ→ℝ≥0∞}(hg:Measurable g):
    Measurable (fun y=>∫⁻r,staticGroupEnvelope U y r*g r) := by
  have h:Measurable (fun w:Spatial 1×ℝ=>staticGroupEnvelope U w.1 w.2*g w.2):=
    (staticGroupEnvelope_measurable U).mul (hg.comp measurable_snd)
  exact h.lintegral_prod_right'

/-- The exact whole-past unit injection on a fixed closed phase.
This measurable-state/Fubini inequality does not require a simultaneous
pointwise law for uncountably many different restart times. -/
theorem actual_unit_phase_action_density {k:ℕ}{C U:Set (Spatial 1)}
    (hC:IsCompact C)(hU:MeasurableSet U){Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(hΩc:Ωᶜ.Nonempty)
    (a:ℝ)(v:ℝ≥0)(opened:Set ℝ)(hOpen:MeasurableSet opened)
    (κ:(Fin k→ Bool)→ Kernel ℝ (Spatial 1))[∀e,IsMarkovKernel (κ e)]
    {g:ℝ→ℝ≥0∞}(hg:Measurable g)
    (hPhase:∀t:ℝ≥0,t≤v→∀y:Spatial 1,(y,timeMake (a+(t:ℝ)))∉Ω↔y∈C):
    unitPhaseRowAction Ω U a v opened κ g≤
      ∫⁻r,(∫⁻y,totalUnitSurvivorDensity a opened κ hΩ y*staticGroupEnvelope U y r)*g r := by
  let H (y:Spatial 1):=∫⁻r,staticGroupEnvelope U y r*g r
  have hH:Measurable H:=staticGroupEnvelope_action_measurable U hg
  have hB(e:Fin k→ Bool): (∫⁻z,∫⁻p,phaseGroupHitTest Ω U z.1 z.2 (a-z.1).toNNReal v g p∂wienerMeasure 1∂unitInjectionInput a opened (κ e))≤
      ∫⁻y,unitInjectionDensity a opened (κ e) hΩ y*H y := by
    have hP:∀ᵐz∂unitInjectionInput a opened (κ e),
        (∫⁻p,phaseGroupHitTest Ω U z.1 z.2 (a-z.1).toNNReal v g p∂wienerMeasure 1)≤
          ∫⁻y,H y∂killedPositionLaw .forward Ω (unitInjectionStart a z) := by
      filter_upwards [unitInjectionInput_time_AE a opened hOpen (κ e)] with z hz
      have hE:z.1+((a-z.1).toNNReal:ℝ)=a := by rw [Real.coe_toNNReal _ (sub_nonneg.2 hz.le)];ring
      exact actual_phase_contact_bound hC hΩ hΩc hU z.1 z.2 _ v hg (fun t ht y=>by rw [hE];exact hPhase t ht y)
    apply (lintegral_mono_ae hP).trans_eq
    have hK:Measurable (fun z=>killedPositionLaw .forward Ω (unitInjectionStart a z)):=
      (Kernel.measurable (killedPositionKernel .forward hΩ)).comp (unitInjectionStart_measurable a)
    rw [←Measure.lintegral_bind hK.aemeasurable hH.aemeasurable]
    change (∫⁻y,H y∂unitInjectionSurvivor a opened (κ e) hΩ)=_
    rw [actual_unitInjection_survivor_density a opened hOpen (κ e) hΩ,
      lintegral_withDensity_eq_lintegral_mul _ (unitInjectionDensity_measurable a opened (κ e) hΩ) hH]
    rfl
  unfold unitPhaseRowAction
  apply (sum_le_sum fun e _=>hB e).trans_eq
  rw [←lintegral_finsetSum]
  simp_rw [←Finset.sum_mul]
  change (∫⁻y,totalUnitSurvivorDensity a opened κ hΩ y*(∫⁻r,staticGroupEnvelope U y r*g r))=_
  have hTotal:Measurable (totalUnitSurvivorDensity a opened κ hΩ):=
    Finset.measurable_sum _ (fun e _=>unitInjectionDensity_measurable a opened (κ e) hΩ)
  let F (w:Spatial 1×ℝ):ℝ≥0∞:=totalUnitSurvivorDensity a opened κ hΩ w.1 * staticGroupEnvelope U w.1 w.2*g w.2
  have hF:Measurable F:=((hTotal.comp measurable_fst).mul (staticGroupEnvelope_measurable U)).mul (hg.comp measurable_snd)
  calc
    _=∫⁻y,∫⁻r,F (y,r) := by
      apply lintegral_congr
      intro y;unfold F
      have hY : Measurable (fun r:ℝ=>staticGroupEnvelope U y r*g r) := ((staticGroupEnvelope_measurable U).comp (measurable_const.prodMk measurable_id)).mul hg
      rw [←lintegral_const_mul _ hY]
      apply lintegral_congr;intro r;ac_rfl
    _=∫⁻r,∫⁻y,F (y,r) := by
      rw [←lintegral_prod _ hF.aemeasurable,lintegral_prod_symm _ hF.aemeasurable]
    _=_:=by
      apply lintegral_congr;intro r
      have hY:Measurable (fun y=>totalUnitSurvivorDensity a opened κ hΩ y*staticGroupEnvelope U y r):=hTotal.mul ((staticGroupEnvelope_measurable U).comp (measurable_id.prodMk measurable_const))
      change (∫⁻y,totalUnitSurvivorDensity a opened κ hΩ y*staticGroupEnvelope U y r*g r)=_
      exact lintegral_mul_const (μ:=volume) (g r) hY
  all_goals exact fun e _=>(unitInjectionDensity_measurable a opened (κ e) hΩ).mul hH

/-- Actual fixed-window unit row majorant with a spare factor two.
The whole-past actual survivor law supplies hSource independently
from the actual compact-input survival theorem. -/
theorem actual_unit_phase_row_bound {k:ℕ}(hk:0<k){ρ L:ℝ}
    (hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hL:1≤L)
    {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(hΩc:Ωᶜ.Nonempty)
    (a:ℝ){v:ℝ≥0}(hv:v≤1)(opened:Set ℝ)(hOpen:MeasurableSet opened)
    (κ:(Fin k→ Bool)→ Kernel ℝ (Spatial 1))[∀e,IsMarkovKernel (κ e)]
    (e:Fin k→ Bool){g:ℝ→ℝ≥0∞}(hg:Measurable g)(hSupp:∀r,r∉Ioc (0:ℝ) (v:ℝ)→ g r=0)
    (hPhase:∀t:ℝ≥0,t≤v→∀y:Spatial 1,(y,timeMake (a+(t:ℝ)))∉Ω↔y∈actualRescaledCantor ρ k)
    (hSource:∀ᵐy∂volume,totalUnitSurvivorDensity a opened κ hΩ y≤ENNReal.ofReal
      (2^48*L^2*(1+infDist y (actualRescaledCantor ρ k))^(3/4:ℝ))):
    unitPhaseRowAction Ω (actualSpatialGroup ρ e) a v opened κ g≤
      ∫⁻r,ENNReal.ofReal (2^59*L^2*r^(-9/16:ℝ))*g r := by
  let C:=actualRescaledCantor ρ k
  let U:=actualSpatialGroup ρ e
  have hρ1:ρ<1:=by norm_num at hSmall;linarith
  have hC:IsCompact C:=actualRescaledCantor_compact hρ hρ1
  have hU:IsCompact U:=actualSpatialGroup_compact hρ hρ1 e
  have hUn:U.Nonempty:=actualSpatialGroup_nonempty ρ e
  have hUC:U⊆C:=fun x hx=>mem_iUnion.mpr ⟨e,hx⟩
  have hTotal:Measurable (totalUnitSurvivorDensity a opened κ hΩ):=
    Finset.measurable_sum _ (fun e _=>unitInjectionDensity_measurable a opened (κ e) hΩ)
  apply (actual_unit_phase_action_density hC hU.isClosed.measurableSet hΩ hΩc a v opened hOpen κ hg hPhase).trans
  apply lintegral_mono
  intro r
  by_cases hr:r∈Ioc (0:ℝ) (v:ℝ)
  · have hr1:r≤1:=hr.2.trans (by exact_mod_cast hv)
    obtain ⟨S,_,_,hCard,hCov⟩:=actual_spatial_group_sqrt_cover hk hρ hSmall hr.1 hr1 e
    let t:ℝ≥0:=⟨r,hr.1.le⟩
    exact mul_le_mul' (actual_static_row_from_cover hUC hU hUn (v:=t) hr.1 hr1 S hCov hCard hL hTotal hSource) le_rfl
  · change (∫⁻y,totalUnitSurvivorDensity a opened κ hΩ y*staticGroupEnvelope U y r)*g r≤ENNReal.ofReal (2^59*L^2*r^(-9/16:ℝ))*g r
    rw [hSupp r hr,mul_zero,mul_zero]

end Caloric.Actual
