import Caloric.ActualRestrictedUnitSurvivorUpper
import Caloric.ActualStaticPhaseRow

/-! Actual selected compact group fixed-phase row; the carrier in the
killed law and the output gap is the genuine smaller compact union. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Finset Metric

def restrictedUnitPhaseRowAction {E:Type*}[Fintype E](Ω:Set (SpaceTime 1))(U:Set (Spatial 1))
    (a:ℝ)(v:ℝ≥0)(opened:Set ℝ)(κ:E→Kernel ℝ (Spatial 1))(g:ℝ→ℝ≥0∞):ℝ≥0∞ :=
  ∑e,∫⁻z,∫⁻p,phaseGroupHitTest Ω U z.1 z.2 (a-z.1).toNNReal v g p∂wienerMeasure 1∂unitInjectionInput a opened (κ e)

theorem actual_restricted_unit_phase_action_density {E:Type*}[Fintype E]{C U:Set (Spatial 1)}
    (hC:IsCompact C)(hU:MeasurableSet U){Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(hΩc:Ωᶜ.Nonempty)
    (a:ℝ)(v:ℝ≥0)(opened:Set ℝ)(hOpen:MeasurableSet opened)
    (κ:E→ Kernel ℝ (Spatial 1))[∀e,IsMarkovKernel (κ e)]
    {g:ℝ→ℝ≥0∞}(hg:Measurable g)
    (hPhase:∀t:ℝ≥0,t≤v→∀y:Spatial 1,(y,timeMake (a+(t:ℝ)))∉Ω↔y∈C):
    restrictedUnitPhaseRowAction Ω U a v opened κ g≤
      ∫⁻r,(∫⁻y,restrictedTotalUnitSurvivorDensity a opened κ hΩ y*staticGroupEnvelope U y r)*g r := by
  let H (y:Spatial 1):=∫⁻r,staticGroupEnvelope U y r*g r
  have hH:Measurable H:=staticGroupEnvelope_action_measurable U hg
  have hB(e:E): (∫⁻z,∫⁻p,phaseGroupHitTest Ω U z.1 z.2 (a-z.1).toNNReal v g p∂wienerMeasure 1∂unitInjectionInput a opened (κ e))≤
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
  unfold restrictedUnitPhaseRowAction
  apply (sum_le_sum fun e _=>hB e).trans_eq
  rw [←lintegral_finsetSum]
  simp_rw [←Finset.sum_mul]
  change (∫⁻y,restrictedTotalUnitSurvivorDensity a opened κ hΩ y*(∫⁻r,staticGroupEnvelope U y r*g r))=_
  have hTotal:Measurable (restrictedTotalUnitSurvivorDensity a opened κ hΩ):=
    Finset.measurable_sum _ (fun e _=>unitInjectionDensity_measurable a opened (κ e) hΩ)
  let F (w:Spatial 1×ℝ):ℝ≥0∞:=restrictedTotalUnitSurvivorDensity a opened κ hΩ w.1 * staticGroupEnvelope U w.1 w.2*g w.2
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
      have hY:Measurable (fun y=>restrictedTotalUnitSurvivorDensity a opened κ hΩ y*staticGroupEnvelope U y r):=hTotal.mul ((staticGroupEnvelope_measurable U).comp (measurable_id.prodMk measurable_const))
      change (∫⁻y,restrictedTotalUnitSurvivorDensity a opened κ hΩ y*staticGroupEnvelope U y r*g r)=_
      exact lintegral_mul_const (μ:=volume) (g r) hY
  all_goals exact fun e _=>(unitInjectionDensity_measurable a opened (κ e) hΩ).mul hH

/-- Actual fixed-window unit row majorant with a spare factor two.
The whole-past actual survivor law supplies hSource independently
from the actual compact-input survival theorem. -/
theorem actual_restricted_unit_phase_row_bound {k:ℕ}{E:Type*}[Fintype E]{ρ L:ℝ}(G:ActualRestrictedGroups k ρ E)(hk:0<k)
    (hρ:0<ρ)(hSmall:ρ≤(1/2:ℝ)^8)(hL:1≤L)
    {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(hΩc:Ωᶜ.Nonempty)
    (a:ℝ){v:ℝ≥0}(hv:v≤1)(opened:Set ℝ)(hOpen:MeasurableSet opened)
    (κ:E→Kernel ℝ (Spatial 1))[∀e,IsMarkovKernel (κ e)]
    (e:E){g:ℝ→ℝ≥0∞}(hg:Measurable g)(hSupp:∀r,r∉Ioc (0:ℝ) (v:ℝ)→g r=0)
    (hPhase:∀t:ℝ≥0,t≤v→∀y:Spatial 1,(y,timeMake (a+(t:ℝ)))∉Ω↔y∈G.carrier)
    (hSource:∀ᵐy∂volume,restrictedTotalUnitSurvivorDensity a opened κ hΩ y≤ENNReal.ofReal
      (2^48*L^2*(1+infDist y (G.carrier))^(3/4:ℝ))):
    restrictedUnitPhaseRowAction Ω (G.group e) a v opened κ g≤
      ∫⁻r,ENNReal.ofReal (2^59*L^2*r^(-9/16:ℝ))*g r := by
  let C:=G.carrier
  let U:=G.group e
  have hρ1:ρ<1:=by norm_num at hSmall;linarith
  have hC:IsCompact C:=G.carrier_compact
  have hU:IsCompact U:=G.compact e
  have hUn:U.Nonempty:=G.nonempty e
  have hUC:U⊆C:=G.group_subset_carrier e
  have hTotal:Measurable (restrictedTotalUnitSurvivorDensity a opened κ hΩ):=
    Finset.measurable_sum _ (fun e _=>unitInjectionDensity_measurable a opened (κ e) hΩ)
  apply (actual_restricted_unit_phase_action_density hC hU.isClosed.measurableSet hΩ hΩc a v opened hOpen κ hg hPhase).trans
  apply lintegral_mono
  intro r
  by_cases hr:r∈Ioc (0:ℝ) (v:ℝ)
  · have hr1:r≤1:=hr.2.trans (by exact_mod_cast hv)
    obtain ⟨S,_,_,hCard,hCov⟩:=G.selected_sqrt_cover hk hρ hSmall hr.1 hr1 e
    let t:ℝ≥0:=⟨r,hr.1.le⟩
    exact mul_le_mul' (actual_static_row_from_cover hUC hU hUn (v:=t) hr.1 hr1 S hCov hCard hL hTotal hSource) le_rfl
  · change (∫⁻y,restrictedTotalUnitSurvivorDensity a opened κ hΩ y*staticGroupEnvelope U y r)*g r≤ENNReal.ofReal (2^59*L^2*r^(-9/16:ℝ))*g r
    rw [hSupp r hr,mul_zero,mul_zero]

end Caloric.Actual
