import Caloric.ActualRenewalAcceptedRun
import Caloric.ActualGeometricSubkernel

/-! Genuine complete first-run RELEASE budget after newest clock
is fixed. The actual accepted-exit time is used throughout. We
integrate its pathwise split with the actual selected-release
whole-future law, and iterate the concrete bounded subkernel.
The remainder vanishes by its actual geometric survival measure;
no unproved finite expected number of releases is substituted for
a pathwise or probabilistic statement. All draft until compiled. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BigOperators
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function
set_option maxHeartbeats 800000

/-- Actual Laplace defect, on the live carrier only. Non-live
spatial starts outside C are not part of the source input. -/
def renewalLiveRunDefect (C:Set (Spatial 1))(w:RenewalPhase)(v:ℝ)
    (z:RenewalReleaseSample):ℝ≥0∞:=
  {z:RenewalReleaseSample|z.1∈renewalReleaseLive C w}.indicator
    (fun z=>ENNReal.ofReal (laplaceDefect (1/v) (renewalAcceptedRunTime C w z))) z

theorem renewalLiveRunDefect_measurable {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase)(v:ℝ):Measurable (renewalLiveRunDefect C w v):=
  ((ENNReal.measurable_ofReal.comp (laplaceDefect_measurable _)).comp
    (renewalAcceptedRunTime_measurable hC w)).indicator
      (measurable_fst (renewalReleaseLive_measurable hC w))

def renewalLiveLegDefect (C:Set (Spatial 1))(w:RenewalPhase)(v:ℝ)
    (z:RenewalReleaseSample):ℝ≥0∞:=
  {z:RenewalReleaseSample|z.1∈renewalReleaseLive C w}.indicator
    (fun z=>ENNReal.ofReal (laplaceDefect (1/v)
      ((renewalStateResidual w z.1:ℝ≥0∞)+renewalStateStaticReturn C w z))) z

theorem renewalLiveLegDefect_measurable {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase)(v:ℝ):Measurable (renewalLiveLegDefect C w v):=
  (ENNReal.measurable_ofReal.comp ((laplaceDefect_measurable _).comp
    ((ENNReal.continuous_coe.measurable.comp ((renewalStateResidual_measurable w).comp measurable_fst)).add
      (renewalStateStaticReturn_measurable hC w)))).indicator
        (measurable_fst (renewalReleaseLive_measurable hC w))

theorem renewalLiveRunDefect_le_one (C:Set (Spatial 1))(w:RenewalPhase)(v:ℝ)
    (z:RenewalReleaseSample):
    renewalLiveRunDefect C w v z≤1:=by
  classical
  unfold renewalLiveRunDefect
  by_cases hz:z.1∈renewalReleaseLive C w
  · rw [indicator_of_mem (show z∈{z:RenewalReleaseSample|z.1∈renewalReleaseLive C w} from hz),←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (laplaceDefect_le_one _ _)
  · rw [indicator_of_notMem (show z∉{z:RenewalReleaseSample|z.1∈renewalReleaseLive C w} from hz)];exact bot_le

/-- Actual pointwise first-step decomposition in ENNReal, with
the next term taken only on the actual continued-release carrier. -/
theorem renewalLiveRunDefect_split {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase)(v:ℝ)(z:RenewalReleaseSample):
    renewalLiveRunDefect C w v z≤renewalLiveLegDefect C w v z+
      (renewalStateContinue C w).indicator
        (fun z=>renewalLiveRunDefect C w v (renewalStateFutureFrame C w z)) z:=by
  classical
  by_cases hz:z.1∈renewalReleaseLive C w
  · rw [renewalLiveRunDefect,renewalLiveLegDefect,indicator_of_mem (show z∈{z:RenewalReleaseSample|z.1∈renewalReleaseLive C w} from hz),indicator_of_mem (show z∈{z:RenewalReleaseSample|z.1∈renewalReleaseLive C w} from hz)]
    have H:=renewalAcceptedRun_discount_split hC hz (1/v)
    have hRest:0≤(renewalStateContinue C w).indicator
        (fun z=>laplaceDefect (1/v) (renewalAcceptedRunTime C w (renewalStateFutureFrame C w z))) z:=by
      by_cases hc:z∈renewalStateContinue C w
      · rw [indicator_of_mem hc];exact laplaceDefect_nonneg _ _
      · rw [indicator_of_notMem hc]
    have hI:
        ENNReal.ofReal ((renewalStateContinue C w).indicator
          (fun z=>laplaceDefect (1/v) (renewalAcceptedRunTime C w (renewalStateFutureFrame C w z))) z)=
        (renewalStateContinue C w).indicator
          (fun z=>renewalLiveRunDefect C w v (renewalStateFutureFrame C w z)) z:=by
      by_cases hc:z∈renewalStateContinue C w
      · rw [indicator_of_mem hc,indicator_of_mem hc,renewalLiveRunDefect,
          indicator_of_mem (show renewalStateFutureFrame C w z∈{q:RenewalReleaseSample|q.1∈renewalReleaseLive C w} from
            renewalStateContinue_next_live hC hc)]
      · rw [indicator_of_notMem hc,indicator_of_notMem hc,ENNReal.ofReal_zero]
    exact (ENNReal.ofReal_le_ofReal H).trans_eq (by
      rw [ENNReal.ofReal_add (laplaceDefect_nonneg _ _) hRest,hI])
  · rw [renewalLiveRunDefect,indicator_of_notMem (show z∉{z:RenewalReleaseSample|z.1∈renewalReleaseLive C w} from hz)]
    exact bot_le

def renewalAcceptedFunctional (C:Set (Spatial 1))(w:RenewalPhase)(v:ℝ)
    (μ:Measure RenewalReleaseState):ℝ≥0∞:=
  ∫⁻z,renewalLiveRunDefect C w v z ∂μ.prod (wienerMeasure 1)

theorem renewalAcceptedFunctional_mass_bound (C:Set (Spatial 1))(w:RenewalPhase)(v:ℝ)
    (μ:Measure RenewalReleaseState):
    renewalAcceptedFunctional C w v μ≤μ univ:=by
  unfold renewalAcceptedFunctional
  calc
    _≤∫⁻_z:RenewalReleaseSample,1∂μ.prod (wienerMeasure 1):=
      lintegral_mono (renewalLiveRunDefect_le_one C w v)
    _=μ univ:=by rw [lintegral_const,one_mul,←univ_prod_univ,Measure.prod_prod,
      show (wienerMeasure 1) univ=1 from measure_univ,mul_one]

/-- True first-step estimate on any state distribution. The
remainder is integrated against the concrete selected-release
subkernel, by its full actual next-state/future product law. -/
theorem renewalAcceptedFunctional_step {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase){v:ℝ}(hv:0<v)(μ:Measure RenewalReleaseState):
    renewalAcceptedFunctional C w v μ≤
      ENNReal.ofReal (v^2+(17/12:ℝ)*v)*μ univ+
      renewalAcceptedFunctional C w v (μ.bind (renewalCompactReleaseKernel C hC w)):=by
  let P:=wienerMeasure 1
  let K:=renewalCompactReleaseKernel C hC w
  let G:=renewalLiveRunDefect C w v
  let L:=renewalLiveLegDefect C w v
  let F:=renewalStateFutureFrame C w
  let E:=renewalStateContinue C w
  have hG:=renewalLiveRunDefect_measurable hC w v
  have hL:=renewalLiveLegDefect_measurable hC w v
  have hF:=renewalStateFutureFrame_measurable hC w
  have hE:=renewalStateContinue_measurable hC w
  have hDef:Measure.map F ((μ.prod P).restrict E)=(μ.bind K).prod P:=
    actual_state_future_bind μ P K (Kernel.measurable K) F hF hE
      (fun s=>renewalCompactReleaseFrame_law hC w s)
  have hLeg: (∫⁻z,L z∂μ.prod P)≤ENNReal.ofReal (v^2+(17/12:ℝ)*v)*μ univ:=by
    rw [lintegral_prod _ hL.aemeasurable]
    have he:∀s:RenewalReleaseState,(∫⁻p,L (s,p) ∂P)=renewalCompactReleaseCost C w v s:=by
      intro s;classical
      by_cases hs:s∈renewalReleaseLive C w
      · simp [P,L,renewalLiveLegDefect,renewalCompactReleaseCost,hs]
      · simp [P,L,renewalLiveLegDefect,renewalCompactReleaseCost,hs]
    rw [show (fun s:RenewalReleaseState=>∫⁻p,L (s,p) ∂P)=renewalCompactReleaseCost C w v from funext he]
    exact (lintegral_mono (renewalCompactReleaseCost_bound hC w hv)).trans_eq (lintegral_const _)
  have hNext:(∫⁻z,E.indicator (G∘F) z ∂μ.prod P)=renewalAcceptedFunctional C w v (μ.bind K):=by
    rw [lintegral_indicator hE]
    change (∫⁻z,G (F z)∂(μ.prod P).restrict E)=∫⁻z,G z∂(μ.bind K).prod P
    rw [←lintegral_map (show Measurable G from hG) (show Measurable F from hF),hDef]
  change (∫⁻z,G z∂μ.prod P)≤_
  calc
    _≤∫⁻z,L z+E.indicator (G∘F) z∂μ.prod P:=
      lintegral_mono (renewalLiveRunDefect_split hC w v)
    _=(∫⁻z,L z∂μ.prod P)+(∫⁻z,E.indicator (G∘F) z∂μ.prod P):=
      lintegral_add_left hL _
    _≤_:=by rw [hNext];exact add_le_add hLeg (le_refl _)

/-- Finite prefix bound with the actual remaining accepted-exit
defect, after n selected releases. This is not an assumed
geometric number of independent trials. -/
theorem renewalAcceptedFunctional_iterate {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase){v:ℝ}(hv:0<v)(μ:Measure RenewalReleaseState):
    ∀n:ℕ,renewalAcceptedFunctional C w v μ≤
      (∑j∈Finset.range n,ENNReal.ofReal (v^2+(17/12:ℝ)*v)*
        (iterateSubkernel (renewalCompactReleaseKernel C hC w) μ j) univ)+
      renewalAcceptedFunctional C w v (iterateSubkernel (renewalCompactReleaseKernel C hC w) μ n):=by
  intro n
  induction n with
  | zero=>simp [iterateSubkernel_zero]
  | succ n ih=>
    rw [Finset.sum_range_succ,add_assoc,iterateSubkernel_succ]
    exact ih.trans (add_le_add (le_refl _)
      (renewalAcceptedFunctional_step hC w hv _))

/-- Genuine release-budget bound for a finite state law, after
fixing the newest clock, from actual path splitting, actual whole
future law, true retry subkernel and true per-release defect. -/
theorem renewalAcceptedFunctional_geometric {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase){v:ℝ}(hv:0<v)(hv1:v≤1)
    (μ:Measure RenewalReleaseState)[IsFiniteMeasure μ]:
    renewalAcceptedFunctional C w v μ≤ENNReal.ofReal (3*v)*μ univ:=by
  let K:=renewalCompactReleaseKernel C hC w
  let B:=ENNReal.ofReal (v^2+(17/12:ℝ)*v)
  let M:=iterateSubkernel K μ
  let P:=B*μ univ*(1-1/7:ℝ≥0∞)⁻¹
  have hMass:∀s,K s univ≤1/7:=renewalCompactReleaseKernel_mass_bound hC w
  have hVisits:(∑' n:ℕ,(M n) univ)≤μ univ*(1-1/7:ℝ≥0∞)⁻¹:=
    actual_subkernel_expected_visits K (Kernel.measurable K) μ hMass
  have hLimit:Tendsto (fun n:ℕ=>(M n) univ) atTop (𝓝 0):=
    actual_subkernel_survival_zero K (Kernel.measurable K) μ (measure_lt_top _ _) (by norm_num) hMass
  have hFinite:∀n:ℕ,renewalAcceptedFunctional C w v μ≤P+(M n) univ:=by
    intro n
    have h:=renewalAcceptedFunctional_iterate hC w hv μ n
    refine h.trans (add_le_add ?_ (renewalAcceptedFunctional_mass_bound C w v (M n)))
    change (∑j∈Finset.range n,B*(M j) univ)≤P
    calc
      _≤∑'j:ℕ,B*(M j) univ:=ENNReal.sum_le_tsum _
      _=B*∑'j:ℕ,(M j) univ:=ENNReal.tsum_mul_left
      _≤P:=by
        unfold P
        rw [mul_assoc]
        exact mul_le_mul_right hVisits _
  have hT:Tendsto (fun n:ℕ=>P+(M n) univ) atTop (𝓝 P):=by
    simpa only [add_zero] using tendsto_const_nhds.add hLimit
  have hR:renewalAcceptedFunctional C w v μ≤P:=ge_of_tendsto hT (Eventually.of_forall hFinite)
  refine hR.trans ?_
  have he:(1-1/7:ℝ≥0∞)⁻¹=7/6:=by
    have h1:(1/7:ℝ≥0∞)=ENNReal.ofReal (1/7:ℝ):=by
      rw [ENNReal.ofReal_div_of_pos (by norm_num:0<(7:ℝ))]
      norm_num
    have h2:(7/6:ℝ≥0∞)=ENNReal.ofReal (7/6:ℝ):=by
      rw [ENNReal.ofReal_div_of_pos (by norm_num:0<(6:ℝ))]
      norm_num
    rw [h1,h2,←ENNReal.ofReal_one,←ENNReal.ofReal_sub _ (by norm_num:0≤(1/7:ℝ)),
      ←ENNReal.ofReal_inv_of_pos (by norm_num:0<(1-1/7:ℝ))]
    norm_num
  have hB:(7/6:ℝ≥0∞)*B≤ENNReal.ofReal (3*v):=by
    unfold B
    rw [show (7/6:ℝ≥0∞)=ENNReal.ofReal (7/6:ℝ) from by norm_num [ENNReal.ofReal_div_of_pos],
      ←ENNReal.ofReal_mul (by norm_num:0≤(7/6:ℝ))]
    exact ENNReal.ofReal_le_ofReal (renewal_first_edge_rational_budget hv.le hv1)
  unfold P
  rw [he,show B*μ univ*(7/6:ℝ≥0∞)=(7/6:ℝ≥0∞)*B*μ univ by ac_rfl]
  exact mul_le_mul_left hB _

/-- Restrict first to the genuine open-start carrier. The actual
first-run defect bound is 3v times its mass, not 3v times the full
incoming mass; averaging the independent newest clock supplies
the paper's additional factor 1/27. -/
theorem renewalAcceptedFunctional_live_bound {C:Set (Spatial 1)}(hC:IsClosed C)
    (w:RenewalPhase){v:ℝ}(hv:0<v)(hv1:v≤1)
    (μ:Measure RenewalReleaseState)[IsFiniteMeasure μ]:
    renewalAcceptedFunctional C w v μ≤ENNReal.ofReal (3*v)*μ (renewalReleaseLive C w):=by
  have he:renewalAcceptedFunctional C w v μ=
      renewalAcceptedFunctional C w v (μ.restrict (renewalReleaseLive C w)):=by
    unfold renewalAcceptedFunctional
    rw [Measure.restrict_prod_eq_prod_univ,←lintegral_indicator
      ((renewalReleaseLive_measurable hC w).prod MeasurableSet.univ)]
    apply lintegral_congr
    intro z
    by_cases hz:z.1∈renewalReleaseLive C w
    · rw [indicator_of_mem (show z∈renewalReleaseLive C w ×ˢ (univ:Set (SpatialPath 1)) from ⟨hz,mem_univ _⟩)]
    · rw [indicator_of_notMem (show z∉renewalReleaseLive C w ×ˢ (univ:Set (SpatialPath 1)) from fun h=>hz h.1),renewalLiveRunDefect,indicator_of_notMem (show z∉{z:RenewalReleaseSample|z.1∈renewalReleaseLive C w} from hz)]
  rw [he]
  have H:=renewalAcceptedFunctional_geometric hC w hv hv1 (μ.restrict (renewalReleaseLive C w))
  rwa [Measure.restrict_apply_univ] at H

end Caloric.Actual
