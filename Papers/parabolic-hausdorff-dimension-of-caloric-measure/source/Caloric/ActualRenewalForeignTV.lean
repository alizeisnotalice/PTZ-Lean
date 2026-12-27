import Caloric.ActualRenewalForeignBudget
import Caloric.ActualPartialCouplingTV
import Caloric.ActualL8CouplingConstants

/-! Actual first source Lemma8 comparison, fixed incoming time and
point. All comparisons retain time AND spatial mark until the final
measurable label pushforward, and use actual finite-hit sublaws. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Real Filter MeasureTheory ProbabilityTheory Function

def renewalPointOutput (A:Set (Spatial 1))(w:RenewalPhase)(s:RenewalReleaseState):Measure RenewalReleaseState:=
  Measure.map (fun p=>renewalAcceptedRecord A w (s,p))
    ((wienerMeasure 1).restrict {p|renewalAcceptedRunTime A w (s,p)≠⊤})

instance (A:Set (Spatial 1))(w:RenewalPhase)(s:RenewalReleaseState):IsFiniteMeasure (renewalPointOutput A w s):=by
  unfold renewalPointOutput;infer_instance

lemma renewalForeignPointBadMass {A F:Set (Spatial 1)}(hA:IsClosed A)(hF:IsClosed F)(w:RenewalPhase)
    (s:RenewalReleaseState)(hs:s∈renewalReleaseLive A w):
    renewalForeignRunMass A F w (Measure.dirac s)=
      (wienerMeasure 1) {p|renewalAcceptedRunTime (A∪F) w (s,p)<renewalAcceptedRunTime A w (s,p)}:=by
  unfold renewalForeignRunMass
  rw [lintegral_prod _ (renewalForeignRunBad_measurable hA hF w).aemeasurable,
    lintegral_dirac' _ (Measurable.lintegral_prod_right' (renewalForeignRunBad_measurable hA hF w))]
  have hE:MeasurableSet {p:SpatialPath 1|renewalAcceptedRunTime (A∪F) w (s,p)<renewalAcceptedRunTime A w (s,p)}:=
    measurableSet_lt ((renewalAcceptedRunTime_measurable (hA.union hF) w).comp (measurable_const.prodMk measurable_id))
      ((renewalAcceptedRunTime_measurable hA w).comp (measurable_const.prodMk measurable_id))
  have he:(fun p:SpatialPath 1=>renewalForeignRunBad A F w (s,p))=
      {p|renewalAcceptedRunTime (A∪F) w (s,p)<renewalAcceptedRunTime A w (s,p)}.indicator (fun _=>1):=by
    funext p
    unfold renewalForeignRunBad
    by_cases hp:renewalAcceptedRunTime (A∪F) w (s,p)<renewalAcceptedRunTime A w (s,p)
    · rw [indicator_of_mem (show (s,p)∈{z|z.1∈renewalReleaseLive A w∧renewalAcceptedRunTime (A∪F) w z<renewalAcceptedRunTime A w z} from ⟨hs,hp⟩),indicator_of_mem hp]
    · rw [indicator_of_notMem (show (s,p)∉{z|z.1∈renewalReleaseLive A w∧renewalAcceptedRunTime (A∪F) w z<renewalAcceptedRunTime A w z} from fun h=>hp h.2),indicator_of_notMem hp]
  rw [he,lintegral_indicator_const hE,one_mul]

/-- Fixed realized clock: exact finite-hit laws differ only on the
true strict prematurely-accepted-contact event. On equal-time
paths, both the actual time and location records are identical. -/
theorem renewalForeignPointOutput_tv {A F:Set (Spatial 1)}(hA:IsClosed A)(hF:IsClosed F)
    (w:RenewalPhase)(s:RenewalReleaseState)(hx:s.2∈A):
    signedMeasureTV (renewalPointOutput A w s) (renewalPointOutput (A∪F) w s)≤
      2*renewalForeignRunMass A F w (Measure.dirac s):=by
  let P:=wienerMeasure 1
  let T:SpatialPath 1→ℝ≥0∞:=fun p=>renewalAcceptedRunTime A w (s,p)
  let U:SpatialPath 1→ℝ≥0∞:=fun p=>renewalAcceptedRunTime (A∪F) w (s,p)
  let f:SpatialPath 1→RenewalReleaseState:=fun p=>renewalAcceptedRecord A w (s,p)
  let g:SpatialPath 1→RenewalReleaseState:=fun p=>renewalAcceptedRecord (A∪F) w (s,p)
  have hT:Measurable T:=(renewalAcceptedRunTime_measurable hA w).comp (measurable_const.prodMk measurable_id)
  have hU:Measurable U:=(renewalAcceptedRunTime_measurable (hA.union hF) w).comp (measurable_const.prodMk measurable_id)
  have hf:Measurable f:=(renewalAcceptedRecord_measurable hA w).comp (measurable_const.prodMk measurable_id)
  have hg:Measurable g:=(renewalAcceptedRecord_measurable (hA.union hF) w).comp (measurable_const.prodMk measurable_id)
  let D:Set (SpatialPath 1):={p|U p<T p}
  have hD:MeasurableSet D:=measurableSet_lt hU hT
  have hAgree:∀ᵐp∂P.restrict Dᶜ,(T p≠⊤↔U p≠⊤)∧(T p≠⊤→f p=g p):=by
    filter_upwards [ae_restrict_mem (μ:=P) hD.compl] with p hp
    have he:U p=T p:=le_antisymm (renewalAccepted_enlarge hA hF w (s,p)) (le_of_not_gt hp)
    refine ⟨by rw [he],?_⟩
    intro _
    unfold f g renewalAcceptedRecord
    change _ = _
    rw [show renewalAcceptedRunTime (A∪F) w (s,p)=renewalAcceptedRunTime A w (s,p) from he]
  have hTV:=actual_partial_coupled_output_tv P
    ((measurableSet_eq_fun hT measurable_const).compl) ((measurableSet_eq_fun hU measurable_const).compl) hD hf hg hAgree
  change signedMeasureTV (renewalPointOutput A w s) (renewalPointOutput (A∪F) w s)≤2*P D at hTV
  by_cases ho:renewalActualOpenAt s.1 w
  · rw [renewalForeignPointBadMass hA hF w s ⟨hx,ho⟩]
    exact hTV
  · have hAE:∀ᵐp∂P,p∉D:=by
      filter_upwards [wiener_zero_ae (wienerLaw_actual 1)] with p hp
      have h0:=renewalAcceptedRun_zero_if_closed hA (v:=(s,p)) hx ho hp
      change ¬U p<T p
      change T p=0 at h0
      rw [h0];exact not_lt_of_ge zero_le
    have hz:P D=0:=by change P {p|p∈D}=0;simpa only [not_not] using (ae_iff.mp hAE)
    exact hTV.trans (by rw [hz,mul_zero];exact zero_le)

/-- Closed starts do not release. The comparison cost for an open
start has the initial actual residual and a sharp geometric 1/6
budget for later release attempts. -/
theorem renewalForeignPointOutput_phase_bound {A F:Set (Spatial 1)}(hA:IsClosed A)(hF:IsClosed F)
    (w:RenewalPhase)(s:RenewalReleaseState)(hx:s.2∈A){G:ℝ}(hG:0<G)
    (hSep:∀x∈A,∀u∈F,G≤|u 0-x 0|):
    signedMeasureTV (renewalPointOutput A w s) (renewalPointOutput (A∪F) w s)≤
      {w|renewalActualOpenAt s.1 w}.indicator
        (fun w=>ENNReal.ofReal (4*(√(renewalResidualOpen s.1 w)+1/6)/(√π*G))) w:=by
  have hT:=renewalForeignPointOutput_tv hA hF w s hx
  classical
  by_cases ho:renewalActualOpenAt s.1 w
  · have hB:=renewalForeignRunMass_geometric hA hF w hG hSep (Measure.dirac s)
    rw [lintegral_dirac' _ (renewalForeignStateLegBound_measurable hA w G),show (Measure.dirac s) univ=1 from measure_univ] at hB
    simp only [mem_univ,indicator_of_mem, mul_one] at hB
    have hLive:s∈renewalReleaseLive A w:=⟨hx,ho⟩
    unfold renewalForeignStateLegBound at hB
    rw [indicator_of_mem hLive,renewalStateResidual_exact hLive] at hB
    rw [indicator_of_mem (show w∈{v:RenewalPhase|renewalActualOpenAt s.1 v} from ho)]
    refine hT.trans ((mul_le_mul_right hB (2:ℝ≥0∞)).trans ?_)
    have hOne:(1/6:ℝ≥0∞)=ENNReal.ofReal (1/6:ℝ):=by norm_num [ENNReal.ofReal_div_of_pos]
    have hr:= (renewalResidualOpen_mem s.1 w ho).1
    rw [hOne,←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity),
      ←ENNReal.ofReal_ofNat (n:=2),←ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal;ring_nf;exact le_rfl
  · rw [indicator_of_notMem (show w∉{v:RenewalPhase|renewalActualOpenAt s.1 v} from ho)]
    apply hT.trans
    have hz:renewalForeignRunMass A F w (Measure.dirac s)=0:=by
      unfold renewalForeignRunMass
      rw [lintegral_prod _ (renewalForeignRunBad_measurable hA hF w).aemeasurable,
        lintegral_dirac' _ (Measurable.lintegral_prod_right' (renewalForeignRunBad_measurable hA hF w))]
      have he:(fun p:SpatialPath 1=>renewalForeignRunBad A F w (s,p))=0:=by
        funext p;unfold renewalForeignRunBad
        apply indicator_of_notMem
        intro h;exact ho h.1.2
      rw [he];exact lintegral_zero
    rw [hz,mul_zero]

/-- Original b₁ bound on the mean of the conditional variations,
not the variation of the averaged conditional laws. -/
theorem literal_L8_b1_point_output {A F:Set (Spatial 1)}(hA:IsClosed A)(hF:IsClosed F)
    (s:RenewalReleaseState)(hx:s.2∈A){G:ℝ}(hG:0<G)
    (hSep:∀x∈A,∀u∈F,G≤|u 0-x 0|):
    (∫⁻w,signedMeasureTV (renewalPointOutput A w s) (renewalPointOutput (A∪F) w s)∂renewalClockMeasure)
      ≤ENNReal.ofReal (2/(27*G)):=by
  let f:ℝ→ℝ≥0∞:=fun h=>ENNReal.ofReal (4*(√h+1/6)/(√π*G))
  have hf:Measurable f:=ENNReal.measurable_ofReal.comp (by fun_prop)
  calc
    _≤∫⁻w,{w|renewalActualOpenAt s.1 w}.indicator (fun w=>f (renewalResidualOpen s.1 w)) w∂renewalClockMeasure:=
      lintegral_mono (fun w=>renewalForeignPointOutput_phase_bound hA hF w s hx hG hSep)
    _=(1/27:ℝ≥0∞)*∫⁻h in Ioo (0:ℝ) 1,f h:=renewalResidualOpen_lintegral _ f hf
    _=ENNReal.ofReal (4*(2/3+1/6)/(27*√π*G)):=by
      let g:ℝ→ℝ:=fun h=>4/(√π*G)*(√h+1/6)
      have hI:IntegrableOn g (Ioo (0:ℝ) 1):=(by
        have hC:Continuous g:=by dsimp[g];fun_prop
        exact hC.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      have hN:∀ᵐh∂volume.restrict (Ioo (0:ℝ) 1),0≤g h:=ae_of_all _ (fun h=>by unfold g;positivity)
      have he:∀h,f h=ENNReal.ofReal (g h):=fun h=>by unfold f g;congr 1;ring
      simp_rw [he]
      rw [←ofReal_integral_eq_lintegral_ofReal hI hN,show (1/27:ℝ≥0∞)=ENNReal.ofReal (1/27:ℝ) by norm_num [ENNReal.ofReal_div_of_pos],←ENNReal.ofReal_mul (by norm_num)]
      unfold g
      rw [MeasureTheory.integral_const_mul,integral_add (Real.continuous_sqrt.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self) (integrable_const _),actual_residual_sqrt_integral]
      rw [MeasureTheory.integral_const,measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioo]
      norm_num [smul_eq_mul]
      rw [←ENNReal.ofReal_mul (by norm_num :0≤(1/27:ℝ))]
      congr 1;ring
    _≤_:=ENNReal.ofReal_le_ofReal (actual_L8_b1_strict_constant hG).le

/-- Measurable output labels preserve the b₁ bound, by actual TV
contraction for the time/label pushforward of both physical laws. -/
theorem literal_L8_b1_labels {Y:Type*}[MeasurableSpace Y]
    {A F:Set (Spatial 1)}(hA:IsClosed A)(hF:IsClosed F)(s:RenewalReleaseState)(hx:s.2∈A)
    {G:ℝ}(hG:0<G)(hSep:∀x∈A,∀u∈F,G≤|u 0-x 0|){f:RenewalReleaseState→Y}(hf:Measurable f):
    (∫⁻w,signedMeasureTV (Measure.map f (renewalPointOutput A w s))
        (Measure.map f (renewalPointOutput (A∪F) w s))∂renewalClockMeasure)≤ENNReal.ofReal (2/(27*G)):=by
  exact (lintegral_mono (fun w=>actual_signed_tv_map_contract (renewalPointOutput A w s)
    (renewalPointOutput (A∪F) w s) hf)).trans (literal_L8_b1_point_output hA hF s hx hG hSep)

end Caloric.Actual
