import Caloric.ActualSelectionLimitLaw
import Caloric.ActualSelectionClockMirror
import Caloric.ActualSourceReferenceEndpoints
import Caloric.ActualLiteralPropositionTwo
import Caloric.ActualAllPoleSourceSurvivor
import Caloric.ActualPeriodicCoordinateGauge
import Caloric.ActualPeriodicSourceSeams

/-! Literal source row-II common reflected clock selection and true
compact block reference exhaustion. All original entrances and phase
laws are actual; there is no hypothesis of a high-dimensional domain or
a desired dimension. Source-only until actual verification. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Metric
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def sourceAllPoleCantor:Set (Spatial 1):=renewalPhysicalCantor (contractRho 66)
def sourceAllPoleB:ℕ:=2*sourceListK 66
def sourceAllPoleS:ℝ:=selectionExponent 66 allPoleTheta allPoleGamma
def sourceAllPoleA:ℝ:=selectionLogPower allPoleTheta
def sourceAllPoleBlock (w:IndependentRenewalClocks):Set (SpaceTime 1):=
  actualSourceBlock sourceAllPoleCantor sourceAllPoleB (renewalPhysicalOnsets sourceAllPoleB 1 w)

lemma sourceAllPoleB_pos:0<sourceAllPoleB:=by unfold sourceAllPoleB;have:=sourceListK_ge16 (by norm_num:19≤66);omega
lemma sourceAllPoleRho_pos:0<contractRho 66:=(sourceListRho_bounds (by norm_num:19≤66)).1
lemma sourceAllPoleRho_lt_one:contractRho 66<1:=by
  have h:=(sourceListRho_bounds (by norm_num:19≤66)).2.1
  norm_num at h;linarith
lemma sourceAllPoleC_compact:IsCompact sourceAllPoleCantor:=
  renewalPhysicalCantor_compact sourceAllPoleRho_pos.le sourceAllPoleRho_lt_one
lemma sourceAllPoleC_null:(volume:Measure (Spatial 1)) sourceAllPoleCantor=0:=
  actualPhysicalCantor_null sourceAllPoleRho_pos (sourceListRho_bounds (by norm_num:19≤66)).2.1
lemma sourceAllPoleC_nonempty:sourceAllPoleCantor.Nonempty:=renewalPhysicalCantor_nonempty _
lemma sourceAllPoleS_pos:0<sourceAllPoleS:=by
  unfold sourceAllPoleS
  have h:=selectionExponent_gt_two (M:=66) (θ:=allPoleTheta) (γ:=allPoleGamma) (by norm_num) (by norm_num [allPoleTheta])
    (by norm_num [allPoleGamma,allPoleTheta]) (by norm_num [allPoleGamma,allPoleTheta])
  linarith
lemma sourceAllPoleA_nonneg:0≤sourceAllPoleA:=by unfold sourceAllPoleA selectionLogPower;norm_num [allPoleTheta]

theorem sourceAllPoleBlock_compact (w:IndependentRenewalClocks):IsCompact (sourceAllPoleBlock w):=
  actualSourceBlock_compact sourceAllPoleC_compact _ _

theorem sourceAllPoleBlock_spatial (w:IndependentRenewalClocks):
    ∀z∈sourceAllPoleBlock w,-1/4≤z.1 0∧z.1 0≤0:=by
  intro z hz
  have hx:z.1∈sourceAllPoleCantor:=hz.1.1
  have hx':z.1 0∈absorbingCantor ((1/2:ℝ)^18) (contractRho 66):=
    (renewalScalarPoint_image_coord _ _).mp hx
  exact actualAbsorbingCantor_quarter sourceAllPoleRho_pos.le
    (by have h:=(sourceListRho_bounds (by norm_num:19≤66)).2.1;norm_num at h;linarith) hx'

theorem sourceAllPoleBlock_time (w:IndependentRenewalClocks):
    ∀z∈sourceAllPoleBlock w,0≤timeValue z.2∧timeValue z.2≤7:=fun z hz=>hz.2

theorem sourceAllPoleBlock_static (w:IndependentRenewalClocks):
    actualStaticCarrierDomain sourceAllPoleCantor⊆(sourceAllPoleBlock w)ᶜ:=by
  intro z hz hn
  exact hz hn.1.1

theorem sourceAllPoleBlock_nonempty (w:IndependentRenewalClocks):(sourceAllPoleBlock w).Nonempty:=by
  let B:=sourceAllPoleB
  let b:=renewalPhysicalOnsets B 1 w
  have hK:16≤sourceListK 66:=sourceListK_ge16 (by norm_num)
  have hSep:∀k i j,i<j→26*anchorRad B k≤b k j-b k i:=by
    intro k i j hij
    simpa only [NNReal.coe_one,one_mul,mul_one] using
      renewalPhysicalOnsets_sep sourceAllPoleB_pos (by norm_num:0<(1:ℝ≥0)) w k i j hij
  have h:=actualSourceBlock_anchor hK sourceAllPoleC_compact
    (renewalPhysicalCantor_zero (contractRho 66)) b hSep .forward 0 ⟨by norm_num,by norm_num⟩
  change (1/4096:ℝ≥0∞)≤wienerMeasure 1 {p|exitTime .forward (sourceAllPoleBlock w)ᶜ
    (renewalScalarPoint 0,timeMake 0) p≤5} at h
  have hNE:({p|exitTime .forward (sourceAllPoleBlock w)ᶜ (renewalScalarPoint 0,timeMake 0) p≤5}:Set (SpatialPath 1)).Nonempty:=by
    by_contra he
    have hh:=Set.not_nonempty_iff_eq_empty.mp he
    rw [hh,measure_empty] at h
    norm_num at h
  obtain ⟨p,hp⟩:=hNE
  obtain ⟨t,ht,hHit⟩:∃t≤(5:ℝ≥0),t∈hitTimes .forward (sourceAllPoleBlock w)ᶜ
    (renewalScalarPoint 0,timeMake 0) p:=
    (exitTime_le_iff_hit (sourceAllPoleBlock_compact w).isClosed.isOpen_compl _ _ 5).mp hp
  exact ⟨trajectory .forward (renewalScalarPoint 0,timeMake 0) p t,not_not.mp hHit⟩

def sourceAllPoleReference (w:IndependentRenewalClocks)(c:Clock):Measure (SpaceTime 1):=
  match c with
  | .forward=>actualReferenceHit (sourceAllPoleBlock_compact w).isClosed.isOpen_compl sourceAllPoleCantor
  | .backward=>actualBlockBackwardReference (sourceAllPoleBlock_compact w).isClosed.isOpen_compl sourceAllPoleCantor 7

theorem sourceAllPoleReference_ac (w:IndependentRenewalClocks)(c:Clock)
    {z:SpaceTime 1}(hz:z∉sourceAllPoleBlock w):
    caloricMeasure (wienerMeasure 1) c (sourceAllPoleBlock w)ᶜ z≪sourceAllPoleReference w c:=by
  have hO:=(sourceAllPoleBlock_compact w).isClosed.isOpen_compl
  have hN:((sourceAllPoleBlock w)ᶜ)ᶜ.Nonempty:=by rw [compl_compl];exact sourceAllPoleBlock_nonempty w
  cases c
  · exact actualAllPole_backward_reference_ac sourceAllPoleC_compact.isClosed sourceAllPoleC_nonempty
      sourceAllPoleC_null hO hN (sourceAllPoleBlock_static w) 7
      (fun y hy=>(sourceAllPoleBlock_time w y (not_not.mp hy)).2) hz
  · rw [←actualPhysicalHitKernel_caloric hO z]
    exact actualAllPole_reference_ac sourceAllPoleC_compact.isClosed sourceAllPoleC_nonempty
      sourceAllPoleC_null hO hN (sourceAllPoleBlock_static w)
      (fun y hy=>(sourceAllPoleBlock_time w y (not_not.mp hy)).1) hz

def sourceAllPoleGood (w:IndependentRenewalClocks):Prop:=
  ∃σ:ℕ→Measure (SpaceTime 1),sourceAllPoleReference w .forward≪Measure.sum σ∧
  ∀N,∃C δ:ℝ,0<C∧0<δ∧∀z:SpaceTime 1,∀ r : ℝ, 0 < r → r < δ → 
    σ N (ball z r)≤ENNReal.ofReal (C*sourceGaugeReal sourceAllPoleS sourceAllPoleA r)

theorem sourceAllPoleGood_ae:∀ᵐw∂independentRenewalClockMeasure,sourceAllPoleGood w:=by
  obtain ⟨w₀,_⟩:∃w:RenewalPhase,True:=(ae_of_all renewalClockMeasure (fun _=>True.intro)).exists
  obtain ⟨hProp,hE⟩:=actualLiteralPropTwo_reference w₀
  let η:=literalAllPoleEntrance 66 (by norm_num)
  have hSel:=actual_selection_literal (M:=66) (Or.inr rfl) η w₀
    (θ:=allPoleTheta) (γ:=allPoleGamma) (E₀:=2)
    (by norm_num [allPoleTheta]) (by norm_num [allPoleTheta])
    (by norm_num [allPoleGamma,allPoleTheta]) (by norm_num [allPoleGamma,allPoleTheta])
    (by norm_num) hProp (by simpa using hE.le)
  filter_upwards [hSel] with w hw
  dsimp only at hw
  have hΩ:=renewalInfiniteDomain_open sourceAllPoleB 1 w sourceAllPoleC_compact.isClosed
  rw [actualSelectionLimitLaw_eq (B:=2*sourceListK 66) (C:=renewalPhysicalCantor (contractRho 66))
    sourceAllPoleB_pos (by norm_num:0<(1:ℝ≥0)) sourceAllPoleC_compact.isClosed w η] at hw
  obtain ⟨σ,hMon,hDom,hEx,hBall⟩:=hw
  let μ:Measure (SpaceTime 1):=(η.bind (actualPhysicalHitKernel hΩ)).restrict {z|timeValue z.2<7}
  have hAc:μ≪Measure.sum σ:=actualGauge_exhaustion_ac μ σ hEx
  let D:=compactAbsorbingTarget sourceAllPoleCantor sourceAllPoleB 1
    (renewalPhysicalOnsets sourceAllPoleB 1 w) none
  have hD:IsClosed D:=compactAbsorbingTarget_closed sourceAllPoleC_compact.isClosed _ _ _ _
  have hSub:actualStaticCarrierDomain sourceAllPoleCantor⊆Dᶜ:=by
    intro z hz hn
    exact hz hn.1
  have hRef:=actualBlockReference_dominated_before_end hD sourceAllPoleCantor
    sourceAllPoleC_compact.isClosed sourceAllPoleC_null hSub 7
  have hRef':sourceAllPoleReference w .forward≪μ:=by
    change actualReferenceHit (hD.inter (actualTimeBand_closed 0 7)).isOpen_compl
      sourceAllPoleCantor≪μ
    exact hRef
  refine ⟨σ,hRef'.trans hAc,?_⟩
  intro N
  obtain ⟨C,hC,δ,hδ,hB⟩:=hBall N
  exact ⟨C,δ,hC,hδ,hB⟩

theorem sourceAllPoleReference_reflect (w:IndependentRenewalClocks):
    sourceAllPoleReference w .backward=
      Measure.map (actualBlockReflect 7)
      (sourceAllPoleReference (sourceClockMirror sourceAllPoleB 1 w) .forward):=by
  simp only [sourceAllPoleReference]
  rw [actualBlockBackwardReference_reflect]
  have he:actualBlockReflect 7 '' (sourceAllPoleBlock w)ᶜ=
      (sourceAllPoleBlock (sourceClockMirror sourceAllPoleB 1 w))ᶜ:=by
    rw [image_compl_eq (actualBlockReflect_involutive 7).bijective]
    exact congrArg (fun A:Set (SpaceTime 1)=>Aᶜ) (sourceClockMirror_block sourceAllPoleB_pos w sourceAllPoleCantor)
  congr 1
  congr 1

/-- Choose a single actual original row-II clock realization good at
BOTH ends. Exact block reference laws are dominated by sums of actual
retained Frostman pieces, and all exterior poles by those references. -/
theorem actual_source_allpole_selected_block:
    ∃w:IndependentRenewalClocks,∃σ:Clock→ℕ→Measure (SpaceTime 1),
      (∀c,sourceAllPoleReference w c≪Measure.sum (σ c))∧
      ∀c N,∃C δ:ℝ,0<C∧0<δ∧∀z:SpaceTime 1,∀ r : ℝ, 0 < r → r < δ → 
        σ c N (ball z r)≤ENNReal.ofReal (C*sourceGaugeReal sourceAllPoleS sourceAllPoleA r):=by
  let R:=sourceClockMirror sourceAllPoleB 1
  have hMir:=sourceClockMirror_law sourceAllPoleB 1
  have hR:∀ᵐw∂independentRenewalClockMeasure,sourceAllPoleGood (R w):=
    ae_of_ae_map hMir.measurable.aemeasurable (hMir.map_eq.symm▸sourceAllPoleGood_ae)
  obtain ⟨w,hf,hb⟩:∃w,sourceAllPoleGood w∧sourceAllPoleGood (R w):=
    (sourceAllPoleGood_ae.and hR).exists
  obtain ⟨f,hfA,hfB⟩:=hf
  obtain ⟨g,hgA,hgB⟩:=hb
  let T:=actualBlockReflect (n:=1) 7
  let σ:Clock→ℕ→Measure (SpaceTime 1):=fun c=>match c with
    | .forward=>f
    | .backward=>fun N=>Measure.map T (g N)
  refine ⟨w,σ,?_,?_⟩
  · intro c
    cases c
    · rw [sourceAllPoleReference_reflect]
      have h:=actualGauge_map_ac_of_ac (actualBlockReflect_continuous 7).measurable hgA
      rwa [Measure.map_sum (actualBlockReflect_continuous 7).measurable.aemeasurable] at h
    · exact hfA
  · intro c N
    cases c
    · obtain ⟨C,δ,hC,hδ,hB⟩:=hgB N
      exact ⟨C,δ,hC,hδ,actualGauge_map_ball_bound (actualBlockReflect_isometry 7)
        (actualBlockReflect_involutive 7).surjective (g N) hB⟩
    · exact hfB N

end Caloric.Actual
