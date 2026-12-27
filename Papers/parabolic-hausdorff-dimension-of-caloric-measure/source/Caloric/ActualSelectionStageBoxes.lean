import Caloric.ActualSelectionPhysicalGroups
import Caloric.ActualLiteralPropositionTwoRows

/-! Actual finite-stage law from Proposition 2, including its
physical location, restricted before time seven. The spatial labels
are the true digit-prefix groups. Their conditional TIME marginal
only has the canonical RN density; box masses require no spatial
Lebesgue density. This gives the exact source box energy inequality. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BigOperators Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real
set_option maxHeartbeats 1400000

variable {Z E:Type*}[MeasurableSpace Z][MeasurableSpace E][Fintype E][MeasurableSingletonClass E]

theorem actual_selection_measure_box_energy_le (μ:Measure Z)(x:Z→ℤ)(t:Z→ℝ)(e:Z→E)
    (hx:Measurable x)(ht:Measurable t)(he:Measurable e)(S:ℤ→Finset E)(M:ℕ)
    (hSupp:∀ᵐz∂μ,e z∈S (x z))(hCard:∀u,(S u).card≤M)
    (f:E→ℝ→ℝ≥0∞)(hf:∀j,Measurable (f j))
    (hDensity:∀j V,MeasurableSet V→μ {z|t z∈V∧e z=j}≤∫⁻s in V,f j s)
    {R:ℝ}(hR:0<R){q:ℝ}(hq:1<q):
    (∑'i:ℤ×ℤ,(μ (selectionBoxEvent x t R i.1 i.2))^q)≤
      (M:ℝ≥0∞)^(q-1)*(ENNReal.ofReal (R^2))^(q-1)*(∑j,∫⁻s,(f j s)^q) := by
  apply actual_selection_box_table (fun u k j=>μ (selectionLabelEvent x t e R u k j))
    (fun u k=>μ (selectionBoxEvent x t R u k)) S M hCard
    (actual_selection_mass_split μ x t e hx ht he R S hSupp) f hf hR _ hq
  intro k j
  rw [actual_selection_space_partition μ x t e hx ht he R k j]
  exact hDensity j _ (selectionTimeBin_measurable R k)

def selectionSpatialReport (z:ℝ×ℝ):SpaceTime 1:=(renewalScalarPoint z.2,timeMake z.1)

lemma selectionSpatialReport_measurable:Measurable selectionSpatialReport:=
  (renewalScalarPoint_continuous.measurable.comp measurable_snd).prodMk
    (continuous_timeMake.measurable.comp measurable_fst)

def actualSelectionStageMeasure (M:ℕ)(hM:19≤M)(η:Measure (SpaceTime 1))[IsFiniteMeasure η]
    (k:ℕ)(w:RenewalFamily k):Measure (SpaceTime 1):=
  Measure.map selectionSpatialReport ((literalSourceStageKernel M hM η k w).restrict
    {z:ℝ×ℝ|z.1<7})

lemma actualSelectionStageMeasure_support (M:ℕ)(hM:19≤M)(η:Measure (SpaceTime 1))[IsFiniteMeasure η]
    (k:ℕ)(w:RenewalFamily k):
    ∀ᵐz∂actualSelectionStageMeasure M hM η k w,z.1∈renewalPhysicalCantor (contractRho M):=by
  have hρ:0<contractRho M:=(sourceListRho_bounds hM).1
  have hρ1:contractRho M<1:=by have h:=(sourceListRho_bounds hM).2.1;norm_num at h;linarith
  have hC:=(renewalPhysicalCantor_compact hρ.le hρ1).isClosed
  have hB:0<2*sourceListK M:=by have:=sourceListK_ge16 hM;omega
  have hS:=actualLiteralStageKernel_support hB (by norm_num:0<(1:ℝ≥0)) hC η k w
  unfold actualSelectionStageMeasure
  apply (ae_map_iff selectionSpatialReport_measurable.aemeasurable (measurable_fst hC.measurableSet)).mpr
  filter_upwards [ae_mono (Measure.restrict_le_self) hS] with v hv
  exact hv

theorem actualSelectionStage_box_energy (M:ℕ)(hM:19≤M)(η:Measure (SpaceTime 1))[IsFiniteMeasure η]
    {k:ℕ}(hk:0<k)(w:RenewalFamily k)
    (hAC:(literalSourceStageKernel M hM η k).fst w≪(volume:Measure ℝ))
    {R q:ℝ}(hR:(contractRho M)^(k-1)≤R)(hq:1<q):
    (∑'i:SelectionGridIndex,(actualSelectionStageMeasure M hM η k w (selectionGridBox R i))^q)≤
      (ENNReal.ofReal (8*R/(((1/2:ℝ)^18)*(contractRho M)^(k-1))))^(q-1)*
      (ENNReal.ofReal (R^2))^(q-1)*
        actualGroupTimeEnergy (actualLocationLabelKernel (literalSourceStageKernel M hM η k)
          (renewalPhysicalCantorLabel (k:=k) (contractRho M) (renewalYoungestLength (2*sourceListK M) 1 (k-1)))) w q:=by
  let ρ:=contractRho M
  let ell:=ρ^(k-1)
  let d:=renewalYoungestLength (2*sourceListK M) 1 (k-1)
  let label:ℝ→Fin k→Bool:=renewalPhysicalCantorLabel ρ d
  let κ:=literalSourceStageKernel M hM η k
  let K:=actualLocationLabelKernel κ label
  let ν:=actualSelectionStageMeasure M hM η k w
  let S:=actualSelectionPhysicalGroups (k:=k) ρ R
  let B:=⌊8*R/(((1/2:ℝ)^18)*ell)⌋₊
  obtain ⟨hρ,hρs,_⟩:=sourceListRho_bounds hM
  have hρ3:ρ≤1/3:=by unfold ρ;norm_num at hρs;linarith
  have hell:0<ell:=pow_pos hρ _
  have hR0:0<R:=hell.trans_le hR
  have hd:√(d:ℝ)=ell:=by unfold d ell ρ;rw [sourceListB_eq (by omega:1≤M)];exact renewalSourceYoungestSqrt M (k-1)
  have hL:Measurable label:=renewalPhysicalCantorLabel_measurable hρ hρ3 d
  let f(i:Fin k→Bool)(t:ℝ):ℝ≥0∞:=actualLabelTimeDensity K (w,t,i)
  have hf(i:Fin k→Bool):Measurable (f i):=
    (actualLabelTimeDensity_measurable K).comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))
  have hK:K.fst w≪(volume:Measure ℝ):=by rw [actualLocationLabelKernel_time_marginal κ label hL];exact hAC
  have hSupp:∀ᵐz∂ν,label (z.1 0)∈S ⌊z.1 0/R⌋:=by
    filter_upwards [actualSelectionStageMeasure_support M hM η k w] with z hz
    obtain ⟨i,hi⟩:=mem_iUnion.mp (by rwa [←renewalPhysicalCantor_partition (k:=k) ρ] :z.1∈⋃i:Fin k→Bool,renewalPhysicalCantorGroup ρ i)
    have hLabel:label (z.1 0)=i:=renewalPhysicalCantorLabel_eq hρ hρ3 hd i (by rwa [renewalScalarPoint_coord_inverse])
    rw [hLabel]
    exact actualSelectionPhysicalGroups_mem hi
  have hCard:∀u,(S u).card≤B:=actualSelectionPhysicalGroups_card_floor hk hρ hρs hR
  have hCoord:Measurable (fun z:SpaceTime 1=>z.1 0):=
    (PiLp.continuous_apply 2 (fun _:Fin 1=>ℝ) 0).measurable.comp measurable_fst
  have hDensity(i:Fin k→Bool)(V:Set ℝ)(hV:MeasurableSet V):
      ν {z|timeValue z.2∈V∧label (z.1 0)=i}≤∫⁻t in V,f i t:=by
    have hE:MeasurableSet {z:SpaceTime 1|timeValue z.2∈V∧label (z.1 0)=i}:=
      ((continuous_timeValue.measurable.comp measurable_snd) hV).inter
        (measurableSet_eq_fun (hL.comp hCoord) measurable_const)
    unfold ν actualSelectionStageMeasure
    rw [Measure.map_apply selectionSpatialReport_measurable hE]
    have hle:((κ w).restrict {z:ℝ×ℝ|z.1<7})
        (selectionSpatialReport ⁻¹' {z|timeValue z.2∈V∧label (z.1 0)=i})≤
        κ w (selectionSpatialReport ⁻¹' {z|timeValue z.2∈V∧label (z.1 0)=i}):=Measure.restrict_le_self _
    apply hle.trans_eq
    change κ w {z|z.1∈V∧label z.2=i}=_
    calc
      _=K w (V×ˢ {i}):=by
        unfold K actualLocationLabelKernel
        have hF:Measurable (fun z:ℝ×ℝ=>(z.1,label z.2)):=measurable_fst.prodMk (hL.comp measurable_snd)
        rw [Kernel.map_apply' _ hF _ (hV.prod (measurableSet_singleton i))]
        try rfl
      _=actualLabelTimeKernel K i w V:=(actualLabelTimeKernel_set K i w hV).symm
      _=_:=by rw [actualLabelTimeDensity_slice K w hK i,withDensity_apply _ hV]
  have hX:Measurable (fun z:SpaceTime 1=>⌊z.1 0/R⌋):=(selectionGridIndex_measurable R).fst
  have hT:Measurable (fun z:SpaceTime 1=>timeValue z.2):=continuous_timeValue.measurable.comp measurable_snd
  have hY:Measurable (fun z:SpaceTime 1=>label (z.1 0)):=hL.comp hCoord
  simp_rw [selectionGridBox_event hR0]
  have hE:=actual_selection_measure_box_energy_le ν _ _ _ hX hT hY S B hSupp hCard f hf hDensity hR0 hq
  apply hE.trans
  have hSum:(∑i:Fin k→Bool,∫⁻t,(f i t)^q)=actualGroupTimeEnergy K w q:=by
    unfold actualGroupTimeEnergy
    let G:ℝ×(Fin k→Bool)→ℝ≥0∞:=fun z=>actualLabelTimeDensity K (w,z)^q
    have hG:Measurable G:=((actualLabelTimeDensity_measurable K).comp (measurable_const.prodMk measurable_id)).pow_const q
    change _=∫⁻z,G z∂(volume:Measure ℝ).prod Measure.count
    rw [lintegral_prod_symm' _ hG,lintegral_count,tsum_fintype]
  rw [hSum]
  have hB:((B:ℕ):ℝ)≤8*R/(((1/2:ℝ)^18)*ell):=Nat.floor_le (by positivity)
  have hBC:(B:ℝ≥0∞)≤ENNReal.ofReal (8*R/(((1/2:ℝ)^18)*ell)):=by
    rw [←ENNReal.ofReal_natCast];exact ENNReal.ofReal_le_ofReal hB
  exact mul_le_mul_left (mul_le_mul_left (ENNReal.rpow_le_rpow hBC (by linarith)) _) _

end Caloric.Actual
