import Caloric.ActualPairWeightedTransport
import Caloric.ActualJointMeasureSlices

/-! Disintegrate the whole actual phase/time contact measure jointly,
not an unproved measurable family of pointwise densities. Each output
unit strip has finite true marginal mass. The resulting density is a
single Borel function on phase × time, for all measurable independent
incoming densities. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real

abbrev PairOutput := RenewalPhase×ℝ
abbrev PairJointSample := RenewalPhase×PairRunSample

def pairOutputReference : Measure PairOutput := renewalClockMeasure.prod volume

def pairGlobalRowDensity (side:Bool) (y:PairOutput) : ℝ≥0∞ := pairPhaseDensity side y.1 y.2

def pairGlobalRecord (origin:Bool) (v:PairJointSample) : PairOutput×ℝ :=
  ((v.1,(pairRunRecord origin v.1 v.2).1),v.2.1)

def pairGlobalJoint (origin dest:Bool) : Measure (PairOutput×ℝ) :=
  Measure.map (pairGlobalRecord origin)
    ((renewalClockMeasure.prod (volume.prod (wienerMeasure 1))).restrict
      {v|v.2∈pairRunEvent origin dest v.1})

lemma pairGlobalRecord_measurable (origin:Bool) : Measurable (pairGlobalRecord origin) :=
  (measurable_fst.prodMk (pairRunRecord_joint_measurable origin).fst).prodMk measurable_snd.fst

lemma pairGlobalJoint_integral (origin dest:Bool) {g:PairOutput×ℝ→ℝ≥0∞} (hg:Measurable g) :
    (∫⁻z,g z∂pairGlobalJoint origin dest)=∫⁻w,∫⁻s,∫⁻p,
      if (s,p)∈pairRunEvent origin dest w then g ((w,(pairRunRecord origin w (s,p)).1),s)
        else 0∂wienerMeasure 1∂volume∂renewalClockMeasure := by
  let F (v:PairJointSample):ℝ≥0∞:={v:PairJointSample|v.2∈pairRunEvent origin dest v.1}.indicator
    (g∘pairGlobalRecord origin) v
  have hF:Measurable F := (hg.comp (pairGlobalRecord_measurable origin)).indicator (pairRunEvent_joint_measurable origin dest)
  unfold pairGlobalJoint
  rw [lintegral_map hg (pairGlobalRecord_measurable origin),←lintegral_indicator (pairRunEvent_joint_measurable origin dest)]
  change (∫⁻a,F a∂renewalClockMeasure.prod (volume.prod (wienerMeasure 1)))=_
  rw [lintegral_prod _ hF.aemeasurable]
  apply lintegral_congr
  intro w
  let T(z:PairRunSample):PairJointSample:=(w,z)
  have hT:Measurable T:=measurable_const.prodMk measurable_id
  let J:=F∘T
  have hJ:Measurable J:=hF.comp hT
  change (∫⁻z,J z∂volume.prod (wienerMeasure 1))=_
  rw [lintegral_prod _ hJ.aemeasurable]
  apply lintegral_congr
  intro s
  apply lintegral_congr
  intro p
  simp [J,T,F,Set.indicator_apply,pairGlobalRecord]

lemma pairGlobalRowDensity_measurable (side:Bool):Measurable (pairGlobalRowDensity side):=
  pairPhaseDensity_measurable side

/-- The actual global row marginal really has the computed density. -/
theorem pairGlobalJoint_row (side:Bool):
    (pairGlobalJoint false side).fst=pairOutputReference.withDensity (pairGlobalRowDensity side) := by
  apply Measure.ext_of_lintegral
  intro g hg
  unfold Measure.fst
  rw [lintegral_map hg measurable_fst]
  let U:=g∘(Prod.fst:PairOutput×ℝ→PairOutput)
  have hU:Measurable U:=hg.comp measurable_fst
  change (∫⁻z,U z∂pairGlobalJoint false side)=_
  rw [pairGlobalJoint_integral false side hU,lintegral_withDensity_eq_lintegral_mul _ (pairGlobalRowDensity_measurable side) hg]
  unfold pairOutputReference
  rw [lintegral_prod _ ((pairGlobalRowDensity_measurable side).mul hg).aemeasurable]
  apply lintegral_congr
  intro w
  let G (t:ℝ):=g (w,t)
  have hG:Measurable G:=hg.comp (measurable_const.prodMk measurable_id)
  let V:=G∘(Prod.snd:ℝ×ℝ→ℝ)
  have hV:Measurable V:=hG.comp measurable_snd
  have hI:=pairJointContact_integral false side w hV
  change (∫⁻z,G z.2∂pairJointContact false side w)=∫⁻s,∫⁻p,if (s,p)∈pairRunEvent false side w then G (pairRunRecord false w (s,p)).1 else 0∂wienerMeasure 1 at hI
  change (∫⁻s,∫⁻p,if (s,p)∈pairRunEvent false side w then G (pairRunRecord false w (s,p)).1 else 0∂wienerMeasure 1)=_
  rw [←hI,pairJointContact_output_integral w side hG]
  unfold pairLabelTimeMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ (pairPhaseDensity_time_measurable w side) hG]
  rfl

lemma pairGlobalRow_cell_bound (side:Bool) (j:ℤ) :
    (pairGlobalJoint false side).fst (univ×ˢ renewalUnitCell j)≤1 := by
  rw [pairGlobalJoint_row side,withDensity_apply _ (MeasurableSet.univ.prod (renewalUnitCell_measurable j))]
  unfold pairOutputReference
  rw [←Measure.prod_restrict,Measure.restrict_univ,lintegral_prod_symm _ (pairGlobalRowDensity_measurable side).aemeasurable]
  have hEq (t:ℝ):(∫⁻w,pairGlobalRowDensity side (w,t)∂renewalClockMeasure)=
      ∫⁻w,pairPhaseDensity side w 0∂renewalClockMeasure := pairStationaryMean_at_time t side measurable_id
  simp_rw [hEq]
  rw [lintegral_const,Measure.restrict_apply_univ]
  have hV:volume (renewalUnitCell j)=1:=by unfold renewalUnitCell;rw [Real.volume_Ico];ring_nf;norm_num
  rw [hV,mul_one]
  calc
    _≤∫⁻w,pairPhaseDensity false w 0+pairPhaseDensity true w 0∂renewalClockMeasure := by
      apply lintegral_mono
      intro w
      cases side <;> exact (by simp)
    _=1:=actual_pair_mean_mass

def pairGlobalSlice (i:ℕ):Set PairOutput := univ×ˢ renewalUnitCell (Equiv.intEquivNat.symm i)

lemma pairGlobalSlice_measurable (i:ℕ):MeasurableSet (pairGlobalSlice i) :=
  MeasurableSet.univ.prod (renewalUnitCell_measurable _)

lemma pairGlobalSlice_disjoint : Pairwise (Disjoint on pairGlobalSlice) := by
  intro i j hij
  change Disjoint (pairGlobalSlice i) (pairGlobalSlice j)
  rw [Set.disjoint_left]
  intro y hi hj
  exact (Set.disjoint_left.mp (renewalUnitCell_disjoint (Equiv.intEquivNat.symm.injective.ne hij))) hi.2 hj.2

lemma pairGlobalSlice_cover:⋃i:ℕ,pairGlobalSlice i=univ := by
  ext y
  simp only [mem_univ,iff_true]
  have h:y.2∈⋃ j:ℤ,renewalUnitCell j:=by rw [renewalUnitCell_partition];trivial
  obtain ⟨j,hj⟩:=mem_iUnion.mp h
  exact mem_iUnion.mpr ⟨Equiv.intEquivNat j,⟨mem_univ _,by simpa [pairGlobalSlice] using hj⟩⟩

instance pairGlobalSlice_finite (side:Bool) (i:ℕ) :
    IsFiniteMeasure (jointOutputSlice (pairGlobalJoint false side) pairGlobalSlice i) :=
  jointOutputSlice_isFinite _ _ pairGlobalSlice_measurable
    (fun j=>ne_top_of_le_ne_top (by norm_num : (1:ℝ≥0∞)≠∞) (pairGlobalRow_cell_bound side _)) i

/-- The Borel physical output density of pure-right independent f. -/
def pairPureAction (side:Bool) (f:ℝ→ℝ≥0∞) : PairOutput→ℝ≥0∞ :=
  jointSlicedAction (pairGlobalJoint false side) pairGlobalSlice (pairGlobalRowDensity side) f

lemma pairPureAction_measurable (side:Bool) {f:ℝ→ℝ≥0∞} (hf:Measurable f) :
    Measurable (pairPureAction side f) := jointSlicedAction_measurable _ _ pairGlobalSlice_measurable
      (pairGlobalRowDensity_measurable side) hf

/-- The actual contact law with input measure f(s)ds, not a model
output or an independently assumed Radon–Nikodym representative. -/
theorem pairPureAction_actual_density (side:Bool) {f:ℝ→ℝ≥0∞} (hf:Measurable f) :
    Measure.map Prod.fst ((pairGlobalJoint false side).withDensity (f∘Prod.snd))=
      pairOutputReference.withDensity (pairPureAction side f) :=
  actual_sliced_joint_density _ _ _ pairGlobalSlice_measurable pairGlobalSlice_disjoint pairGlobalSlice_cover
    (pairGlobalRowDensity_measurable side) (pairGlobalJoint_row side) hf

lemma pairPureContact_actual_integral (origin dest:Bool) {f:ℝ→ℝ≥0∞} (hf:Measurable f)
    {g:PairOutput→ℝ≥0∞} (hg:Measurable g):
    (∫⁻y,g y∂Measure.map Prod.fst ((pairGlobalJoint origin dest).withDensity (f∘Prod.snd)))=
      ∫⁻w,∫⁻s,f s*(∫⁻p,if (s,p)∈pairRunEvent origin dest w
        then g (w,(pairRunRecord origin w (s,p)).1) else 0∂wienerMeasure 1)∂volume∂renewalClockMeasure := by
  rw [lintegral_map hg measurable_fst]
  let U:=f∘(Prod.snd:PairOutput×ℝ→ℝ)
  let V:=g∘(Prod.fst:PairOutput×ℝ→PairOutput)
  have hU:Measurable U:=hf.comp measurable_snd
  have hV:Measurable V:=hg.comp measurable_fst
  change (∫⁻z,V z∂(pairGlobalJoint origin dest).withDensity U)=_
  rw [lintegral_withDensity_eq_lintegral_mul _ hU hV,pairGlobalJoint_integral origin dest (hU.mul hV)]
  apply lintegral_congr
  intro w
  apply lintegral_congr
  intro s
  have hm:Measurable (fun p:SpatialPath 1=>if (s,p)∈pairRunEvent origin dest w
      then g (w,(pairRunRecord origin w (s,p)).1) else 0) := by
    let F (p:SpatialPath 1):PairJointSample:=(w,(s,p))
    have hF:Measurable F:=measurable_const.prodMk (measurable_const.prodMk measurable_id)
    let D(p:SpatialPath 1):PairOutput:=(pairGlobalRecord origin (F p)).1
    have hD:Measurable D:=(pairGlobalRecord_measurable origin).fst.comp hF
    let V0:=g∘D
    have hV0:Measurable V0:=hg.comp hD
    let S:=F⁻¹'{v:PairJointSample|v.2∈pairRunEvent origin dest v.1}
    have hS:MeasurableSet S:=hF (pairRunEvent_joint_measurable origin dest)
    change Measurable (fun p=>if p∈S then V0 p else 0)
    exact Measurable.ite hS hV0 measurable_const
  rw [←lintegral_const_mul _ hm]
  apply lintegral_congr
  intro p
  split_ifs <;> simp [U,V]

lemma pairPure_weighted_energy (side:Bool) {q:ℝ} (hq:1<q) {f:ℝ→ℝ≥0∞} (hf:Measurable f) :
    (∫⁻y,(pairPureAction side f y)^q∂pairOutputReference)≤
      (∫⁻s,(f s)^q) * ∫⁻w,(pairPhaseDensity side w 0)^q∂renewalClockMeasure := by
  apply (actual_sliced_joint_energy _ _ _ pairGlobalSlice_measurable pairGlobalSlice_disjoint pairGlobalSlice_cover
    (pairGlobalRowDensity_measurable side) (pairGlobalJoint_row side) hq hf).trans_eq
  have hG:Measurable (fun z:PairOutput×ℝ=>(pairGlobalRowDensity side z.1)^(q-1)*(f z.2)^q) :=
    (((pairGlobalRowDensity_measurable side).pow_const _).comp measurable_fst).mul
      ((hf.pow_const _).comp measurable_snd)
  rw [pairGlobalJoint_integral false side hG]
  have he (w:RenewalPhase) (s:ℝ):
      (∫⁻p,if (s,p)∈pairRunEvent false side w then
        (pairGlobalRowDensity side (w,(pairRunRecord false w (s,p)).1))^(q-1)*(f s)^q else 0∂wienerMeasure 1)=
        pairColumn q side w s*(f s)^q := by
    let P(v:PairJointSample):=pairContactWeight q side v.1 v.2
    have hP:Measurable P:=pairContactWeight_joint_measurable q side
    let T(p:SpatialPath 1):PairJointSample:=(w,(s,p))
    have hT:Measurable T:=measurable_const.prodMk (measurable_const.prodMk measurable_id)
    let J:=P∘T
    have hJ:Measurable J:=hP.comp hT
    change _=(∫⁻p,J p∂wienerMeasure 1)*(f s)^q
    rw [←lintegral_mul_const _ hJ]
    apply lintegral_congr
    intro p
    simp only [J,P,T,Function.comp_apply,pairContactWeight,pairGlobalRowDensity,Prod.fst,Prod.snd]
    by_cases h:(s,p)∈pairRunEvent false side w <;> simp [h]
  simp_rw [he]
  let A (z:RenewalPhase×ℝ):ℝ≥0∞:=pairColumn q side z.1 z.2*(f z.2)^q
  have hA:Measurable A:=(pairColumn_joint_measurable q side).mul ((hf.pow_const _).comp measurable_snd)
  change (∫⁻w,∫⁻s,A (w,s)∂volume∂renewalClockMeasure)=_
  have hSwap:(∫⁻w,∫⁻s,A (w,s)∂volume∂renewalClockMeasure)=∫⁻s,∫⁻w,A (w,s)∂renewalClockMeasure∂volume := by
    calc
      _=∫⁻z,A z∂renewalClockMeasure.prod volume := (lintegral_prod _ hA.aemeasurable).symm
      _=_ := lintegral_prod_symm _ hA.aemeasurable
  rw [hSwap]
  have hM (s:ℝ) : (∫⁻w,A (w,s)∂renewalClockMeasure)=pairMeanColumn q side s*(f s)^q := by
    let F(z:RenewalPhase×ℝ):=pairColumn q side z.1 z.2
    have hF:Measurable F:=pairColumn_joint_measurable q side
    let T(w:RenewalPhase):RenewalPhase×ℝ:=(w,s)
    have hT:Measurable T:=measurable_id.prodMk measurable_const
    let C := F∘T
    have hC:Measurable C:=hF.comp hT
    change (∫⁻w,C w*(f s)^q∂renewalClockMeasure)=(∫⁻w,C w∂renewalClockMeasure)*(f s)^q
    exact lintegral_mul_const _ hC
  simp_rw [hM,actual_pair_mean_column hq side]
  rw [lintegral_const_mul _ (hf.pow_const _),mul_comm]

end Caloric.Actual
