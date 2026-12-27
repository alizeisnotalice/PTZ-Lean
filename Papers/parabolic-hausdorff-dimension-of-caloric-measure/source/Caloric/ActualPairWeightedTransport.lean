import Caloric.ActualPairContactMarginal

/-! Weighted stationary time-mass transport gives the coefficient in
conditional Jensen for the true endpoint kernel, including the
instantaneous diagonal, arbitrary nonnegative independent input,
and all real exponents q>1. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real

def pairContactWeight (q:ℝ) (side:Bool) (w:RenewalPhase) (z:PairRunSample) : ℝ≥0∞ :=
  if z∈pairRunEvent false side w then (pairPhaseDensity side w (pairRunRecord false w z).1)^(q-1) else 0

lemma pairContactWeight_joint_measurable (q:ℝ) (side:Bool) :
    Measurable (fun v:RenewalPhase×PairRunSample=>pairContactWeight q side v.1 v.2) :=
  Measurable.ite (pairRunEvent_joint_measurable false side)
    (((pairPhaseDensity_measurable side).comp (measurable_fst.prodMk
      (pairRunRecord_joint_measurable false).fst)).pow_const _) measurable_const

lemma pairContactWeight_covariance (q:ℝ) (side:Bool) (w:RenewalPhase) (h s:ℝ) (p:SpatialPath 1) :
    pairContactWeight q side (renewalPhaseShift h w) (s-h,p)=pairContactWeight q side w (s,p) := by
  simp only [pairContactWeight,pairRunEvent,pairRunDuration,pairRunRecord,pairRun,Set.mem_setOf_eq,Prod.fst,Prod.snd]
  simp only [renewalAcceptedRunTime_covariance,renewalAcceptedRecord_covariance,pairPhaseDensity_covariance]
  rw [show h+((renewalAcceptedRecord physicalPair w ((s,pairPoint false),p)).1-h)=
    (renewalAcceptedRecord physicalPair w ((s,pairPoint false),p)).1 by ring]

def pairWeightedJoint (q:ℝ) (side:Bool) (w:RenewalPhase) : Measure (ℝ×ℝ) :=
  (pairJointContact false side w).withDensity (fun z=>(pairPhaseDensity side w z.2)^(q-1))

lemma pairWeightedJoint_integral (q:ℝ) (side:Bool) (w:RenewalPhase) {g:ℝ×ℝ→ℝ≥0∞} (hg:Measurable g) :
    (∫⁻z,g z∂pairWeightedJoint q side w)=
      ∫⁻s,∫⁻p,pairContactWeight q side w (s,p)*g (s,(pairRunRecord false w (s,p)).1)∂wienerMeasure 1 := by
  have hA:Measurable (fun z:ℝ×ℝ=>(pairPhaseDensity side w z.2)^(q-1)):=
    ((pairPhaseDensity_time_measurable w side).comp measurable_snd).pow_const _
  unfold pairWeightedJoint
  rw [lintegral_withDensity_eq_lintegral_mul _ hA hg,pairJointContact_integral false side w (hA.mul hg)]
  apply lintegral_congr
  intro s
  apply lintegral_congr
  intro p
  unfold pairContactWeight
  split_ifs <;> simp

lemma pairWeightedJoint_measurable_eval (q:ℝ) (side:Bool) (E:Set (ℝ×ℝ)) (hE:MeasurableSet E) :
    Measurable (fun w=>pairWeightedJoint q side w E) := by
  let F (v:RenewalPhase×PairRunSample):ℝ×ℝ := (v.2.1,(pairRunRecord false v.1 v.2).1)
  have hF:Measurable F:=measurable_snd.fst.prodMk (pairRunRecord_joint_measurable false).fst
  let g := E.indicator (1:ℝ×ℝ→ℝ≥0∞)
  have hg:Measurable g:=Measurable.indicator measurable_const hE
  let A (v:RenewalPhase×PairRunSample) := pairContactWeight q side v.1 v.2*g (F v)
  have hA:Measurable A := (pairContactWeight_joint_measurable q side).mul (hg.comp hF)
  have he (w):pairWeightedJoint q side w E=∫⁻z,A (w,z)∂(volume.prod (wienerMeasure 1)) := by
    rw [←lintegral_indicator_one hE]
    change (∫⁻z,g z∂pairWeightedJoint q side w)=_
    rw [pairWeightedJoint_integral q side w hg]
    exact (lintegral_prod _ (hA.comp (measurable_const.prodMk measurable_id)).aemeasurable).symm
  simp_rw [he]
  exact hA.lintegral_prod_right'

lemma pairWeightedJoint_covariance (q:ℝ) (side:Bool) (w:RenewalPhase) (h:ℝ) :
    pairWeightedJoint q side (renewalPhaseShift h w)=Measure.map (renewalTranslatePair h) (pairWeightedJoint q side w) := by
  apply Measure.ext_of_lintegral
  intro g hg
  unfold pairWeightedJoint
  rw [lintegral_map hg (renewalTranslatePair_measurable h),pairJointContact_covariance]
  let A(v:RenewalPhase)(z:ℝ×ℝ):ℝ≥0∞:=(pairPhaseDensity side v z.2)^(q-1)
  have hA (v:RenewalPhase):Measurable (A v):=((pairPhaseDensity_time_measurable v side).comp measurable_snd).pow_const _
  let H:=g∘renewalTranslatePair h
  have hH:Measurable H:=hg.comp (renewalTranslatePair_measurable h)
  change (∫⁻z,g z∂(Measure.map (renewalTranslatePair h) (pairJointContact false side w)).withDensity (A (renewalPhaseShift h w)))=
    ∫⁻z,H z∂(pairJointContact false side w).withDensity (A w)
  rw [lintegral_withDensity_eq_lintegral_mul _ (hA _) hg,lintegral_withDensity_eq_lintegral_mul _ (hA w) hH,
    lintegral_map ((hA _).mul hg) (renewalTranslatePair_measurable h)]
  apply lintegral_congr
  intro z
  change A (renewalPhaseShift h w) (renewalTranslatePair h z)*H z=A w z*H z
  unfold A renewalTranslatePair
  rw [pairPhaseDensity_covariance,show h+(z.2-h)=z.2 by ring]

def pairColumn (q:ℝ) (side:Bool) (w:RenewalPhase) (s:ℝ) : ℝ≥0∞ :=
  ∫⁻p,pairContactWeight q side w (s,p)∂wienerMeasure 1

def pairMeanColumn (q:ℝ) (side:Bool) (s:ℝ) : ℝ≥0∞ :=
  ∫⁻w,pairColumn q side w s∂renewalClockMeasure

lemma pairColumn_joint_measurable (q:ℝ) (side:Bool) :
    Measurable (fun z:RenewalPhase×ℝ=>pairColumn q side z.1 z.2) := by
  let F (z:(RenewalPhase×ℝ)×SpatialPath 1):RenewalPhase×PairRunSample:=(z.1.1,(z.1.2,z.2))
  have hF:Measurable F:=measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  exact ((pairContactWeight_joint_measurable q side).comp hF).lintegral_prod_right'

lemma pairColumn_covariance (q:ℝ) (side:Bool) (w:RenewalPhase) (h s:ℝ) :
    pairColumn q side (renewalPhaseShift h w) (s-h)=pairColumn q side w s := by
  unfold pairColumn
  apply lintegral_congr
  exact pairContactWeight_covariance q side w h s

lemma pairMeanColumn_constant (q:ℝ) (side:Bool) (s:ℝ) : pairMeanColumn q side s=pairMeanColumn q side 0 := by
  have he (w):pairColumn q side w s=pairColumn q side (renewalPhaseShift s w) 0 := by
    simpa only [sub_self] using (pairColumn_covariance q side w s s).symm
  unfold pairMeanColumn
  simp_rw [he]
  let F(z:RenewalPhase×ℝ):=pairColumn q side z.1 z.2
  have hF:Measurable F:=pairColumn_joint_measurable q side
  let T(w:RenewalPhase):RenewalPhase×ℝ:=(w,0)
  have hT:Measurable T:=measurable_id.prodMk measurable_const
  let G:=F∘T
  have hG:Measurable G:=hF.comp hT
  change (∫⁻w,G (renewalPhaseShift s w)∂renewalClockMeasure)=∫⁻w,G w∂renewalClockMeasure
  calc
    _=∫⁻w,G w∂Measure.map (renewalPhaseShift s) renewalClockMeasure := (lintegral_map hG (renewalPhaseShift_measurable s)).symm
    _=_ := by rw [renewalClock_stationary]

lemma pairWeightedJoint_send (q:ℝ) (side:Bool) (w:RenewalPhase) :
    pairWeightedJoint q side w (renewalUnitCell 0×ˢ univ)=
      ∫⁻s in renewalUnitCell 0,pairColumn q side w s∂volume := by
  let Y: Set (ℝ×ℝ):=renewalUnitCell 0×ˢ univ
  let g:=Y.indicator (1:ℝ×ℝ→ℝ≥0∞)
  have hY:MeasurableSet Y:=(renewalUnitCell_measurable 0).prod MeasurableSet.univ
  have hg:Measurable g:=Measurable.indicator measurable_const hY
  rw [←lintegral_indicator_one hY]
  change (∫⁻z,g z∂pairWeightedJoint q side w)=_
  rw [pairWeightedJoint_integral q side w hg,←lintegral_indicator (renewalUnitCell_measurable 0)]
  apply lintegral_congr
  intro s
  by_cases h:s∈renewalUnitCell 0
  · rw [indicator_of_mem h]
    unfold pairColumn
    apply lintegral_congr
    intro p
    simp [g,Y,h]
  · rw [indicator_of_notMem h]
    have h0 : (fun p:SpatialPath 1=>pairContactWeight q side w (s,p)*g (s,(pairRunRecord false w (s,p)).1))=(fun _=>0) := by
      funext p;simp [g,Y,h]
    rw [h0,lintegral_zero]

lemma pairWeightedJoint_receive {q:ℝ} (hq:1<q) (side:Bool) (w:RenewalPhase) :
    pairWeightedJoint q side w (univ×ˢ renewalUnitCell 0)=
      ∫⁻t in renewalUnitCell 0,(pairPhaseDensity side w t)^q∂volume := by
  have hM:MeasurableSet (univ×ˢ renewalUnitCell 0:Set (ℝ×ℝ)):=MeasurableSet.univ.prod (renewalUnitCell_measurable 0)
  unfold pairWeightedJoint
  rw [withDensity_apply _ hM,←lintegral_indicator hM]
  let g (t:ℝ):ℝ≥0∞:=(renewalUnitCell 0).indicator (fun t=>(pairPhaseDensity side w t)^(q-1)) t
  have hg:Measurable g:=Measurable.indicator ((pairPhaseDensity_time_measurable w side).pow_const _) (renewalUnitCell_measurable 0)
  have he:(univ×ˢ renewalUnitCell 0:Set (ℝ×ℝ)).indicator (fun z=>(pairPhaseDensity side w z.2)^(q-1))=g∘Prod.snd := by
    funext z
    by_cases h:z.2∈renewalUnitCell 0 <;> simp [g,h]
  rw [he]
  change (∫⁻z,g z.2∂pairJointContact false side w)=_
  rw [pairJointContact_output_integral w side hg]
  unfold pairLabelTimeMeasure
  rw [lintegral_withDensity_eq_lintegral_mul _ (pairPhaseDensity_time_measurable w side) hg,
    ←lintegral_indicator (renewalUnitCell_measurable 0)]
  apply lintegral_congr
  intro t
  change pairPhaseDensity side w t*g t=_
  by_cases h:t∈renewalUnitCell 0
  · rw [indicator_of_mem h,show g t=(pairPhaseDensity side w t)^(q-1) from indicator_of_mem h _]
    let x:=pairPhaseDensity side w t
    change x*x^(q-1)=x^q
    calc
      _=x^(1:ℝ)*x^(q-1) := by rw [ENNReal.rpow_one]
      _=x^((1:ℝ)+(q-1)) := (ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by linarith)).symm
      _=_ := by congr 1; ring
  · rw [indicator_of_notMem h,show g t=0 from indicator_of_notMem h _,mul_zero]

/-- The exact expected weighted column coefficient equals the
stationary q-moment of the genuine output density. -/
theorem actual_pair_mean_column {q:ℝ} (hq:1<q) (side:Bool) (s:ℝ) :
    pairMeanColumn q side s=∫⁻w,(pairPhaseDensity side w 0)^q∂renewalClockMeasure := by
  have hT:=renewal_stationary_time_mass_transport (pairWeightedJoint q side)
    (pairWeightedJoint_measurable_eval q side) (pairWeightedJoint_covariance q side)
  simp_rw [pairWeightedJoint_send,pairWeightedJoint_receive hq] at hT
  rw [pairStationaryMean_cell_integral side q] at hT
  let J:=renewalUnitCell 0
  let A (w:RenewalPhase) (s:ℝ):ℝ≥0∞:=pairColumn q side w s
  have hA:Measurable (uncurry A):=pairColumn_joint_measurable q side
  have he:(∫⁻w,∫⁻s in J,A w s∂volume∂renewalClockMeasure)=pairMeanColumn q side s := by
    have hSwap:(∫⁻w,∫⁻t,A w t∂volume.restrict J∂renewalClockMeasure)=
        ∫⁻t,∫⁻w,A w t∂renewalClockMeasure∂volume.restrict J := by
      calc
        _=∫⁻z,uncurry A z∂renewalClockMeasure.prod (volume.restrict J) := (lintegral_prod _ hA.aemeasurable).symm
        _=_ := lintegral_prod_symm _ hA.aemeasurable
    rw [hSwap]
    change (∫⁻t in J,pairMeanColumn q side t∂volume)=_
    simp_rw [pairMeanColumn_constant]
    rw [lintegral_const,Measure.restrict_apply_univ]
    unfold J renewalUnitCell
    norm_num [Real.volume_Ico]
  rw [←he]
  exact hT

end Caloric.Actual
