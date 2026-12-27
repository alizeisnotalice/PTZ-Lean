import Caloric.ActualPairContactKernel

/-! Actual time marginal and conservation of mean mass. Both time
marginals are derived from the continuous-path contact law. Stationary
transport is applied to the true measure, not an assumed stochastic
matrix or a time-discretization. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real

lemma physicalPair_eq_cases {x:Spatial 1} (h:x∈physicalPair) : x=pairPoint false∨x=pairPoint true := by
  rw [physicalPair_is_two] at h
  simpa using h

lemma pairJointContact_row_unit (w:RenewalPhase) (origin:Bool) (s:ℝ) :
    (∫⁻p,if (s,p)∈pairRunEvent origin false w then (1:ℝ≥0∞) else 0∂wienerMeasure 1)+
      (∫⁻p,if (s,p)∈pairRunEvent origin true w then (1:ℝ≥0∞) else 0∂wienerMeasure 1)=1 := by
  have hMeas (b:Bool) : Measurable (fun p:SpatialPath 1=>
      if (s,p)∈pairRunEvent origin b w then (1:ℝ≥0∞) else 0) :=
    Measurable.ite ((measurable_const.prodMk measurable_id) (pairRunEvent_measurable origin b w))
      measurable_const measurable_const
  rw [←lintegral_add_left (hMeas false)]
  have hAE := renewalAcceptedRun_finite_pair w (s,pairPoint origin)
  have he:(fun p:SpatialPath 1=>(if (s,p)∈pairRunEvent origin false w then (1:ℝ≥0∞) else 0)+
      (if (s,p)∈pairRunEvent origin true w then (1:ℝ≥0∞) else 0))=ᵐ[wienerMeasure 1](fun _=>1) := by
    filter_upwards [hAE] with p hp
    have hr:=physicalPair_eq_cases (renewalAcceptedRecord_in_pair (w:=w) (z:=((s,pairPoint origin),p)) hp)
    unfold pairRunEvent pairRunDuration pairRunRecord pairRun
    simp only [mem_setOf_eq,hp,true_and]
    rcases hr with hr|hr
    · simp [hr,hp,pairPoint_distinct]
    · simp [hr,hp,Ne.symm pairPoint_distinct]
  rw [lintegral_congr_ae he,lintegral_const,measure_univ,mul_one]

lemma actual_weighted_row_sum {P:Type*}[MeasurableSpace P] (μ:Measure P) [SFinite μ]
    (R:Bool→Set (ℝ×P)) (hR:∀b,MeasurableSet (R b))
    (hUnit:∀s:ℝ,(∫⁻p,if (s,p)∈R false then (1:ℝ≥0∞) else 0∂μ)+
      (∫⁻p,if (s,p)∈R true then (1:ℝ≥0∞) else 0∂μ)=1)
    {g:ℝ→ℝ≥0∞} (hg:Measurable g) :
    (∫⁻s,∫⁻p,if (s,p)∈R false then g s else 0∂μ)+
      (∫⁻s,∫⁻p,if (s,p)∈R true then g s else 0∂μ)=∫⁻s,g s := by
  let J(b:Bool)(z:ℝ×P):ℝ≥0∞:=if z∈R b then 1 else 0
  have hJ(b:Bool):Measurable (J b):=Measurable.ite (hR b) measurable_const measurable_const
  let F(b:Bool)(s:ℝ):=∫⁻p,J b (s,p)∂μ
  have hF(b:Bool):Measurable (F b):=(hJ b).lintegral_prod_right'
  have hEq (b:Bool) (s:ℝ) : (∫⁻p,if (s,p)∈R b then g s else 0∂μ)=g s*F b s := by
    let V(p:P):=J b (s,p)
    have hV:Measurable V:=(hJ b).comp (measurable_const.prodMk measurable_id)
    change _=g s*∫⁻p,V p∂μ
    rw [←lintegral_const_mul _ hV]
    apply lintegral_congr
    intro p
    unfold V J
    split_ifs <;> simp
  simp_rw [hEq]
  have hL:Measurable (fun s=>g s*F false s):=hg.mul (hF false)
  rw [←lintegral_add_left hL]
  apply lintegral_congr
  intro s
  rw [←mul_add]
  have hOne:F false s+F true s=1:=hUnit s
  rw [hOne,mul_one]

lemma pairJointContact_row_sum (w:RenewalPhase) (origin:Bool) {g:ℝ→ℝ≥0∞} (hg:Measurable g) :
    (∫⁻z,g z.1∂pairJointContact origin false w)+(∫⁻z,g z.1∂pairJointContact origin true w)=∫⁻s,g s := by
  let G:=g∘(Prod.fst:ℝ×ℝ→ℝ)
  have hG:Measurable G:=hg.comp measurable_fst
  change (∫⁻z,G z∂pairJointContact origin false w)+(∫⁻z,G z∂pairJointContact origin true w)=_
  rw [pairJointContact_integral origin false w hG,pairJointContact_integral origin true w hG]
  let R (b:Bool):=pairRunEvent origin b w
  exact actual_weighted_row_sum (wienerMeasure 1) R
    (pairRunEvent_measurable origin · w) (pairJointContact_row_unit w origin) hg

lemma pairJointContact_output_integral (w:RenewalPhase) (side:Bool)
    {g:ℝ→ℝ≥0∞} (hg:Measurable g) :
    (∫⁻z,g z.2∂pairJointContact false side w)=∫⁻t,g t∂pairLabelTimeMeasure w side := by
  let F (z:RenewalReleaseState):ℝ≥0∞:=if z.2=pairPoint side then g z.1 else 0
  have hF:Measurable F:=Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    (hg.comp measurable_fst) measurable_const
  have hPhysical : (∫⁻z,F z∂renewalFullOutputMeasure physicalPair w pairPureLebesgueInput)=
      ∫⁻z,g z.2∂pairJointContact false side w := by
    unfold renewalFullOutputMeasure
    rw [lintegral_map hF (renewalAcceptedRecord_measurable physicalPair_closed w),
      ←lintegral_indicator (renewalFullFiniteRun_measurable physicalPair_closed w),lintegral_prod]
    · unfold pairPureLebesgueInput
      rw [lintegral_map]
      · let G:=g∘(Prod.snd:ℝ×ℝ→ℝ)
        have hG:Measurable G:=hg.comp measurable_snd
        change _=∫⁻z,G z∂pairJointContact false side w
        rw [pairJointContact_integral false side w hG]
        apply lintegral_congr
        intro s
        apply lintegral_congr
        intro p
        unfold F pairRunEvent pairRunRecord pairRunDuration pairRun
        by_cases h:renewalAcceptedRunTime physicalPair w ((s,pairPoint false),p)≠⊤
        · rw [indicator_of_mem (show ((s,pairPoint false),p)∈renewalFullFiniteRun physicalPair w from h)]
          simp [h,G]
        · rw [indicator_of_notMem (show ((s,pairPoint false),p)∉renewalFullFiniteRun physicalPair w from h)]
          simp [h]
      · exact (((hF.comp (renewalAcceptedRecord_measurable physicalPair_closed w)).indicator
          (renewalFullFiniteRun_measurable physicalPair_closed w))).lintegral_prod_right'
      · exact measurable_id.prodMk measurable_const
    · exact ((hF.comp (renewalAcceptedRecord_measurable physicalPair_closed w)).indicator
        (renewalFullFiniteRun_measurable physicalPair_closed w)).aemeasurable
  rw [←hPhysical,actual_pair_output_time_density w]
  unfold pairPureDensityMeasure
  have hM (b:Bool):Measurable (fun t:ℝ=>(t,pairPoint b)):=measurable_id.prodMk measurable_const
  rw [lintegral_add_measure,lintegral_map hF (hM false),lintegral_map hF (hM true)]
  cases side
  · simp [F,pairPoint_distinct,Ne.symm pairPoint_distinct]
  · simp [F,pairPoint_distinct,Ne.symm pairPoint_distinct]

lemma pairJointContact_snd (w:RenewalPhase) (side:Bool) :
    Measure.map Prod.snd (pairJointContact false side w)=pairLabelTimeMeasure w side := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg measurable_snd]
  exact pairJointContact_output_integral w side hg

lemma pairStationaryMean_at_time (t:ℝ) (side:Bool) {G:ℝ≥0∞→ℝ≥0∞} (hG:Measurable G) :
    (∫⁻w,G (pairPhaseDensity side w t)∂renewalClockMeasure)=
      ∫⁻w,G (pairPhaseDensity side w 0)∂renewalClockMeasure := by
  have he (w:RenewalPhase):pairPhaseDensity side w t=pairPhaseDensity side (renewalPhaseShift t w) 0 := by
    simpa only [add_zero] using (pairPhaseDensity_covariance w t 0 side).symm
  simp_rw [he]
  let H(w:RenewalPhase):=G (pairPhaseDensity side w 0)
  have hH:Measurable H:=hG.comp (pairPhaseDensity_phase_measurable 0 side)
  change (∫⁻w,H (renewalPhaseShift t w)∂renewalClockMeasure)=∫⁻w,H w∂renewalClockMeasure
  calc
    _=∫⁻w,H w∂Measure.map (renewalPhaseShift t) renewalClockMeasure := (lintegral_map hH (renewalPhaseShift_measurable t)).symm
    _=_ := by rw [renewalClock_stationary]

lemma pairStationaryMean_cell_integral (side:Bool) (q:ℝ) :
    (∫⁻w,∫⁻t in renewalUnitCell 0,(pairPhaseDensity side w t)^q∂volume∂renewalClockMeasure)=
      ∫⁻w,(pairPhaseDensity side w 0)^q∂renewalClockMeasure := by
  let J:=renewalUnitCell 0
  let A (w:RenewalPhase) (t:ℝ):ℝ≥0∞:=(pairPhaseDensity side w t)^q
  have hA:Measurable (uncurry A):=(pairPhaseDensity_measurable side).pow_const _
  change (∫⁻w,∫⁻t,A w t∂volume.restrict J∂renewalClockMeasure)=_
  have hSwap:(∫⁻w,∫⁻t,A w t∂volume.restrict J∂renewalClockMeasure)=
      ∫⁻t,∫⁻w,A w t∂renewalClockMeasure∂volume.restrict J := by
    calc
      _=∫⁻z,uncurry A z∂renewalClockMeasure.prod (volume.restrict J) := (lintegral_prod _ hA.aemeasurable).symm
      _=_ := lintegral_prod_symm _ hA.aemeasurable
  rw [hSwap]
  simp_rw [show ∀t:ℝ,(∫⁻w,A w t∂renewalClockMeasure)=∫⁻w,A w 0∂renewalClockMeasure from
    fun t=>pairStationaryMean_at_time t side (measurable_id.pow_const q)]
  rw [lintegral_const,Measure.restrict_apply_univ]
  unfold J renewalUnitCell
  norm_num [Real.volume_Ico]
  rfl

/-- True conserved average mass. No separate stationarity assumption
on the output law: it follows from accepted-contact covariance. -/
theorem actual_pair_mean_mass :
    (∫⁻w,pairPhaseDensity false w 0+pairPhaseDensity true w 0∂renewalClockMeasure)=1 := by
  let Q (w:RenewalPhase):Measure (ℝ×ℝ):=pairJointContact false false w+pairJointContact false true w
  have hQ (E:Set (ℝ×ℝ)) (hE:MeasurableSet E):Measurable (fun w=>Q w E) := by
    simp only [Q,Measure.add_apply]
    exact (pairJointContact_measurable_eval false false E hE).add (pairJointContact_measurable_eval false true E hE)
  have hCov (w:RenewalPhase) (h:ℝ):Q (renewalPhaseShift h w)=Measure.map (renewalTranslatePair h) (Q w) := by
    unfold Q
    rw [pairJointContact_covariance,pairJointContact_covariance,Measure.map_add _ _ (renewalTranslatePair_measurable h)]
  have hT:=renewal_stationary_time_mass_transport Q hQ hCov
  have hSend (w:RenewalPhase):Q w (renewalUnitCell 0×ˢ univ)=1 := by
    let g:= (renewalUnitCell 0).indicator (fun _:ℝ=>(1:ℝ≥0∞))
    have hg:Measurable g:=Measurable.indicator measurable_const (renewalUnitCell_measurable 0)
    let S:=renewalUnitCell 0×ˢ (univ:Set ℝ)
    have hS:MeasurableSet S:=(renewalUnitCell_measurable 0).prod MeasurableSet.univ
    have he: S.indicator (1:ℝ×ℝ→ℝ≥0∞)=g∘Prod.fst := by
      funext p
      by_cases h:p.1∈renewalUnitCell 0 <;> simp [g,S,h]
    unfold Q
    change (pairJointContact false false w+pairJointContact false true w) S=1
    rw [Measure.add_apply,←lintegral_indicator_one hS,←lintegral_indicator_one hS,he]
    change (∫⁻z,g z.1∂pairJointContact false false w)+(∫⁻z,g z.1∂pairJointContact false true w)=1
    rw [pairJointContact_row_sum w false hg]
    change (∫⁻t,(renewalUnitCell 0).indicator (1:ℝ→ℝ≥0∞) t)=1
    rw [lintegral_indicator_one (renewalUnitCell_measurable 0)]
    norm_num [renewalUnitCell,Real.volume_Ico]
  have hReceive (w:RenewalPhase):Q w (univ×ˢ renewalUnitCell 0)=
      (∫⁻t in renewalUnitCell 0,pairPhaseDensity false w t)+(∫⁻t in renewalUnitCell 0,pairPhaseDensity true w t) := by
    unfold Q
    rw [Measure.add_apply]
    have h (b:Bool):pairJointContact false b w (univ×ˢ renewalUnitCell 0)=pairLabelTimeMeasure w b (renewalUnitCell 0) := by
      rw [←pairJointContact_snd,Measure.map_apply measurable_snd (renewalUnitCell_measurable 0)]
      congr 1;ext z;simp
    rw [h false,h true]
    unfold pairLabelTimeMeasure
    rw [withDensity_apply _ (renewalUnitCell_measurable 0),withDensity_apply _ (renewalUnitCell_measurable 0)]
  simp_rw [hSend,hReceive] at hT
  have hOne (b:Bool):(∫⁻w,∫⁻t in renewalUnitCell 0,pairPhaseDensity b w t∂volume∂renewalClockMeasure)=
      ∫⁻w,pairPhaseDensity b w 0∂renewalClockMeasure := by
    simpa only [ENNReal.rpow_one] using pairStationaryMean_cell_integral b 1
  have hM:Measurable (fun w=>∫⁻t in renewalUnitCell 0,pairPhaseDensity false w t∂volume):=
    (pairPhaseDensity_measurable false).lintegral_prod_right'
  rw [lintegral_const,measure_univ,mul_one,lintegral_add_left hM,hOne false,hOne true] at hT
  rw [lintegral_add_left (pairPhaseDensity_phase_measurable 0 false)]
  exact hT.symm

end Caloric.Actual
