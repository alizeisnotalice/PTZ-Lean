import Caloric.ActualPairDensityStationary
import Caloric.ActualAnchorLiteralDelay

/-! Real accepted contact kernel dest each endpoint. The full Wiener law
is used (not a scalar free-return surrogate). Every fixed clock
terminates a.s. by the previously verified literal finite-list delay.
Translation of the clock shifts output time and leaves the elapsed
contact duration and actual output label unchanged. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Function

lemma physicalPair_compact : IsCompact physicalPair := by
  rw [physicalPair_is_two]
  exact isCompact_singleton.insert _

lemma physicalPair_nonempty : physicalPair.Nonempty := ⟨pairPoint false,pairPoint_mem false⟩

lemma pairPoint_distinct : pairPoint false≠pairPoint true := by
  intro h
  have hh:=congrArg (fun x:Spatial 1=>x 0) h
  rw [pairPoint_coord,pairPoint_coord] at hh
  unfold pairPointCoord pairRightPoint pairLeftPoint pairWidth at hh
  norm_num at hh

lemma renewalAcceptedRun_finite_pair (w:RenewalPhase) (s:RenewalReleaseState) :
    ∀ᵐ p∂wienerMeasure 1,renewalAcceptedRunTime physicalPair w (s,p)≠⊤ := by
  let u : ℕ→ℤ→ℝ := fun _=>renewalOnset w
  have hSep : ∀ k<1,∀ i j,i<j→26*(1:ℝ)*anchorRad 32 k≤u k j-u k i := by
    intro k hk i j hij
    have hk0:k=0:=by omega
    subst k
    have hg:=palmOnset_gap w.1 hij
    have hd : (1:ℝ)≤(j:ℝ)-i := by exact_mod_cast (show (1:ℤ)≤j-i by omega)
    unfold u renewalOnset anchorRad
    simp only [pow_zero]
    linarith
  have h := (actual_anchor_finite_list (N:=1) (K:=16) (by norm_num) Clock.forward
    (a:=1) (by norm_num) u hSep physicalPair_compact physicalPair_nonempty).2.2 (renewalStateST s)
  have he: (compactAbsorbingTarget physicalPair 32 1 u (some 1))ᶜ=renewalAcceptedDomain physicalPair w := by
    ext z
    unfold compactAbsorbingTarget renewalAcceptedDomain
    change ¬(z.1∈physicalPair∧∀ k:ℕ,k<1→timeValue z.2∉clockOpenWindows (1*anchorRad 32 k) (u k))↔_
    have hE: (∀ k:ℕ,k<1→timeValue z.2∉clockOpenWindows (1*anchorRad 32 k) (u k))↔
        ¬renewalActualOpenAt (timeValue z.2) w := by
      constructor
      · intro hh
        simpa [u,anchorRad,renewalActualOpenAt] using hh 0 (by norm_num)
      · intro hh k hk
        have hk0:k=0:=by omega
        subst k
        simpa [u,anchorRad,renewalActualOpenAt] using hh
    rw [hE,not_and_or,not_not]
    rfl
  change ∀ᵐ p∂wienerMeasure 1,exitTime Clock.forward (compactAbsorbingTarget physicalPair 32 1 u (some 1))ᶜ (renewalStateST s) p≠⊤ at h
  rw [he] at h
  exact h

lemma renewalActualOpenAt_covariance (w:RenewalPhase) (h t:ℝ) :
    renewalActualOpenAt t (renewalPhaseShift h w)↔renewalActualOpenAt (h+t) w := by
  rw [renewalActualOpenAt_age,renewalActualOpenAt_age]
  unfold renewalHistory renewalPastView
  rw [renewalPhaseShift_add]

lemma renewalAcceptedRunTime_covariance (C:Set (Spatial 1)) (w:RenewalPhase)
    (h s:ℝ) (x:Spatial 1) (p:SpatialPath 1) :
    renewalAcceptedRunTime C (renewalPhaseShift h w) ((s-h,x),p)=
      renewalAcceptedRunTime C w ((s,x),p) := by
  unfold renewalAcceptedRunTime exitTime
  have he:hitTimes .forward (renewalAcceptedDomain C (renewalPhaseShift h w)) (renewalStateST (s-h,x)) p=
      hitTimes .forward (renewalAcceptedDomain C w) (renewalStateST (s,x)) p := by
    ext u
    unfold hitTimes trajectory renewalAcceptedDomain renewalStateST
    simp only [mem_setOf_eq, timeValue_make, clockTime]
    rw [renewalActualOpenAt_covariance]
    rw [show h+(s-h+(u:ℝ))=s+(u:ℝ) by ring]
  rw [he]

lemma renewalAcceptedRecord_covariance (C:Set (Spatial 1)) (w:RenewalPhase)
    (h s:ℝ) (x:Spatial 1) (p:SpatialPath 1) :
    renewalAcceptedRecord C (renewalPhaseShift h w) ((s-h,x),p)=
      ((renewalAcceptedRecord C w ((s,x),p)).1-h,(renewalAcceptedRecord C w ((s,x),p)).2) := by
  unfold renewalAcceptedRecord
  rw [renewalAcceptedRunTime_covariance]
  apply Prod.ext
  · simp [trajectory,renewalStateST,clockTime];ring
  · rfl

lemma renewalAcceptedRecord_joint_measurable {C:Set (Spatial 1)} (hC:IsClosed C) :
    Measurable (fun v:RenewalPhase×RenewalReleaseSample=>renewalAcceptedRecord C v.1 v.2) := by
  let τ (v:RenewalPhase×RenewalReleaseSample):=renewalAcceptedRunTime C v.1 v.2
  have hτ:Measurable τ:=renewalAcceptedRunTime_joint_measurable hC
  let F (v:RenewalPhase×RenewalReleaseSample) := trajectory .forward (renewalStateST v.2.1) v.2.2 (τ v).toNNReal
  have hF:Measurable F:=(actual_trajectory_all_continuous .forward).measurable.comp
    (((renewalStateST_measurable.comp measurable_snd.fst).prodMk measurable_snd.snd).prodMk
      (ENNReal.measurable_toNNReal.comp hτ))
  exact (continuous_timeValue.measurable.comp hF.snd).prodMk hF.fst

lemma renewalAcceptedRecord_in_pair {w:RenewalPhase} {z:RenewalReleaseSample}
    (hf:renewalAcceptedRunTime physicalPair w z≠⊤) : (renewalAcceptedRecord physicalPair w z).2∈physicalPair := by
  have h:trajectory .forward (renewalStateST z.1) z.2 (renewalAcceptedRunTime physicalPair w z).toNNReal∉
      renewalAcceptedDomain physicalPair w := (exitTime_isLeast (renewalAcceptedDomain_open physicalPair_closed w) hf).1
  unfold renewalAcceptedDomain at h
  exact not_not.mp (fun hn=>h (Or.inl hn))

abbrev PairRunSample := ℝ×SpatialPath 1

def pairRun (origin:Bool) (z:PairRunSample) : RenewalReleaseSample := ((z.1,pairPoint origin),z.2)

def pairRunDuration (origin:Bool) (w:RenewalPhase) (z:PairRunSample) :=
  renewalAcceptedRunTime physicalPair w (pairRun origin z)

def pairRunRecord (origin:Bool) (w:RenewalPhase) (z:PairRunSample) :=
  renewalAcceptedRecord physicalPair w (pairRun origin z)

def pairRunEvent (origin dest:Bool) (w:RenewalPhase) : Set PairRunSample :=
  {z|pairRunDuration origin w z≠⊤∧(pairRunRecord origin w z).2=pairPoint dest}

lemma pairRun_measurable (origin:Bool) : Measurable (pairRun origin) :=
  (measurable_fst.prodMk measurable_const).prodMk measurable_snd

lemma pairRunDuration_joint_measurable (origin:Bool) :
    Measurable (fun v:RenewalPhase×PairRunSample=>pairRunDuration origin v.1 v.2) := by
  let P(v:RenewalPhase×RenewalReleaseSample):=renewalAcceptedRunTime physicalPair v.1 v.2
  have hP:Measurable P:=renewalAcceptedRunTime_joint_measurable physicalPair_closed
  let T(v:RenewalPhase×PairRunSample):RenewalPhase×RenewalReleaseSample:=(v.1,pairRun origin v.2)
  have hT:Measurable T:=measurable_fst.prodMk ((pairRun_measurable origin).comp measurable_snd)
  change Measurable (P∘T)
  exact hP.comp hT

lemma pairRunRecord_joint_measurable (origin:Bool) :
    Measurable (fun v:RenewalPhase×PairRunSample=>pairRunRecord origin v.1 v.2) := by
  let P(v:RenewalPhase×RenewalReleaseSample):=renewalAcceptedRecord physicalPair v.1 v.2
  have hP:Measurable P:=renewalAcceptedRecord_joint_measurable physicalPair_closed
  let T(v:RenewalPhase×PairRunSample):RenewalPhase×RenewalReleaseSample:=(v.1,pairRun origin v.2)
  have hT:Measurable T:=measurable_fst.prodMk ((pairRun_measurable origin).comp measurable_snd)
  change Measurable (P∘T)
  exact hP.comp hT

lemma pairRunRecord_fixed_measurable (origin:Bool) (w:RenewalPhase) : Measurable (pairRunRecord origin w) := by
  let P(v:RenewalPhase×PairRunSample):=pairRunRecord origin v.1 v.2
  have hP:Measurable P:=pairRunRecord_joint_measurable origin
  let T(z:PairRunSample):RenewalPhase×PairRunSample:=(w,z)
  have hT:Measurable T:=measurable_const.prodMk measurable_id
  change Measurable (P∘T)
  exact hP.comp hT

lemma pairRunEvent_joint_measurable (origin dest:Bool) :
    MeasurableSet {v:RenewalPhase×PairRunSample|v.2∈pairRunEvent origin dest v.1} :=
  (measurableSet_eq_fun (pairRunDuration_joint_measurable origin) measurable_const).compl.inter
    (measurableSet_eq_fun (pairRunRecord_joint_measurable origin).snd measurable_const)

lemma pairRunEvent_measurable (origin dest:Bool) (w:RenewalPhase) :
    MeasurableSet (pairRunEvent origin dest w) :=
  (measurable_const.prodMk measurable_id) (pairRunEvent_joint_measurable origin dest)

/-- Genuine input/output time joint transport (for fixed starting
label) including any atom on its closed-start diagonal. -/
def pairJointContact (origin dest:Bool) (w:RenewalPhase) : Measure (ℝ×ℝ) :=
  Measure.map (fun z:PairRunSample=>(z.1,(pairRunRecord origin w z).1))
    ((volume.prod (wienerMeasure 1)).restrict (pairRunEvent origin dest w))

lemma pairJointContact_integral (origin dest:Bool) (w:RenewalPhase) {g:ℝ×ℝ→ℝ≥0∞} (hg:Measurable g) :
    (∫⁻z,g z∂pairJointContact origin dest w)=∫⁻s,∫⁻p,
      if (s,p)∈pairRunEvent origin dest w then g (s,(pairRunRecord origin w (s,p)).1) else 0∂wienerMeasure 1 := by
  let F (z:PairRunSample):ℝ×ℝ:=(z.1,(pairRunRecord origin w z).1)
  have hF:Measurable F:=measurable_fst.prodMk (pairRunRecord_fixed_measurable origin w).fst
  change (∫⁻z,g z∂Measure.map F ((volume.prod (wienerMeasure 1)).restrict (pairRunEvent origin dest w)))=_
  rw [lintegral_map hg hF]
  let H:=g∘F
  have hH:Measurable H:=hg.comp hF
  change (∫⁻z,H z∂(volume.prod (wienerMeasure 1)).restrict (pairRunEvent origin dest w))=_
  rw [←lintegral_indicator (pairRunEvent_measurable origin dest w),
    lintegral_prod _ (hH.indicator (pairRunEvent_measurable origin dest w)).aemeasurable]
  apply lintegral_congr
  intro s
  apply lintegral_congr
  intro p
  simp [Set.indicator_apply,H,F]

lemma pairJointContact_measurable_eval (origin dest:Bool) (E:Set (ℝ×ℝ)) (hE:MeasurableSet E) :
    Measurable (fun w=>pairJointContact origin dest w E) := by
  let F (v:RenewalPhase×PairRunSample):ℝ×ℝ:=(v.2.1,(pairRunRecord origin v.1 v.2).1)
  have hF:Measurable F:=measurable_snd.fst.prodMk (pairRunRecord_joint_measurable origin).fst
  let G (v:RenewalPhase×PairRunSample):ℝ≥0∞:=
    if v.2∈pairRunEvent origin dest v.1∧F v∈E then 1 else 0
  have hG:Measurable G:=Measurable.ite ((pairRunEvent_joint_measurable origin dest).inter (hF hE))
    measurable_const measurable_const
  have hEq (w:RenewalPhase):pairJointContact origin dest w E=
      ∫⁻z,G (w,z)∂(volume.prod (wienerMeasure 1)) := by
    let T(z:PairRunSample):RenewalPhase×PairRunSample:=(w,z)
    have hT:Measurable T:=measurable_const.prodMk measurable_id
    let F0:=F∘T
    have hF0:Measurable F0:=hF.comp hT
    change (Measure.map F0 ((volume.prod (wienerMeasure 1)).restrict (pairRunEvent origin dest w))) E=_
    have hS:MeasurableSet (F0⁻¹' E∩pairRunEvent origin dest w):=(hF0 hE).inter (pairRunEvent_measurable origin dest w)
    rw [Measure.map_apply hF0 hE,Measure.restrict_apply (hF0 hE),←lintegral_indicator_one hS]
    apply lintegral_congr
    intro z
    have hh:z∈(F0⁻¹' E∩pairRunEvent origin dest w)↔z∈pairRunEvent origin dest w∧F (w,z)∈E := by
      change F (w,z)∈E∧z∈pairRunEvent origin dest w↔_
      exact and_comm
    simp [Set.indicator_apply,hh,G]
  simp_rw [hEq]
  exact hG.lintegral_prod_right'

/-- Time-shift covariance of each genuine endpoint contact measure. -/
theorem pairJointContact_covariance (origin dest:Bool) (w:RenewalPhase) (h:ℝ) :
    pairJointContact origin dest (renewalPhaseShift h w)=Measure.map (renewalTranslatePair h) (pairJointContact origin dest w) := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg (renewalTranslatePair_measurable h)]
  let H:=g∘renewalTranslatePair h
  have hH:Measurable H:=hg.comp (renewalTranslatePair_measurable h)
  change (∫⁻z,g z∂pairJointContact origin dest (renewalPhaseShift h w))=∫⁻z,H z∂pairJointContact origin dest w
  rw [pairJointContact_integral origin dest _ hg,pairJointContact_integral origin dest w hH]
  let A (s:ℝ):=∫⁻p,if (s,p)∈pairRunEvent origin dest (renewalPhaseShift h w)
    then g (s,(pairRunRecord origin (renewalPhaseShift h w) (s,p)).1) else 0∂wienerMeasure 1
  have hA:Measurable A := by
    let F (z:PairRunSample):ℝ×ℝ:=(z.1,(pairRunRecord origin (renewalPhaseShift h w) z).1)
    have hF:Measurable F:=measurable_fst.prodMk (pairRunRecord_fixed_measurable origin (renewalPhaseShift h w)).fst
    let J:=g∘F
    have hJ:Measurable J:=hg.comp hF
    change Measurable (fun s=>∫⁻p,(pairRunEvent origin dest (renewalPhaseShift h w)).indicator J (s,p)∂wienerMeasure 1)
    exact (hJ.indicator (pairRunEvent_measurable origin dest _)).lintegral_prod_right' 
  have hMP:MeasurePreserving (fun s:ℝ=>s-h) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right (volume:Measure ℝ) (-h)
  change (∫⁻s,A s)=_
  have hChange:(∫⁻s,A s)=∫⁻s,A (s-h) := by
    calc
      _=∫⁻s,A s∂Measure.map (fun s:ℝ=>s-h) volume := by rw [hMP.map_eq]
      _=_ := lintegral_map hA hMP.measurable
  rw [hChange]
  apply lintegral_congr
  intro s
  unfold A
  apply lintegral_congr
  intro p
  simp only [pairRunEvent,pairRunDuration,pairRunRecord,pairRun,Set.mem_setOf_eq,Prod.fst,Prod.snd]
  simp only [renewalAcceptedRunTime_covariance,renewalAcceptedRecord_covariance]
  rfl

end Caloric.Actual
