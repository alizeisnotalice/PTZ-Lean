import Caloric.ActualRenewalFiltration
import Caloric.ActualRenewalReflection
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Algebra.Order.Interval.Set.Group
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Actual Palm mean-cycle and stationary mass transport identities
used in the manuscript Lemma 6. No finite-total transported mass
assumption is needed because each identity is a nonnegative integral. -/
noncomputable section
open scoped ENNReal NNReal Topology BigOperators
namespace Caloric.Actual
open Set Filter Real MeasureTheory ProbabilityTheory Function

/-- True length-biased mean-cycle mass (normalization 27). -/
theorem renewal_mean_cycle (F:RenewalPhase→ℝ≥0∞)(hF:Measurable F):
    (∫⁻w,F w ∂renewalClockMeasure)=
      (1/27:ℝ≥0∞)*∫⁻ω:RenewalSample,∫⁻u in Ico 0 (renewalGap ω 0),F (ω,u) ∂volume ∂renewalPalm:=by
  let G:=renewalPhaseDomain.indicator F
  have hG:Measurable G:=hF.indicator renewalPhaseDomain_measurable
  rw [renewalClockMeasure,lintegral_smul_measure,←lintegral_indicator renewalPhaseDomain_measurable]
  change (1/27:ℝ≥0∞)*(∫⁻w,G w ∂renewalPalm.prod volume)=_
  rw [lintegral_prod G hG.aemeasurable]
  apply congrArg (fun x:ℝ≥0∞=>(1/27:ℝ≥0∞)*x)
  apply lintegral_congr_ae
  filter_upwards [] with ω
  rw [←lintegral_indicator measurableSet_Ico]
  apply lintegral_congr_ae
  filter_upwards [] with u
  by_cases hu:u∈Ico 0 (renewalGap ω 0)
  · rw [show G (ω,u)=F (ω,u) from indicator_of_mem (show (ω,u)∈renewalPhaseDomain from hu) _,
      indicator_of_mem hu]
  · rw [show G (ω,u)=0 from indicator_of_notMem (show (ω,u)∉renewalPhaseDomain from hu) _,
      indicator_of_notMem hu]

theorem renewalShift_palm_inside (ω:RenewalSample){u:ℝ}(hu:u∈Ico 0 (renewalGap ω 0)):
    renewalPhaseShift u (ω,0)=(ω,u):=by
  have hk:palmCycle ω (0+u)=0:=by
    apply (palmCycle_eq_iff _ _ _).mpr
    rw [palmOnset_zero,zero_add,show (0:ℤ)+1=1 by norm_num,show (1:ℤ)=0+1 by norm_num,
      palmOnset_succ,palmOnset_zero,zero_add]
    exact hu
  change renewalBranch (palmCycle ω (0+u)) u (ω,0)=(ω,u)
  rw [hk]
  apply Prod.ext
  · exact palmShift_zero ω
  · change 0+u-palmOnset ω 0=u
    rw [zero_add,palmOnset_zero,sub_zero]

/-- Typical closure is one unit after a Palm onset, as in the source.
The stationary mean remains the mean mass over this actual shifted cycle. -/
theorem renewal_mean_closure_cycle (F:RenewalPhase→ℝ≥0∞)(hF:Measurable F):
    (∫⁻w,F w ∂renewalClockMeasure)=
      (1/27:ℝ≥0∞)*∫⁻ω:RenewalSample,∫⁻u in Ico 0 (renewalGap ω 0),
        F (renewalPhaseShift (u+1) (ω,0)) ∂volume ∂renewalPalm:=by
  have H:=renewal_mean_cycle (F∘renewalPhaseShift 1) (hF.comp (renewalPhaseShift_measurable 1))
  change (∫⁻w,F (renewalPhaseShift 1 w) ∂renewalClockMeasure)=_ at H
  rw [←lintegral_map hF (renewalPhaseShift_measurable 1),renewalClock_stationary] at H
  rw [H]
  apply congrArg (fun v:ℝ≥0∞=>(1/27:ℝ≥0∞)*v)
  apply lintegral_congr_ae
  filter_upwards [] with ω
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ico] with u hu
  change F (renewalPhaseShift 1 (ω,u))=F (renewalPhaseShift (u+1) (ω,0))
  rw [←renewalPhaseShift_add,renewalShift_palm_inside ω hu]

/-- Actual Palm-index mass transport: expectation of all outgoing
cycle masses equals all incoming cycle masses for any shift-covariant
nonnegative random transport. Infinite masses are permitted. -/
theorem renewal_palm_mass_transport
    (T:RenewalSample→ℤ→ℤ→ℝ≥0∞)(hT:∀i j,Measurable (fun ω=>T ω i j))
    (hCov:∀ω k i j,T (palmShift k ω) i j=T ω (i+k) (j+k)):
    (∫⁻ω,∑'j:ℤ,T ω 0 j ∂renewalPalm)=
      ∫⁻ω,∑'i:ℤ,T ω i 0 ∂renewalPalm:=by
  rw [lintegral_tsum (fun j=>(hT 0 j).aemeasurable),lintegral_tsum (fun i=>(hT i 0).aemeasurable)]
  have H:∀j:ℤ,(∫⁻ω,T ω 0 j ∂renewalPalm)=∫⁻ω,T ω (-j) 0 ∂renewalPalm:=by
    intro j
    calc
      _=∫⁻ω,T (palmShift (-j) ω) 0 j ∂renewalPalm:=by
        rw [←lintegral_map (hT 0 j) (palmShift_measurable (-j)),palmShift_map]
      _=_:=by
        apply lintegral_congr_ae
        filter_upwards [] with ω
        rw [hCov,zero_add,add_neg_cancel]
  simp_rw [H]
  exact (Equiv.neg ℤ).tsum_eq (fun i:ℤ=>∫⁻ω,T ω i 0 ∂renewalPalm)

def renewalUnitCell (j:ℤ):Set ℝ:=Ico (j:ℝ) ((j:ℝ)+1)

theorem renewalUnitCell_partition:
    (⋃j:ℤ,renewalUnitCell j)=univ:=iUnion_Ico_intCast ℝ

theorem renewalUnitCell_disjoint:
    Pairwise (Disjoint on renewalUnitCell):=pairwise_disjoint_Ico_intCast ℝ

theorem renewalUnitCell_measurable (j:ℤ):MeasurableSet (renewalUnitCell j):=measurableSet_Ico

def renewalTranslatePair (h:ℝ)(z:ℝ×ℝ):ℝ×ℝ:=(z.1-h,z.2-h)

theorem renewalTranslatePair_measurable (h:ℝ):Measurable (renewalTranslatePair h):=
  (measurable_fst.sub_const h).prodMk (measurable_snd.sub_const h)

/-- Literal stationary mass transport on pairs of physical times:
the expected measure sent from [0,1) equals expected measure received
there. The actual stationary phase law, full unbounded axes and true
countable Tonelli interchange are used. -/
theorem renewal_stationary_time_mass_transport
    (Q:RenewalPhase→Measure (ℝ×ℝ))
    (hQ:∀E: Set (ℝ×ℝ),MeasurableSet E→Measurable (fun w=>Q w E))
    (hCov:∀w h,Q (renewalPhaseShift h w)=Measure.map (renewalTranslatePair h) (Q w)):
    (∫⁻w,Q w (renewalUnitCell 0×ˢ univ) ∂renewalClockMeasure)=
      ∫⁻w,Q w (univ×ˢ renewalUnitCell 0) ∂renewalClockMeasure:=by
  let A (j:ℤ):Set (ℝ×ℝ):=renewalUnitCell 0×ˢ renewalUnitCell j
  let B (j:ℤ):Set (ℝ×ℝ):=renewalUnitCell j×ˢ renewalUnitCell 0
  have hA:⋃j:ℤ,A j=renewalUnitCell 0×ˢ univ:=by
    ext z
    have H:z.2∈⋃j:ℤ,renewalUnitCell j:=by rw [renewalUnitCell_partition];trivial
    obtain ⟨j,hj⟩:=mem_iUnion.mp H
    constructor
    · rintro h;obtain ⟨k,hk⟩:=mem_iUnion.mp h;exact ⟨hk.1,mem_univ _⟩
    · intro h;exact mem_iUnion.mpr ⟨j,⟨h.1,hj⟩⟩
  have hB:⋃j:ℤ,B j=univ×ˢ renewalUnitCell 0:=by
    ext z
    have H:z.1∈⋃j:ℤ,renewalUnitCell j:=by rw [renewalUnitCell_partition];trivial
    obtain ⟨j,hj⟩:=mem_iUnion.mp H
    constructor
    · rintro h;obtain ⟨k,hk⟩:=mem_iUnion.mp h;exact ⟨mem_univ _,hk.2⟩
    · intro h;exact mem_iUnion.mpr ⟨j,⟨hj,h.2⟩⟩
  have hAD:Pairwise (Disjoint on A):=by
    intro i j hij
    change Disjoint (A i) (A j)
    rw [Set.disjoint_left]
    intro z hi hj
    exact (Set.disjoint_left.mp (renewalUnitCell_disjoint hij)) hi.2 hj.2
  have hBD:Pairwise (Disjoint on B):=by
    intro i j hij
    change Disjoint (B i) (B j)
    rw [Set.disjoint_left]
    intro z hi hj
    exact (Set.disjoint_left.mp (renewalUnitCell_disjoint hij)) hi.1 hj.1
  have hAM:∀j,MeasurableSet (A j):=fun j=> (renewalUnitCell_measurable 0).prod (renewalUnitCell_measurable j)
  have hBM:∀j,MeasurableSet (B j):=fun j=> (renewalUnitCell_measurable j).prod (renewalUnitCell_measurable 0)
  rw [←hA,←hB]
  simp_rw [measure_iUnion hAD hAM,measure_iUnion hBD hBM]
  rw [lintegral_tsum (fun j=>(hQ _ (hAM j)).aemeasurable),
      lintegral_tsum (fun j=>(hQ _ (hBM j)).aemeasurable)]
  have H:∀j:ℤ,(∫⁻w,Q w (A j) ∂renewalClockMeasure)=
      ∫⁻w,Q w (B (-j)) ∂renewalClockMeasure:=by
    intro j
    have he:renewalTranslatePair (j:ℝ)⁻¹' B (-j)=A j:=by
      ext z
      change (z.1-(j:ℝ),z.2-(j:ℝ))∈renewalUnitCell (-j)×ˢ renewalUnitCell 0↔
        z∈renewalUnitCell 0×ˢ renewalUnitCell j
      simp only [renewalUnitCell,mem_prod,mem_Ico,Int.cast_neg,Int.cast_zero,zero_add]
      constructor
      · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
        exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
      · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
        exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
    calc
      _=∫⁻w,Q (renewalPhaseShift (j:ℝ) w) (B (-j)) ∂renewalClockMeasure:=by
        apply lintegral_congr_ae
        filter_upwards [] with w
        rw [hCov,Measure.map_apply (renewalTranslatePair_measurable _) (hBM _),he]
      _=_:=by rw [←lintegral_map (hQ _ (hBM (-j))) (renewalPhaseShift_measurable _),renewalClock_stationary]
  simp_rw [H]
  exact (Equiv.neg ℤ).tsum_eq (fun i:ℤ=>∫⁻w,Q w (B i) ∂renewalClockMeasure)

end Caloric.Actual
