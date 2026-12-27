import Caloric.ActualWienerDifferenceSmallBall
import Caloric.ActualAllPoleInitialDensity
import Caloric.ActualSurvivalReversal

/-! Genuine positive survivor reference on each open gap, in
fact on the full complement of any compact null spatial set.
Use actual Wiener small-ball mass and actual stationary
Lebesgue-path reversal, rather than an unproved Dirichlet
heat-kernel positivity statement. Strict survival excludes
the physical endpoint hit. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 2000000

theorem actualStaticSurvival_positive {C:Set (Spatial 1)}(hC:IsClosed C)
    (c:Clock)(s:ℝ)(T:ℝ≥0){x:Spatial 1}(hx:x∉C):
    0<(wienerMeasure 1) {p| (T:ℝ≥0∞)<exitTime c (actualStaticCarrierDomain C) (x,timeMake s) p}:=by
  let D:=actualStaticCarrierDomain C
  letI:CompactSpace (Icc (0:ℝ≥0) T):=isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨r,hr,hB⟩:∃r>0,ball x r⊆Cᶜ:=Metric.isOpen_iff.mp hC.isOpen_compl x hx
  let A:Set RealPath:=(actualRealSegment T)⁻¹' ball 0 (r/2)
  have hA:MeasurableSet A:=actualRealSegment_measurable T measurableSet_ball
  have hPositive:0<realWienerMeasure A:=actualRealWiener_smallBall T (by positivity:r/2>0)
  have hP:0<(wienerMeasure 1) (scalarPath (0:Fin 1) ⁻¹' A):=by
    rw [←Measure.map_apply (scalarPath_measurable 0) hA,scalarPath_wiener_map]
    exact hPositive
  apply hP.trans_le
  apply measure_mono
  intro p hp
  change (T:ℝ≥0∞)<exitTime c D (x,timeMake s) p
  apply (strictSurvives_iff (actualStaticCarrierDomain_open hC) c s T x p).2
  intro t ht
  have hn:‖actualRealSegment T (scalarPath 0 p)‖<r/2:=by
    change dist (actualRealSegment T (scalarPath 0 p)) 0<r/2 at hp
    rwa [dist_zero_right] at hp
  have hN:|p t 0|<r/2:=
    (ContinuousMap.norm_coe_le_norm (f:=actualRealSegment T (scalarPath 0 p)) ⟨t,zero_le,ht⟩).trans_lt hn
  have hS:√(2:ℝ)<2:=(Real.sqrt_lt (by norm_num:0≤(2:ℝ)) (by norm_num:0≤(2:ℝ))).2 (by norm_num)
  have hb:(trajectory c (x,timeMake s) p t).1∈ball x r:=by
    change dist (trajectory c (x,timeMake s) p t).1 x<r
    rw [scalar_space_one_dist]
    change |x 0+√(2:ℝ)*p t 0-x 0|<r
    rw [show x 0+√(2:ℝ)*p t 0-x 0=√(2:ℝ)*p t 0 by ring,abs_mul,
      abs_of_nonneg (sqrt_nonneg _)]
    calc
      _≤2*|p t 0|:=mul_le_mul_of_nonneg_right hS.le (abs_nonneg _)
      _<r:=by linarith
  exact hB hb

/-- Static survival is a genuine physical submeasure of the
initial weighted Haar×Wiener path law. The endpoint position
is the actual location after strict survival beyond T. -/
def allPoleStaticSurvivor (C:Set (Spatial 1))(hC:IsClosed C)(T:ℝ≥0):Measure (Spatial 1):=
  Measure.map (fun v:Spatial 1×SpatialPath 1=>(reverseInitial T v).1)
    (((volume:Measure (Spatial 1)).prod (wienerMeasure 1)).withDensity
      (fun v=>allPoleEntranceWeight C v.1*strictSurvivalWeight .forward (actualStaticCarrierDomain C) 0 T v))

theorem allPoleStaticSurvivor_test {C:Set (Spatial 1)}(hC:IsClosed C)(T:ℝ≥0)
    (g:Spatial 1→ℝ≥0∞)(hg:Measurable g):
    (∫⁻x,g x∂allPoleStaticSurvivor C hC T)=
      ∫⁻v,survivalPairTest .backward (actualStaticCarrierDomain C) (T:ℝ) T g
        (allPoleEntranceWeight C) v∂(volume:Measure (Spatial 1)).prod (wienerMeasure 1):=by
  have hw:=allPoleEntranceWeight_measurable C
  have hΩ:=actualStaticCarrierDomain_open hC
  have hF:Measurable (fun v:Spatial 1×SpatialPath 1=>allPoleEntranceWeight C v.1*
      strictSurvivalWeight .forward (actualStaticCarrierDomain C) 0 T v):=
    (hw.comp measurable_fst).mul (strictSurvivalWeight_measurable hΩ .forward 0 T)
  have hE:Measurable (fun v:Spatial 1×SpatialPath 1=>g (reverseInitial T v).1):=
    hg.comp (reverseInitial_measurable T).fst
  unfold allPoleStaticSurvivor
  rw [lintegral_map hg (reverseInitial_measurable T).fst,lintegral_withDensity_eq_lintegral_mul _ hF hE]
  change (∫⁻v,survivalPairTest .forward (actualStaticCarrierDomain C) 0 T
    (allPoleEntranceWeight C) g v∂(volume:Measure (Spatial 1)).prod (wienerMeasure 1))=_
  have h:=actual_survival_reversal hΩ .forward 0 T hw hg
  simpa [reverseClock,clockTime] using h

/-- On every actual exterior position the reversed static survivor
weight has strictly positive integral, since strict survival puts
its final point outside C and the reference entrance is positive
there. -/
theorem allPoleReversedWeight_positive {C:Set (Spatial 1)}(hC:IsClosed C)(hCn:C.Nonempty)
    (T:ℝ≥0){x:Spatial 1}(hx:x∉C):
    0<∫⁻p,strictSurvivalWeight .backward (actualStaticCarrierDomain C) (T:ℝ) T (x,p)*
      allPoleEntranceWeight C (reverseInitial T (x,p)).1∂wienerMeasure 1:=by
  let U:SpatialPath 1→ℝ≥0∞:=fun p=>strictSurvivalWeight .backward (actualStaticCarrierDomain C) (T:ℝ) T (x,p)*
    allPoleEntranceWeight C (reverseInitial T (x,p)).1
  have hU:Measurable U:=
    ((strictSurvivalWeight_measurable (actualStaticCarrierDomain_open hC) .backward (T:ℝ) T).mul
      ((allPoleEntranceWeight_measurable C).comp (reverseInitial_measurable T).fst)).comp
      (measurable_const.prodMk measurable_id)
  change 0<∫⁻p,U p∂wienerMeasure 1
  rw [lintegral_pos_iff_support hU]
  apply (actualStaticSurvival_positive hC .backward (T:ℝ) T hx).trans_le
  apply measure_mono
  intro p hp
  have hEnd:trajectory .backward (x,timeMake (T:ℝ)) p T∈actualStaticCarrierDomain C:=
    (strictSurvives_iff (actualStaticCarrierDomain_open hC) .backward (T:ℝ) T x p).mp hp T le_rfl
  have hOut:(reverseInitial T (x,p)).1∉C:=hEnd
  have hW:=allPoleEntranceWeight_pos hC hCn hOut
  change U p≠0
  change (if (T:ℝ≥0∞)<exitTime .backward (actualStaticCarrierDomain C) (x,timeMake (T:ℝ)) p
    then (1:ℝ≥0∞) else 0)*allPoleEntranceWeight C (reverseInitial T (x,p)).1≠0
  rw [if_pos (show (T:ℝ≥0∞)<exitTime .backward (actualStaticCarrierDomain C) (x,timeMake (T:ℝ)) p from hp),one_mul]
  exact ne_of_gt hW

theorem allPoleStaticSurvivor_dominates_volume {C:Set (Spatial 1)}(hC:IsClosed C)
    (hCn:C.Nonempty)(hNull:(volume:Measure (Spatial 1)) C=0)(T:ℝ≥0):
    (volume:Measure (Spatial 1))≪allPoleStaticSurvivor C hC T:=by
  apply Measure.AbsolutelyContinuous.mk
  intro E hE hZero
  let g:=E.indicator (1:Spatial 1→ℝ≥0∞)
  have hg:Measurable g:=measurable_const.indicator hE
  have h:=allPoleStaticSurvivor_test hC T g hg
  change (∫⁻x,E.indicator (1:Spatial 1→ℝ≥0∞) x∂allPoleStaticSurvivor C hC T)=_ at h
  rw [lintegral_indicator_one hE,hZero] at h
  let F:Spatial 1×SpatialPath 1→ℝ≥0∞:=survivalPairTest .backward (actualStaticCarrierDomain C) (T:ℝ) T
    g (allPoleEntranceWeight C)
  have hF:Measurable F:=survivalPairTest_measurable (actualStaticCarrierDomain_open hC) _ _ _ hg
    (allPoleEntranceWeight_measurable C)
  change 0=∫⁻v,F v∂(volume:Measure (Spatial 1)).prod (wienerMeasure 1) at h
  rw [lintegral_prod _ hF.aemeasurable] at h
  have hAE:∀ᵐx∂volume,(∫⁻p,F (x,p)∂wienerMeasure 1)=0:=
    (lintegral_eq_zero_iff' hF.lintegral_prod_right'.aemeasurable).mp h.symm
  have hCae:∀ᵐx∂(volume:Measure (Spatial 1)),x∉C:=ae_iff.mpr (by simpa using hNull)
  have hN:∀ᵐx∂(volume:Measure (Spatial 1)),x∉E:=by
    filter_upwards [hAE,hCae] with x hx hxC
    intro hxE
    have hxF:(∫⁻p,F (x,p)∂wienerMeasure 1)>0:=by
      change 0<∫⁻p,g x*strictSurvivalWeight .backward (actualStaticCarrierDomain C) (T:ℝ) T (x,p)*
        allPoleEntranceWeight C (reverseInitial T (x,p)).1∂wienerMeasure 1
      rw [show g x=1 from indicator_of_mem hxE _]
      simp only [one_mul]
      exact allPoleReversedWeight_positive hC hCn T hxC
    exact (ne_of_gt hxF) hx
  simpa only [not_not,Set.setOf_mem_eq] using (ae_iff.mp hN)

end Caloric.Actual
