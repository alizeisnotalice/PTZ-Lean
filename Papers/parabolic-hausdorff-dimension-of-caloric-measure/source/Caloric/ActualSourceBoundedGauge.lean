import Caloric.ActualAllPoleSelectionBlock
import Caloric.ActualBoundedStripCover
import Caloric.ActualLocalGaugeAssembly
import Caloric.Bounds

/-! Actual local assembly of the row-II high-dimensional gauge:
countable spatial/time-strip cuts, true original compact periodic block
references, actual Gaussian-null deterministic seams. The sole remaining
argument parameter below is the independently formalized outer-face
survival bound, not any dimension or gauge premise. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Real Metric
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

lemma sourceAllPoleBlock_unit (w:IndependentRenewalClocks):
    ∀z∈sourceAllPoleBlock w,|z.1 0|≤1:=by
  intro z hz
  obtain ⟨hlo,hhi⟩:=sourceAllPoleBlock_spatial w z hz
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem sourceBoundedDomain_exit_two {n:ℕ}{D:Set (SpaceTime 1)}
    (hD:IsCompact D)(hX:∀z∈D,|z.1 0|≤1)(hT:∀z∈D,0≤timeValue z.2∧timeValue z.2≤7)
    (c:Clock){z:SpaceTime (n+1)}(hz:z∈sourceBoundedDomain (n:=n) D)(p:SpatialPath (n+1)):
    exitTime c (sourceBoundedDomain D) z p≤2:=by
  have hO:=sourceBoundedDomain_open (n:=n) hD hX hT
  have hzBox:=sourceBoundedDomain_subset_box D hz
  apply (exitTime_le_iff_hit hO z p (2:ℝ≥0)).mpr
  refine ⟨2,le_rfl,?_⟩
  intro h
  have hBox:=sourceBoundedDomain_subset_box D h
  have ht:|timeValue (trajectory c z p 2).2|<1:=hBox.2
  have hzT:=abs_lt.mp hzBox.2
  cases c
  · change |timeValue z.2-2|<1 at ht
    linarith [(abs_lt.mp ht).1,hzT.2]
  · change |timeValue z.2+2|<1 at ht
    linarith [(abs_lt.mp ht).2,hzT.1]

theorem actual_source_bounded_gauge {n:ℕ}(w:IndependentRenewalClocks)
    (σ:Clock→ℕ→Measure (SpaceTime 1))
    (hEx:∀c,sourceAllPoleReference w c≪Measure.sum (σ c))
    (hBall:∀c N,∃C δ:ℝ,0<C∧0<δ∧∀z:SpaceTime 1,∀ r : ℝ, 0 < r → r < δ → 
       σ c N (ball z r)≤ENNReal.ofReal (C*sourceGaugeReal sourceAllPoleS sourceAllPoleA r))
    (c:Clock){z:SpaceTime (n+1)}(hz:z∈sourceBoundedDomain (n:=n) (sourceAllPoleBlock w))
    (hFace:caloricMeasure (wienerMeasure (n+1)) c (sourceBoundedDomain (sourceAllPoleBlock w)) z
      (sourceOuterFace (n+1))=0):
    caloricMeasure (wienerMeasure (n+1)) c (sourceBoundedDomain (sourceAllPoleBlock w)) z
      ≪sourceGaugeHausdorff (sourceAllPoleS+n) sourceAllPoleA:=by
  let D:=sourceAllPoleBlock w
  let C:=absorbingCantor ((1/2:ℝ)^18) (contractRho 66)
  let Ω:=sourceBoundedDomain (n:=n) D
  have hD:IsCompact D:=sourceAllPoleBlock_compact w
  have hX:=sourceAllPoleBlock_unit w
  have hT:=sourceAllPoleBlock_time w
  have hO:IsOpen Ω:=sourceBoundedDomain_open hD hX hT
  have hρ3:contractRho 66≤1/3:=by
    have h:=(sourceListRho_bounds (by norm_num:19≤66)).2.1
    norm_num at h;linarith
  have hC:MeasurableSet C:=(absorbingCantor_compact _ sourceAllPoleRho_pos.le sourceAllPoleRho_lt_one).isClosed.measurableSet
  have hC0:(volume:Measure ℝ) C=0:=absorbingCantor_volume_zero (by norm_num) sourceAllPoleRho_pos.le (by linarith)
  have hCq:C⊆Icc (-1/4:ℝ) 0:=actualAbsorbingCantor_quarter sourceAllPoleRho_pos.le hρ3
  have hCar:∀z∈D,z.1 0∈C:=fun z hz=>(renewalScalarPoint_image_coord _ _).mp hz.1.1
  let O (I:SourceStripIndex n):Set (SpaceTime (n+1)):=sourceFullStripObstacle D I
  let V (I:SourceStripIndex n):Set (SpaceTime (n+1)):=sourceStripOpen I
  let S (J:Bool×ℕ×Bool):Set (SpaceTime (n+1)):=sourceTimeStripSeam D J
  have hLocal:∀I,Ω∩V I⊆(O I)ᶜ:=by
    intro I y hy hY
    have hU:y∈sourceBoundedRemainder D:=connectedComponentIn_subset _ _ hy.1
    exact hU.2 (mem_iUnion.mpr ⟨I,hY,sourceStripOpen_sub_closed I hy.2⟩)
  have hSeam:∀J,caloricMeasure (wienerMeasure (n+1)) c Ω z (S J)=0:=by
    intro J
    let I:SourceStripIndex n:=(J.1,J.2.1,none)
    have hd:0<sourceStripLength I^2:=by have:=sourceStripLength_pos I;positivity
    exact actualSourceScaledPeriodic_time_seam_null (sourceStripAxis I) hd (sourceStripShift I)
      (if J.2.2 then sourceStripUpper J.1 J.2.1 else sourceStripLower J.1 J.2.1)
      hC hC0 hCar c hO hz
  have hFull:∀I,∀y∉O I,caloricMeasure (wienerMeasure (n+1)) c (O I)ᶜ y
      ≪actualGaugeHausdorff (sourceGaugeCost (sourceAllPoleS+n) sourceAllPoleA):=by
    intro I y hy
    have hd:0<sourceStripLength I^2:=by have:=sourceStripLength_pos I;positivity
    exact actualSourceScaledPeriodic_gauge (sourceStripAxis I) hd (sourceStripShift I)
      hD hX hT (sourceAllPoleReference w) σ (fun c y hy=>sourceAllPoleReference_ac w c hy)
      hEx sourceAllPoleS_pos sourceAllPoleA_nonneg hBall c hy
  exact actual_local_gauge_assembly c hO hz O V
    (sourceFullStripObstacle_closed hD hX hT) sourceStripOpen_open hLocal
    S (sourceTimeStripSeam_measurable hD hX hT) (sourceOuterFace (n+1))
    (sourceOuterFace_measurable _) hFace hSeam
    (sourceBoundedDomain_frontier_cover hD hX hT hCq hCar)
    (sourceGaugeCost (sourceAllPoleS+n) sourceAllPoleA) hFull

theorem actual_source_bounded_lower_dimension {n:ℕ}(w:IndependentRenewalClocks)
    (σ:Clock→ℕ→Measure (SpaceTime 1))
    (hEx:∀c,sourceAllPoleReference w c≪Measure.sum (σ c))
    (hBall:∀c N,∃C δ:ℝ,0<C∧0<δ∧∀z:SpaceTime 1,∀ r : ℝ, 0 < r → r < δ → 
       σ c N (ball z r)≤ENNReal.ofReal (C*sourceGaugeReal sourceAllPoleS sourceAllPoleA r))
    (c:Clock){z:SpaceTime (n+1)}(hz:z∈sourceBoundedDomain (n:=n) (sourceAllPoleBlock w))
    (hFace:caloricMeasure (wienerMeasure (n+1)) c (sourceBoundedDomain (sourceAllPoleBlock w)) z
      (sourceOuterFace (n+1))=0):
    ENNReal.ofReal (((n+1:ℕ):ℝ)+1+1/26000)<
      parabolicLowerDim (caloricMeasure (wienerMeasure (n+1)) c
        (sourceBoundedDomain (sourceAllPoleBlock w)) z):=by
  let s:ℝ≥0:=⟨sourceAllPoleS+n,by have:=sourceAllPoleS_pos;positivity⟩
  have hAC:=actual_source_bounded_gauge w σ hEx hBall c hz hFace
  have hDim:=actualSourceGauge_lower_dimension _ (s:=s) sourceAllPoleA_nonneg hAC
  apply lt_of_lt_of_le _ hDim
  have hStrict:((n+1:ℕ):ℝ)+1+1/26000<sourceAllPoleS+n:=by
    have h:=Caloric.regularDomain_excess
    rw [neg_div] at h
    unfold sourceAllPoleS selectionExponent allPoleGamma allPoleTheta
    push_cast
    linarith
  have he:(s:ℝ≥0∞)=ENNReal.ofReal (sourceAllPoleS+n):=by
    change (s:ℝ≥0∞)=ENNReal.ofReal (s:ℝ)
    exact ENNReal.ofReal_coe_nnreal.symm
  rw [he]
  exact (ENNReal.ofReal_lt_ofReal_iff (show 0<sourceAllPoleS+(n:ℝ) by linarith [sourceAllPoleS_pos,Nat.cast_nonneg (α:=ℝ) n])).2 hStrict

end Caloric.Actual
