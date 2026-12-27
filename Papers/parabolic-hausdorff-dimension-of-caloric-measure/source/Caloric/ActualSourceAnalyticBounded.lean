import Caloric.ActualSourceAnalyticGood
import Caloric.ActualBGGlobalPolar

/-! Final literal source Theorem 2 analytic receiver. The original
selected bounded connected time-symmetric set and both physical
first-exit laws are those of the verified manuscript construction.
The exceptional carrier is intersected with the actual frontier
and symmetrized without enlarging its dimension. Analytical BG
Perron measures are represented uniquely by the actual stochastic
law on *all* bounded continuous essential-boundary data; analytical
TW polarity is a real comparison barrier, not a definition as
Brownian zero hitting. Source-only until all dependency kernels
and this entire declaration have been verified. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter MeasureTheory Real Metric
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

def bgSymmetricFrontierException {n:ℕ}(Ω E:Set (SpaceTime n)):Set (SpaceTime n):=
  (E∪timeReflect '' E)∩frontier Ω

theorem bgSymmetricFrontierException_measurable {n:ℕ}{Ω E:Set (SpaceTime n)}
    (hE:MeasurableSet E):MeasurableSet (bgSymmetricFrontierException Ω E):=by
  unfold bgSymmetricFrontierException
  rw [actual_timeReflect_image_eq_preimage]
  exact (hE.union (timeReflect_isometry.continuous.measurable hE)).inter isClosed_frontier.measurableSet

theorem bgSymmetricFrontierException_dim {n:ℕ}{Ω E:Set (SpaceTime n)}:
    dimH (bgSymmetricFrontierException Ω E)≤dimH E:=by
  apply (dimH_mono (show bgSymmetricFrontierException Ω E⊆E∪timeReflect '' E from inter_subset_left)).trans
  rw [dimH_union,timeReflect_isometry.dimH_image,max_self]

theorem bgSymmetricFrontierException_reflection {n:ℕ}{Ω E:Set (SpaceTime n)}
    (hRef:timeReflect '' Ω=Ω)(z:SpaceTime n):
    timeReflect z∈bgSymmetricFrontierException Ω E↔z∈bgSymmetricFrontierException Ω E:=by
  have hFront:timeReflect ⁻¹' frontier Ω=frontier Ω:=by
    rw [←actual_timeReflect_image_eq_preimage]
    change (sourceTimeReflectHomeomorph n) '' frontier Ω=frontier Ω
    rw [Homeomorph.image_frontier]
    exact congrArg frontier hRef
  have hEref:timeReflect ⁻¹' E=timeReflect '' E:=(actual_timeReflect_image_eq_preimage E).symm
  have hTwice:timeReflect ⁻¹' (timeReflect '' E)=E:=by
    rw [actual_timeReflect_image_eq_preimage]
    ext w
    change timeReflect (timeReflect w)∈E↔w∈E
    rw [timeReflect_involutive]
  change z∈timeReflect ⁻¹' (bgSymmetricFrontierException Ω E) ↔ _
  unfold bgSymmetricFrontierException
  rw [preimage_inter,preimage_union,hFront,hEref,hTwice,union_comm]

theorem bgSymmetricFrontierException_null {n:ℕ}{Ω E:Set (SpaceTime n)}
    (hΩ:IsOpen Ω)(hRef:timeReflect '' Ω=Ω)(hE:MeasurableSet E)
    (hNull:∀c:Clock,∀z∈Ω,caloricMeasure (wienerMeasure n) c Ω z E=0)
    (c:Clock){z:SpaceTime n}(hz:z∈Ω):
    caloricMeasure (wienerMeasure n) c Ω z (bgSymmetricFrontierException Ω E)=0:=by
  let μ:=caloricMeasure (wienerMeasure n) c Ω z
  have hR:timeReflect z∈Ω:=by rw [←hRef];exact mem_image_of_mem _ hz
  have hN:μ (timeReflect '' E)=0:=by
    rw [actual_timeReflect_image_eq_preimage,
      ←Measure.map_apply timeReflect_isometry.continuous.measurable hE,←reflection_caloricMeasure _ c hΩ z,hRef]
    exact hNull (oppositeClock c) (timeReflect z) hR
  apply measure_mono_null (t:=E∪timeReflect '' E) inter_subset_left
  exact measure_union_null (hNull c z hz) hN

/-- Actual analytic adjoint essential-subspace measure, pushed
back through the physical time reflection, is exactly the original
ambient forward first-exit law. This records the ambient measure
identification needed for the paper's dimensional conclusion. -/
theorem bgAdjointEssential_pushforward {n:ℕ}{Ω:Set (SpaceTime n)}
    (hΩ:IsOpen Ω){z:SpaceTime n}(hz:z∈Ω):
    Measure.map (fun q:bgEssentialBoundary (timeReflect '' Ω)=>timeReflect q.val)
      (actualAdjointEssentialExitMeasure Ω z)=
      caloricMeasure (wienerMeasure n) .forward Ω z:=by
  let U:=timeReflect '' Ω
  have hU:IsOpen U:=by
    unfold U
    rw [actual_timeReflect_image_eq_preimage]
    exact hΩ.preimage timeReflect_isometry.continuous
  have hZ:timeReflect z∈U:=mem_image_of_mem _ hz
  have hm:Measurable (@timeReflect n):=timeReflect_isometry.continuous.measurable
  have hSub:Measurable (Subtype.val:bgEssentialBoundary U→SpaceTime n):=
    measurable_subtype_coe
  rw [actualAdjointEssentialExitMeasure_eq hΩ]
  change Measure.map (timeReflect ∘ (Subtype.val:bgEssentialBoundary U→SpaceTime n))
    (actualEssentialExitMeasure U (timeReflect z))=_
  rw [←Measure.map_map hm hSub,bg_essential_measure_pushforward hU hZ]
  change Measure.map timeReflect
    (caloricMeasure (wienerMeasure n) .backward (timeReflect '' Ω) (timeReflect z))=_
  have hRefl:=reflection_caloricMeasure (wienerMeasure n) .forward hΩ z
  change caloricMeasure (wienerMeasure n) .backward (timeReflect '' Ω) (timeReflect z)=
    Measure.map timeReflect (caloricMeasure (wienerMeasure n) .forward Ω z) at hRefl
  rw [hRefl,Measure.map_map hm hm]
  have he:timeReflect ∘ (@timeReflect n)=id:=funext timeReflect_involutive
  rw [he,Measure.map_id]

/-- Literal source Theorem 2, n+1 spatial variables (so Lean's n
ranges over all nat including zero). The analytic upper and lower
PWB measures, both clocks, are the actual first-exit laws, not
arbitrarily named substitutes. The common exceptional carrier
has the required Hausdorff dim, both laws give it mass zero,
it is analytically heat-polar, and every remaining essential
point satisfies the genuine Perron definition of regularity. -/
theorem actual_source_theorem_two_analytic (n:ℕ):
    ∃Ω:Set (SpaceTime (n+1)),∃F:Set (SpaceTime (n+1)),
      IsOpen Ω∧IsConnected Ω∧(0,timeMake 0)∈Ω∧
      Ω⊆sourceOpenBox (n+1) 1∧timeReflect '' Ω=Ω∧
      MeasurableSet F∧F⊆frontier Ω∧
      dimH F≤ENNReal.ofReal ((n:ℝ)+1/33)∧bgAnalyticallyHeatPolar F∧
      (∀c:Clock,∀z∈Ω,
        (∀p:SpatialPath (n+1),exitTime c Ω z p≤2)∧
        ENNReal.ofReal (((n+1:ℕ):ℝ)+1+1/26000)<
          parabolicLowerDim (caloricMeasure (wienerMeasure (n+1)) c Ω z)∧
        caloricMeasure (wienerMeasure (n+1)) c Ω z F=0)∧
      (∀z∈Ω,bgPWBRepresents Ω z (actualEssentialExitMeasure Ω z)∧
        Measure.map Subtype.val (actualEssentialExitMeasure Ω z)=caloricMeasure (wienerMeasure (n+1)) .backward Ω z∧
        ∀ν:Measure (bgEssentialBoundary Ω),bgPWBRepresents Ω z ν→ν=actualEssentialExitMeasure Ω z)∧
      (∀z∈Ω,bgPWBRepresents (timeReflect '' Ω) (timeReflect z)
        (actualAdjointEssentialExitMeasure Ω z)∧
        Measure.map (fun q:bgEssentialBoundary (timeReflect '' Ω)=>timeReflect q.val)
          (actualAdjointEssentialExitMeasure Ω z)=caloricMeasure (wienerMeasure (n+1)) .forward Ω z∧
        ∀ν:Measure (bgEssentialBoundary (timeReflect '' Ω)),
          bgPWBRepresents (timeReflect '' Ω) (timeReflect z) ν→ν=actualAdjointEssentialExitMeasure Ω z)∧
      (∀q:bgEssentialBoundary Ω,q.val∉F→bgAnalyticRegularAt Ω q)∧
      (∀q:bgEssentialBoundary (timeReflect '' Ω),timeReflect q.val∉F→
        bgAnalyticRegularAt (timeReflect '' Ω) q):=by
  obtain ⟨Ω,E,hΩ,hConn,hZero,hBox,hRef,hE,hDim,hAll,hIrreg,hLimit⟩:=
    actual_source_theorem_two_exit_form n
  let F:=bgSymmetricFrontierException Ω E
  have hC:Ωᶜ.Nonempty:=by
    refine ⟨(0,timeMake 2),?_⟩
    intro hz
    have h:=(hBox hz).2
    change |(2:ℝ)|<1 at h
    norm_num at h
  have hTime:∀w∈Ω,timeValue w.2∈Ioo (-1:ℝ) 1:=by
    intro w hw
    exact abs_lt.mp (hBox hw).2
  have hF:F⊆frontier Ω:=inter_subset_right
  have hD:dimH F≤ENNReal.ofReal ((n:ℝ)+1/33):=
    bgSymmetricFrontierException_dim.trans hDim
  have hHaus:μH[((n+1:ℕ):ℝ)] F=0:=by
    apply hausdorffMeasure_of_dimH_lt (d:=(n+1:ℕ))
    apply hD.trans_lt
    have hc:(((n+1:ℕ):ℝ≥0):ℝ≥0∞)=ENNReal.ofReal ((n+1:ℕ):ℝ):=by rw [ENNReal.ofReal_natCast]; norm_cast
    rw [hc]
    apply ENNReal.ofReal_lt_ofReal_iff'.mpr
    constructor <;> push_cast <;> linarith [show 0≤(n:ℝ) from Nat.cast_nonneg n]
  have hPolar:=bg_analytic_heat_polar_of_Hn_null (by omega:0<n+1) hHaus
  have hSub:E∩frontier Ω⊆F:=inter_subset_inter (subset_union_left) Subset.rfl
  have hGood:=bgSelectedGoodAmbient hΩ (by norm_num :(-1:ℝ)<1) hTime hLimit hSub
  have hAllRep:∀z∈Ω,bgPWBRepresents Ω z (actualEssentialExitMeasure Ω z):=by
    intro z hz
    letI:IsProbabilityMeasure (actualEssentialExitMeasure Ω z):=
      actual_essential_exit_probability hΩ (by norm_num :(-1:ℝ)<1) hTime hz
    exact ⟨inferInstance,fun f=>bg_essential_resolutive hΩ hC (by norm_num :(-1:ℝ)<1)
      hTime hF hHaus hGood hz f⟩
  have hAllRepRef:∀z∈timeReflect '' Ω,
      bgPWBRepresents (timeReflect '' Ω) z (actualEssentialExitMeasure (timeReflect '' Ω) z):=by
    rw [hRef]
    exact hAllRep
  have hAllReg:∀q:bgEssentialBoundary Ω,q.val∉F→bgAnalyticRegularAt Ω q:=
    fun q hq=>bgSelectedGoodRegular hΩ hC (by norm_num :(-1:ℝ)<1)
      hTime hF hHaus hLimit hSub hq
  have hAllRegRef:∀q:bgEssentialBoundary (timeReflect '' Ω),q.val∉F→
      bgAnalyticRegularAt (timeReflect '' Ω) q:=by
    rw [hRef]
    exact hAllReg
  refine ⟨Ω,F,hΩ,hConn,hZero,hBox,hRef,bgSymmetricFrontierException_measurable hE,
    hF,hD,hPolar,?_,?_,?_,hAllReg,?_⟩
  · intro c z hz
    refine ⟨(hAll c z hz).1,(hAll c z hz).2.1,?_⟩
    exact bgSymmetricFrontierException_null hΩ hRef hE
      (fun c z hz=>(hAll c z hz).2.2) c hz
  · intro z hz
    exact ⟨hAllRep z hz,bg_essential_measure_pushforward hΩ hz,
      fun ν hν=>bgPWBRepresents_unique hν (hAllRep z hz)⟩
  · intro z hz
    have hR:=hAllRepRef (timeReflect z) (mem_image_of_mem _ hz)
    rw [←actualAdjointEssentialExitMeasure_eq hΩ] at hR
    exact ⟨hR,bgAdjointEssential_pushforward hΩ hz,fun ν hν=>bgPWBRepresents_unique hν hR⟩
  · intro q hq
    apply hAllRegRef q
    exact fun h=>hq ((bgSymmetricFrontierException_reflection hRef q.val).mpr h)

end Caloric.Actual
