import Caloric.ActualCoordinateLiftGeometry
import Caloric.ActualHeatKernel

/-! True finite physical hitting law in a product domain.
The extra Gaussian coordinates are independent at the actual
positive first-exit time determined by the active coordinate.
Source-only until compilation. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1800000

def actualCoordinateLiftMeasure {n:ℕ}(i:Fin (n+1))(ν:Measure (SpaceTime 1)):Measure (SpaceTime (n+1)):=
  Measure.map (actualCoordinateMerge i) (ν.prod (volume:Measure (Spatial n)))

/-- Exact measure-valued Fubini receiver for all finite exits
of a product domain. The statement includes arbitrary measurable
test sets, not merely balls or total probabilities. -/
theorem actualCoordinateLift_caloric_ac {n:ℕ}(i:Fin (n+1))(c:Clock)
    {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω){z:SpaceTime (n+1)}(hz:actualCoordinateProject i z∈Ω):
    caloricMeasure (wienerMeasure (n+1)) c (actualCoordinateProject i ⁻¹' Ω) z≪
      actualCoordinateLiftMeasure i (caloricMeasure (wienerMeasure 1) c Ω (actualCoordinateProject i z)):=by
  let z₀:=actualCoordinateProject i z
  let x':=actualCoordinateDrop i z.1
  let W:=wienerMeasure 1
  let V:=wienerMeasure n
  let τ:=exitTime c Ω z₀
  let Y:=exitPoint c Ω z₀
  let t (p:SpatialPath 1):ℝ≥0:=(τ p).toNNReal
  let ν:=caloricMeasure W c Ω z₀
  let m:=actualCoordinateMerge i
  have hM:= (actualCoordinateMerge_continuous i).measurable
  have hY:Measurable Y:=exitPoint_measurable hΩ z₀
  have hτ:Measurable τ:=exitTime_measurable hΩ z₀
  have ht:Measurable t:=ENNReal.measurable_toNNReal.comp hτ
  have hFinite:MeasurableSet {p|τ p≠⊤}:=(hτ (measurableSet_singleton _)).compl
  have hΩ':IsOpen (actualCoordinateProject i ⁻¹' Ω):=hΩ.preimage (actualCoordinateProject_continuous i)
  apply Measure.AbsolutelyContinuous.mk
  intro E hE hNull
  let F:=m⁻¹' E
  have hF:MeasurableSet F:=hM hE
  have hNull':(ν.prod (volume:Measure (Spatial n))) F=0:=by
    change Measure.map m (ν.prod volume) E=0 at hNull
    rwa [Measure.map_apply hM hE] at hNull
  have hSlice:∀ᵐ y ∂ν,(volume:Measure (Spatial n)) (Prod.mk y ⁻¹' F)=0:=by
    rw [Measure.prod_apply hF,lintegral_eq_zero_iff (measurable_measure_prodMk_left hF)] at hNull'
    exact hNull'
  have hSliceM:MeasurableSet {y:SpaceTime 1|(volume:Measure (Spatial n)) (Prod.mk y ⁻¹' F)=0}:=
    (measurable_measure_prodMk_left hF) (measurableSet_singleton _)
  have hSlicePath:∀ᵐ p ∂W.restrict {p|τ p≠⊤},
      (volume:Measure (Spatial n)) (Prod.mk (Y p) ⁻¹' F)=0:=
    (ae_map_iff hY.aemeasurable hSliceM).1 hSlice
  have hSliceAll:∀ᵐ p ∂W,τ p≠⊤→(volume:Measure (Spatial n)) (Prod.mk (Y p) ⁻¹' F)=0:=by
    rw [ae_restrict_iff' hFinite] at hSlicePath
    exact hSlicePath
  let J (pq:SpatialPath 1×SpatialPath n):Prop:=
    ¬(τ pq.1≠⊤∧m (Y pq.1,x'+√(2:ℝ) • pq.2 (t pq.1))∈E)
  have hPosM:Measurable (fun pq:SpatialPath 1×SpatialPath n=>x'+√(2:ℝ) • pq.2 (t pq.1)):=by
    have hEval:Continuous (fun qu:SpatialPath n×ℝ≥0=>qu.1 qu.2):=by fun_prop
    have hPull:Measurable (fun pq:SpatialPath 1×SpatialPath n=>(pq.2,t pq.1)):=
      measurable_snd.prodMk (ht.comp measurable_fst)
    have hEval':Measurable (fun pq:SpatialPath 1×SpatialPath n=>pq.2 (t pq.1)):=
      hEval.measurable.comp hPull
    have hSmul:Measurable (fun pq:SpatialPath 1×SpatialPath n=>√(2:ℝ) • pq.2 (t pq.1)):=
      hEval'.const_smul (√(2:ℝ))
    exact measurable_const.add hSmul
  have hJM:MeasurableSet {pq|J pq}:=
    ((hFinite.preimage measurable_fst).inter ((hM.comp ((hY.comp measurable_fst).prodMk hPosM)) hE)).compl
  have hJoint:∀ᵐ pq ∂W.prod V,J pq:=by
    apply (Measure.ae_prod_iff_ae_ae hJM).2
    filter_upwards [hSliceAll,wiener_zero_ae (wienerLaw_actual 1)] with p hp hp0
    by_cases hfin:τ p≠⊤
    · have htP:0<t p:=ENNReal.toNNReal_pos (exitTime_pos_of_start_inside hΩ hz hp0).ne' hfin
      let S:=Prod.mk (Y p) ⁻¹' F
      have hS:MeasurableSet S:=measurable_prodMk_left hF
      let f (q:SpatialPath n):=x'+√(2:ℝ) • q (t p)
      have hf:Measurable f:=measurable_const.add ((ContinuousMap.measurable_eval (t p)).const_smul (√(2:ℝ)))
      have hLaw:=freePosition_heatLaw (wienerLaw_actual n) x' htP
      have hS0:Measure.map f V S=0:=by
        change Measure.map (fun q:SpatialPath n=>x'+√(2:ℝ) • q (t p)) (wienerMeasure n) S=0
        rw [hLaw]
        exact withDensity_absolutelyContinuous _ _ (hp hfin)
      rw [Measure.map_apply hf hS] at hS0
      have hAE:∀ᵐ q ∂V,f q∉S:=by
        rw [ae_iff]
        change V {q|f q∈S}=0 at hS0
        simpa only [not_not] using hS0
      exact hAE.mono fun q hq hBad=>hq hBad.2
    · exact ae_of_all _ fun q hBad=>hfin hBad.1
  have hPull:∀ᵐ p ∂wienerMeasure (n+1),J (actualSplitPath i p):=by
    apply (ae_map_iff (actualSplitPath_measurable i).aemeasurable hJM).1
    rw [actualSplitPath_wiener_map]
    exact hJoint
  rw [caloricMeasure_apply _ hΩ' z hE]
  rw [ae_iff] at hPull
  have hEq:exitPoint c (actualCoordinateProject i ⁻¹' Ω) z ⁻¹' E∩finiteExitSet c (actualCoordinateProject i ⁻¹' Ω) z=
      {p|¬J (actualSplitPath i p)}:=by
    ext p
    simp only [J,not_not,mem_inter_iff,mem_preimage,finiteExitSet,mem_setOf_eq]
    rw [actualCoordinate_exitTime,actualCoordinate_exitPoint]
    exact and_comm
  rw [hEq]
  exact hPull

/-- Event of a hit by R is entirely the chosen coordinate's
actual first-exit event; no extra independent event is required. -/
theorem actualCoordinate_hitBy_eq {n:ℕ}(i:Fin (n+1))(c:Clock)
    {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω)(z:SpaceTime (n+1))(R:ℝ≥0):
    wienerMeasure (n+1) {p|exitTime c (actualCoordinateProject i ⁻¹' Ω) z p≤(R:ℝ≥0∞)}=
      wienerMeasure 1 {p|exitTime c Ω (actualCoordinateProject i z) p≤(R:ℝ≥0∞)}:=by
  let E:={p:SpatialPath 1|exitTime c Ω (actualCoordinateProject i z) p≤(R:ℝ≥0∞)}
  have hE:MeasurableSet E:=measurableSet_le (exitTime_measurable hΩ _) measurable_const
  have he:{p:SpatialPath (n+1)|exitTime c (actualCoordinateProject i ⁻¹' Ω) z p≤(R:ℝ≥0∞)}=
      actualSplitPath i ⁻¹' (E×ˢ(univ:Set (SpatialPath n))):=by
    ext p
    simp only [mem_setOf_eq,mem_preimage,mem_prod,mem_univ,and_true,E]
    rw [actualCoordinate_exitTime]
  rw [he,←Measure.map_apply (actualSplitPath_measurable i) (hE.prod MeasurableSet.univ),
    actualSplitPath_wiener_map,Measure.prod_prod,measure_univ,mul_one]

end Caloric.Actual
