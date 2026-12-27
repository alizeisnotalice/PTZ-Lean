import Caloric.ActualCoordinateLiftHit

/-! Exact Gaussian density of the true physical product exit law.
This also constructs the lower-bound retained submeasure with
its mass preserved. Source-only until compilation. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1700000

def actualCoordinateHeatWeight {n:ℕ}(i:Fin (n+1))(z:SpaceTime (n+1))
    (w:SpaceTime 1×Spatial n):ℝ≥0∞:=
  ENNReal.ofReal (heatKernel (w.2-actualCoordinateDrop i z.1) |timeValue w.1.2-timeValue z.2|)

theorem actualCoordinateHeatWeight_measurable {n:ℕ}(i:Fin (n+1))(z:SpaceTime (n+1)):
    Measurable (actualCoordinateHeatWeight i z):=by
  unfold actualCoordinateHeatWeight
  let T(w:SpaceTime 1×Spatial n):ℝ:=timeValue w.1.2-timeValue z.2
  have hT:Measurable T:=(continuous_timeValue.measurable.comp (measurable_snd.comp measurable_fst)).sub measurable_const
  have hAbs:Measurable (fun w=>|T w|):=continuous_abs.measurable.comp hT
  exact ENNReal.measurable_ofReal.comp (heatKernel_measurable.comp
    ((measurable_snd.sub measurable_const).prodMk hAbs))

def actualCoordinateHeatLift {n:ℕ}(i:Fin (n+1))(z:SpaceTime (n+1))(ν:Measure (SpaceTime 1)):
    Measure (SpaceTime (n+1)):=
  Measure.map (actualCoordinateMerge i)
    ((ν.prod (volume:Measure (Spatial n))).withDensity (actualCoordinateHeatWeight i z))

theorem actualCoordinateHeatLift_mono {n:ℕ}(i:Fin (n+1))(z:SpaceTime (n+1))
    {ν μ:Measure (SpaceTime 1)}(h:ν≤μ):
    actualCoordinateHeatLift i z ν≤actualCoordinateHeatLift i z μ:=by
  apply Measure.map_mono _ (actualCoordinateMerge_continuous i).measurable
  apply Measure.le_iff.mpr
  intro E hE
  rw [withDensity_apply _ hE,withDensity_apply _ hE]
  exact lintegral_mono' (Measure.restrict_mono_measure (Measure.prod_mono h (le_refl (volume:Measure (Spatial n)))) E) le_rfl

theorem actualCoordinateHeatLift_ac {n:ℕ}(i:Fin (n+1))(z:SpaceTime (n+1))(ν:Measure (SpaceTime 1)):
    actualCoordinateHeatLift i z ν≪actualCoordinateLiftMeasure i ν:=by
  apply Measure.AbsolutelyContinuous.mk
  intro E hE h0
  unfold actualCoordinateLiftMeasure at h0
  unfold actualCoordinateHeatLift
  rw [Measure.map_apply (actualCoordinateMerge_continuous i).measurable hE] at h0 ⊢
  exact withDensity_absolutelyContinuous _ _ h0

theorem actualCoordinate_abs_elapsed {n:ℕ}(i:Fin (n+1))(c:Clock)(z:SpaceTime (n+1))
    (Ω:Set (SpaceTime 1))(p:SpatialPath 1):
    |timeValue (exitPoint c Ω (actualCoordinateProject i z) p).2-timeValue z.2|=
      ((exitTime c Ω (actualCoordinateProject i z) p).toNNReal:ℝ):=by
  unfold exitPoint trajectory
  cases c
  · change |timeValue z.2-((exitTime Clock.backward Ω (actualCoordinateProject i z) p).toNNReal:ℝ)-timeValue z.2|=_
    rw [show ∀x y:ℝ,x-y-x= -y by intros;ring,abs_neg,abs_of_nonneg (by positivity)]
  · change |timeValue z.2+((exitTime Clock.forward Ω (actualCoordinateProject i z) p).toNNReal:ℝ)-timeValue z.2|=_
    rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]

/-- Exact test-function identity at a genuine positive exit time.
This produces the literal Gaussian-times-retained exit law from
the independent Wiener factors, rather than only AC. -/
theorem actualCoordinateHeatLift_eq_caloric {n:ℕ}(i:Fin (n+1))(c:Clock)
    {Ω:Set (SpaceTime 1)}(hΩ:IsOpen Ω){z:SpaceTime (n+1)}(hz:actualCoordinateProject i z∈Ω):
    actualCoordinateHeatLift i z (caloricMeasure (wienerMeasure 1) c Ω (actualCoordinateProject i z))=
      caloricMeasure (wienerMeasure (n+1)) c (actualCoordinateProject i ⁻¹' Ω) z:=by
  let z₀:=actualCoordinateProject i z
  let x':=actualCoordinateDrop i z.1
  let W:=wienerMeasure 1
  let V:=wienerMeasure n
  let τ:=exitTime c Ω z₀
  let Y:=exitPoint c Ω z₀
  let t (p:SpatialPath 1):ℝ≥0:=(τ p).toNNReal
  let ν:=caloricMeasure W c Ω z₀
  let m:=actualCoordinateMerge i
  let D:={p:SpatialPath 1|τ p≠⊤}
  have hM:= (actualCoordinateMerge_continuous i).measurable
  have hY:Measurable Y:=exitPoint_measurable hΩ z₀
  have hτ:Measurable τ:=exitTime_measurable hΩ z₀
  have ht:Measurable t:=ENNReal.measurable_toNNReal.comp hτ
  have hD:MeasurableSet D:=(hτ (measurableSet_singleton _)).compl
  have hΩ':IsOpen (actualCoordinateProject i ⁻¹' Ω):=hΩ.preimage (actualCoordinateProject_continuous i)
  apply Measure.ext
  intro E hE
  let H:SpaceTime (n+1)→ℝ≥0∞:=E.indicator (fun _=>1)
  have hH:Measurable H:=measurable_const.indicator hE
  let H' (w:SpaceTime 1×Spatial n):ℝ≥0∞:=H (m w)*actualCoordinateHeatWeight i z w
  have hH':Measurable H':=(hH.comp hM).mul (actualCoordinateHeatWeight_measurable i z)
  let L (pq:SpatialPath 1×SpatialPath n):ℝ≥0∞:=
    (D.indicator (fun p=>H (m (Y p,x'+√(2:ℝ) • pq.2 (t p)))) pq.1)
  have hP:Measurable (fun pq:SpatialPath 1×SpatialPath n=>x'+√(2:ℝ) • pq.2 (t pq.1)):=by
    have hEval:Continuous (fun qu:SpatialPath n×ℝ≥0=>qu.1 qu.2):=by fun_prop
    have he:Measurable (fun pq:SpatialPath 1×SpatialPath n=>pq.2 (t pq.1)):=
      hEval.measurable.comp (measurable_snd.prodMk (ht.comp measurable_fst))
    exact measurable_const.add (he.const_smul (√(2:ℝ)))
  have hL:Measurable L:=by
    have he:L=(Prod.fst ⁻¹' D).indicator (fun pq:SpatialPath 1×SpatialPath n=>H (m (Y pq.1,x'+√(2:ℝ) • pq.2 (t pq.1)))):=by
      funext pq
      simp [L,Set.indicator_apply]
    rw [he]
    exact (hH.comp (hM.comp ((hY.comp measurable_fst).prodMk hP))).indicator (hD.preimage measurable_fst)
  have hInput:actualCoordinateHeatLift i z ν E=∫⁻ y,∫⁻ v,H' (y,v) ∂volume ∂ν:=by
    unfold actualCoordinateHeatLift
    rw [←lintegral_indicator_one hE]
    change (∫⁻ y,H y ∂Measure.map m ((ν.prod volume).withDensity (actualCoordinateHeatWeight i z)))=_
    rw [lintegral_map hH hM]
    change (∫⁻ w,(H∘m) w ∂(ν.prod volume).withDensity (actualCoordinateHeatWeight i z))=_
    rw [lintegral_withDensity_eq_lintegral_mul _ (actualCoordinateHeatWeight_measurable i z) (hH.comp hM)]
    have he:(actualCoordinateHeatWeight i z * (H∘m))=H':=by funext w;exact mul_comm _ _
    rw [he]
    exact lintegral_prod _ hH'.aemeasurable
  have hOut:caloricMeasure (wienerMeasure (n+1)) c (actualCoordinateProject i ⁻¹' Ω) z E=
      ∫⁻ p,∫⁻ q,L (p,q) ∂V ∂W:=by
    rw [←lintegral_indicator_one hE,caloricMeasure]
    change (∫⁻ y,H y ∂Measure.map (exitPoint c (actualCoordinateProject i ⁻¹' Ω) z)
      ((wienerMeasure (n+1)).restrict (finiteExitSet c (actualCoordinateProject i ⁻¹' Ω) z)))=_
    rw [lintegral_map hH (exitPoint_measurable (c:=c) hΩ' z),
      ←lintegral_indicator (finiteExitSet_measurable (c:=c) hΩ' z)]
    have he:(finiteExitSet c (actualCoordinateProject i ⁻¹' Ω) z).indicator (H∘exitPoint c (actualCoordinateProject i ⁻¹' Ω) z)=
        L∘actualSplitPath i:=by
      funext p
      rw [Function.comp_apply,Set.indicator_apply]
      unfold L
      rw [Set.indicator_apply]
      have hFin:p∈finiteExitSet c (actualCoordinateProject i ⁻¹' Ω) z↔(actualSplitPath i p).1∈D:=by
        change exitTime c (actualCoordinateProject i ⁻¹' Ω) z p≠⊤↔_
        rw [actualCoordinate_exitTime]
        rfl
      simp only [hFin]
      split_ifs
      · exact congrArg H (actualCoordinate_exitPoint i c Ω z p)
      · rfl
    change (∫⁻ p,(finiteExitSet c (actualCoordinateProject i ⁻¹' Ω) z).indicator (H∘exitPoint c (actualCoordinateProject i ⁻¹' Ω) z) p ∂wienerMeasure (n+1))=_
    rw [he]
    change (∫⁻ p,L (actualSplitPath i p) ∂wienerMeasure (n+1))=_
    rw [←lintegral_map hL (actualSplitPath_measurable i),actualSplitPath_wiener_map]
    exact lintegral_prod _ hL.aemeasurable
  rw [hInput,hOut]
  have hInner:Measurable (fun y:SpaceTime 1=>∫⁻v,H' (y,v) ∂(volume:Measure (Spatial n))):=
    hH'.lintegral_prod_right
  change (∫⁻ y,∫⁻v,H' (y,v) ∂volume ∂Measure.map Y (W.restrict D))=_
  rw [lintegral_map hInner hY,←lintegral_indicator hD]
  apply lintegral_congr_ae
  filter_upwards [wiener_zero_ae (wienerLaw_actual 1)] with p hp0
  by_cases hp:p∈D
  · have hfin:τ p≠⊤:=hp
    have hpT:0<t p:=ENNReal.toNNReal_pos (exitTime_pos_of_start_inside hΩ hz hp0).ne' hfin
    rw [Set.indicator_of_mem hp]
    have hLaw:=freePosition_heatLaw (wienerLaw_actual n) x' hpT
    let U (v:Spatial n):ℝ≥0∞:=H (m (Y p,v))
    have hU:Measurable U:=hH.comp (hM.comp measurable_prodMk_left)
    have hElapsed:=actualCoordinate_abs_elapsed i c z Ω p
    have he:(fun v=>H' (Y p,v))=fun v=>ENNReal.ofReal (heatKernel (v-x') (t p:ℝ))*U v:=by
      funext v
      unfold H' actualCoordinateHeatWeight U
      change _*ENNReal.ofReal (heatKernel (v-x') |timeValue (Y p).2-timeValue z.2|)=_
      rw [hElapsed,mul_comm]
    let g(v:Spatial n):=ENNReal.ofReal (heatKernel (v-x') (t p:ℝ))
    have hg:Measurable g:=ENNReal.measurable_ofReal.comp (heatKernel_measurable.comp
      ((measurable_id.sub measurable_const).prodMk measurable_const))
    rw [he]
    change (∫⁻ v,(g*U) v ∂volume)=_
    rw [←lintegral_withDensity_eq_lintegral_mul _ hg hU,←hLaw]
    have hMap:Measurable (fun q:SpatialPath n=>x'+√(2:ℝ) • q (t p)):=
      measurable_const.add ((ContinuousMap.measurable_eval (t p)).const_smul (√(2:ℝ)))
    rw [lintegral_map hU hMap]
    apply lintegral_congr
    intro q
    simp [L,hp,U]
  · simp only [Set.indicator_of_notMem hp]
    have hZero:(fun q:SpatialPath n=>L (p,q))=0:=by
      funext q
      simp [L,hp]
    rw [hZero]
    exact (lintegral_zero).symm

/-- Mass of a retained true reference piece is not lost after
adding independent Gaussian coordinates, provided its support is
strictly later than the pole. -/
theorem actualCoordinateHeatLift_mass {n:ℕ}(i:Fin (n+1))(z:SpaceTime (n+1))
    (ν:Measure (SpaceTime 1))
    (hν:∀ᵐ y ∂ν,timeValue y.2≠timeValue z.2):
    actualCoordinateHeatLift i z ν univ=ν univ:=by
  unfold actualCoordinateHeatLift
  rw [Measure.map_apply (actualCoordinateMerge_continuous i).measurable MeasurableSet.univ,
    preimage_univ,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    lintegral_prod _ (actualCoordinateHeatWeight_measurable i z).aemeasurable,←lintegral_one]
  apply lintegral_congr_ae
  filter_upwards [hν] with y hy
  have ht:0 < |timeValue y.2-timeValue z.2|:=abs_pos.mpr (sub_ne_zero.mpr hy)
  let u:=Real.toNNReal |timeValue y.2-timeValue z.2|
  have hu:0<u:=Real.toNNReal_pos.mpr ht
  have he:(u:ℝ)=|timeValue y.2-timeValue z.2|:=Real.coe_toNNReal _ ht.le
  have h:=freePosition_heatLaw (wienerLaw_actual n) (actualCoordinateDrop i z.1) hu
  have h1:=congrArg (fun μ:Measure (Spatial n)=>μ univ) h
  have hF:Measurable (fun q:SpatialPath n=>actualCoordinateDrop i z.1+√(2:ℝ) • q u):=
    measurable_const.add ((ContinuousMap.measurable_eval u).const_smul (√(2:ℝ)))
  rw [Measure.map_apply hF MeasurableSet.univ,preimage_univ,measure_univ,
    withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,he] at h1
  exact h1.symm

end Caloric.Actual
