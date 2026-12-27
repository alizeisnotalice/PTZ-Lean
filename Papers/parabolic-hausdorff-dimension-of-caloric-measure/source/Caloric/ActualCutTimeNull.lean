import Caloric.ActualLocalObstacleTransfer
import Caloric.ActualCoordinateLiftGeometry

/-! Null deterministic time cuts of any spatially Lebesgue-null
obstacle, in either actual clock orientation and any dimension.
Also true coordinate cylinders of a one-dimensional null carrier.
Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1500000

theorem actual_cut_time_null {n:ℕ}(c:Clock){Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    {z:SpaceTime n}(hz:z∈Ω){C:Set (Spatial n)}(hC:MeasurableSet C)
    (hNull:(volume:Measure (Spatial n)) C=0)(a:ℝ):
    caloricMeasure (wienerMeasure n) c Ω z {y|y.1∈C∧timeValue y.2=a}=0:=by
  let E:Set (SpaceTime n):= {y|y.1∈C∧timeValue y.2=a}
  have hE:MeasurableSet E:=(measurable_fst hC).inter
    (measurableSet_eq_fun (continuous_timeValue.measurable.comp measurable_snd) measurable_const)
  let u:=Real.toNNReal |a-timeValue z.2|
  by_cases hu:u=0
  · rw [caloricMeasure_finiteExitTarget _ c hΩ z hE]
    have hAE:∀ᵐ p ∂wienerMeasure n,p∉finiteExitTarget c Ω z E:=by
      filter_upwards [wiener_zero_ae (wienerLaw_actual n)] with p hp
      intro h
      obtain ⟨hFin,hC',hT⟩:=h
      have hU:(exitTime c Ω z p).toNNReal=u:=by
        apply NNReal.eq
        have hEq:|timeValue (exitPoint c Ω z p).2-timeValue z.2|=((exitTime c Ω z p).toNNReal:ℝ):=by
          unfold exitPoint trajectory
          cases c
          · change |timeValue z.2-((exitTime Clock.backward Ω z p).toNNReal:ℝ)-timeValue z.2|=_
            rw [show ∀x y:ℝ,x-y-x= -y by intros;ring,abs_neg,abs_of_nonneg (by positivity)]
          · change |timeValue z.2+((exitTime Clock.forward Ω z p).toNNReal:ℝ)-timeValue z.2|=_
            rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]
        rw [hT] at hEq
        exact hEq.symm.trans (Real.coe_toNNReal _ (abs_nonneg _)).symm
      exact (ENNReal.toNNReal_pos (exitTime_pos_of_start_inside hΩ hz hp).ne' hFin).ne' (hU.trans hu)
    have hh:=ae_iff.mp hAE
    simp only [not_not] at hh
    change wienerMeasure n (finiteExitTarget c Ω z E)=0 at hh
    exact hh
  · have huP:0<u:=pos_iff_ne_zero.mpr hu
    let F(p:SpatialPath n):=z.1+√(2:ℝ) • p u
    have hF:Measurable F:=measurable_const.add ((ContinuousMap.measurable_eval u).const_smul (√(2:ℝ)))
    have h:=freePosition_heatLaw (wienerLaw_actual n) z.1 huP
    have hZero:Measure.map F (wienerMeasure n) C=0:=by
      change Measure.map (fun p:SpatialPath n=>z.1+√(2:ℝ) • p u) (wienerMeasure n) C=0
      rw [h]
      exact withDensity_absolutelyContinuous _ _ hNull
    rw [Measure.map_apply hF hC] at hZero
    rw [caloricMeasure_finiteExitTarget _ c hΩ z hE]
    apply le_antisymm _ zero_le
    refine (measure_mono ?_).trans_eq hZero
    intro p h
    obtain ⟨hFin,hC',hT⟩:=h
    have hU:(exitTime c Ω z p).toNNReal=u:=by
      apply NNReal.eq
      have hEq:|timeValue (exitPoint c Ω z p).2-timeValue z.2|=((exitTime c Ω z p).toNNReal:ℝ):=by
        unfold exitPoint trajectory
        cases c
        · change |timeValue z.2-((exitTime Clock.backward Ω z p).toNNReal:ℝ)-timeValue z.2|=_
          rw [show ∀x y:ℝ,x-y-x= -y by intros;ring,abs_neg,abs_of_nonneg (by positivity)]
        · change |timeValue z.2+((exitTime Clock.forward Ω z p).toNNReal:ℝ)-timeValue z.2|=_
          rw [add_sub_cancel_left,abs_of_nonneg (by positivity)]
      rw [hT] at hEq
      exact hEq.symm.trans (Real.coe_toNNReal _ (abs_nonneg _)).symm
    change F p∈C
    change z.1+√(2:ℝ) • p ((exitTime c Ω z p).toNNReal)∈C at hC'
    rwa [hU] at hC'

/-- A single spatial coordinate cylinder of a true Lebesgue-null
real carrier remains null in any finite-dimensional Euclidean
volume; no projection of a higher-dimensional null set is used. -/
theorem actual_coordinate_null_carrier {n:ℕ}(i:Fin (n+1)){C:Set ℝ}
    (hC:MeasurableSet C)(hNull:(volume:Measure ℝ) C=0):
    (volume:Measure (Spatial (n+1))) {x|x i∈C}=0:=by
  let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>ℝ) i
  have he:=volume_preserving_piFinSuccAbove (fun _:Fin (n+1)=>ℝ) i
  let F:=e∘(@WithLp.ofLp 2 (Fin (n+1)→ℝ))
  have hF:MeasurePreserving F:=he.comp (PiLp.volume_preserving_ofLp (Fin (n+1)))
  have hSet:{x:Spatial (n+1)|x i∈C}=F⁻¹'(C×ˢ(univ:Set (Fin n→ℝ))):=by
    ext x
    change (x i∈C)↔x i∈C∧True
    simp
  rw [hSet,←Measure.map_apply hF.measurable (hC.prod MeasurableSet.univ),hF.map_eq]
  change ((volume:Measure ℝ).prod (volume:Measure (Fin n→ℝ))) (C×ˢuniv)=0
  rw [Measure.prod_prod,hNull,zero_mul]

end Caloric.Actual
