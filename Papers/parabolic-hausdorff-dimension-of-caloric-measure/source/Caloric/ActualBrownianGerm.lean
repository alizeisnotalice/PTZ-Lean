import Caloric.ActualJointExit
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-! Genuine Brownian germ zero-one on continuous path space.
A Borel event in every strictly positive-time past is independent
of each shifted whole future; as shift↓0, actual paths converge
in compact-open topology, recovering the original whole law.
No unproved Blumenthal principle. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1500000

theorem actualGerm_shift_restrict_law {n:ℕ}(s:ℝ≥0)
    {A:Set (SpatialPath n)}{B:Set (CoordinatePast n s)}(hB:MeasurableSet B)
    (hA:A=coordPast s ⁻¹' B):
    Measure.map (spatialPathShift s) ((wienerMeasure n).restrict A)=
      (wienerMeasure n A)•wienerMeasure n:=by
  let P:=wienerMeasure n
  let F:=spatialPathShift (n:=n) s
  have hF:Measurable F:=spatialPathShift_measurable s
  have hLaw:=actual_shift_law_canonical (wienerLaw_actual n) s
  have hInd:=actual_full_future_indep_past (wienerLaw_actual n) s
  ext E hE
  rw [Measure.map_apply hF hE,Measure.restrict_apply (hF hE),Measure.smul_apply,smul_eq_mul,hA]
  rw [hInd.measure_inter_preimage_eq_mul E B hE hB,←Measure.map_apply hF hE,hLaw,mul_comm]

theorem actualGerm_shift_limit {n:ℕ}(p:SpatialPath n)(hp:p 0=0):
    Tendsto (fun s:ℝ≥0=>spatialPathShift s p) (𝓝[>] 0) (𝓝 p):=by
  have hC:Continuous (fun s:ℝ≥0=>spatialPathShift s p):=
    (spatialPathShift_joint_continuous n).comp (continuous_id.prodMk continuous_const)
  have he:spatialPathShift 0 p=p:=by
    apply ContinuousMap.ext
    intro t
    change p (0+t)-p 0=p t
    rw [zero_add,hp,sub_zero]
  have h:=hC.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds:𝓝[>] (0:ℝ≥0)≤𝓝 0)
  rwa [he] at h

theorem actualBrownian_germ_zero_one {n:ℕ}{A:Set (SpatialPath n)}
    (hG:∀s:ℝ≥0,0<s→∃ B:Set (CoordinatePast n s),MeasurableSet B∧A=coordPast s ⁻¹' B):
    wienerMeasure n A=0∨wienerMeasure n A=1:=by
  let P:=wienerMeasure n
  obtain ⟨B,hB,hAeq⟩:=hG 1 one_pos
  have hA:MeasurableSet A:=hAeq.symm ▸ (coordPast_measurable 1) hB
  have hFin:P A≠⊤:=measure_ne_top _ _
  have hR:(P.restrict A)=(P A)•P:=by
    letI:IsFiniteMeasure ((P A)•P):=by
      constructor
      rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
      exact hFin.lt_top
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro φ
    let g(s:ℝ≥0)(p:SpatialPath n):ℝ:=φ (spatialPathShift s p)
    have hPoint:∀ᵐ p∂P.restrict A,Tendsto (fun s=>g s p) (𝓝[>] 0) (𝓝 (φ p)):=by
      filter_upwards [ae_restrict_of_ae (wiener_zero_ae (wienerLaw_actual n))] with p hp
      exact φ.continuous.continuousAt.tendsto.comp (actualGerm_shift_limit p hp)
    have hConv:Tendsto (fun s:ℝ≥0=>∫p,g s p∂P.restrict A) (𝓝[>] 0)
        (𝓝 (∫p,φ p∂P.restrict A)):=by
      apply tendsto_integral_filter_of_dominated_convergence (fun _=>‖φ‖)
      · exact Filter.Eventually.of_forall fun s=>(φ.continuous.measurable.comp (spatialPathShift_measurable s)).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun s=>ae_of_all _ fun p=>φ.norm_coe_le_norm _
      · exact integrable_const _
      · exact hPoint
    have hEq:∀ᶠs:ℝ≥0 in 𝓝[>] 0,(∫p,g s p∂P.restrict A)=∫p,φ p∂((P A)•P):=by
      filter_upwards [self_mem_nhdsWithin] with s hs
      obtain ⟨B',hB',hEq'⟩:=hG s hs
      have hLaw:=actualGerm_shift_restrict_law s hB' hEq'
      have hMap:∫p,φ p∂Measure.map (spatialPathShift s) (P.restrict A)=∫p,g s p∂P.restrict A:=
        integral_map (spatialPathShift_measurable s).aemeasurable φ.continuous.measurable.aestronglyMeasurable
      rw [hLaw] at hMap
      exact hMap.symm
    have hConst:Tendsto (fun _:ℝ≥0=>∫p,φ p∂((P A)•P)) (𝓝[>] 0)
        (𝓝 (∫p,φ p∂P.restrict A)):=hConv.congr' hEq
    exact tendsto_nhds_unique tendsto_const_nhds hConst |>.symm
  have he:=congrArg (fun M:Measure (SpatialPath n)=>M A) hR
  rw [Measure.restrict_apply hA,inter_self,Measure.smul_apply,smul_eq_mul] at he
  by_cases h0:P A=0
  · exact Or.inl h0
  · right
    have hEq:(P A)*1=(P A)*(P A):=by rwa [mul_one]
    exact ((ENNReal.mul_right_inj h0 hFin).1 hEq).symm

end Caloric.Actual
