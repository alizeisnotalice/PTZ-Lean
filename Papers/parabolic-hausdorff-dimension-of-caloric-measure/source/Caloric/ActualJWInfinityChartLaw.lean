import Caloric.ActualJWInversionDimension
import Caloric.ActualHarmonicDisk

/-! Exact actual stochastic spatial translation law, then chart at
infinity for a Möbius transformed compact complement. This measure is
the boundary exit law in the honest conformal chart at infinity; the
analytic equivalence to log equilibrium still requires the separately
proved Green/Perron uniqueness. Source-only. -/
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory ProbabilityTheory
namespace Caloric.Actual
open Set Filter Metric MeasureTheory ProbabilityTheory Complex
set_option maxHeartbeats 1400000

theorem harmonicExit_translate_time {n:ℕ}(D:Set (Spatial n))(a y:Spatial n)
    (p:SpatialPath n):
    harmonicExitTime ((fun w:Spatial n=>a+w) ⁻¹' D) y p=harmonicExitTime D (a+y) p:=by
  have hEq:hitTimes .forward (harmonicCylinder ((fun w:Spatial n=>a+w) ⁻¹' D))
      (harmonicPole y) p=hitTimes .forward (harmonicCylinder D) (harmonicPole (a+y)) p:=by
    ext t
    change (a+(y+√(2:ℝ)•p t)∉D)↔(a+y+√(2:ℝ)•p t∉D)
    rw [add_assoc]
  unfold harmonicExitTime exitTime
  rw [hEq]

theorem harmonicExit_translate_point {n:ℕ}(D:Set (Spatial n))(a y:Spatial n)
    (p:SpatialPath n):
    a+harmonicExitPoint ((fun w:Spatial n=>a+w) ⁻¹' D) y p=
      harmonicExitPoint D (a+y) p:=by
  rw [harmonicExitPoint_formula,harmonicExitPoint_formula,harmonicExit_translate_time,add_assoc]

theorem harmonicMeasure_translate_actual {n:ℕ}{D:Set (Spatial n)}(hD:IsOpen D)
    (a y:Spatial n):
    Measure.map (fun w:Spatial n=>a+w)
      (harmonicMeasure ((fun w:Spatial n=>a+w) ⁻¹' D) y)=harmonicMeasure D (a+y):=by
  let T:Spatial n→Spatial n:=fun w=>a+w
  have hT:Measurable T:=(continuous_const.add continuous_id).measurable
  have hU:IsOpen (T ⁻¹' D):=hD.preimage (continuous_const.add continuous_id)
  unfold harmonicMeasure
  rw [Measure.map_map hT (harmonicExitPoint_measurable hU y)]
  simp_rw [harmonicExit_translate_time]
  congr 1
  funext p
  exact harmonicExit_translate_point D a y p

/-- Same actual complex exit law as the analytic chart formulation
of the separate Perron theorem. -/
def jwComplexExit (D:Set ℂ)(z:ℂ):Measure ℂ:=
  Measure.map diskCoordinate (harmonicMeasure (diskCoordinate ⁻¹' D) (diskCoordinate.symm z))

theorem jwComplexExit_translate (D:Set ℂ)(hD:IsOpen D)(a y:ℂ):
    Measure.map (fun w:ℂ=>a+w) (jwComplexExit ((fun w:ℂ=>a+w) ⁻¹' D) y)=
      jwComplexExit D (a+y):=by
  let a':Spatial 2:=diskCoordinate.symm a
  let y':Spatial 2:=diskCoordinate.symm y
  let S:Set (Spatial 2):=diskCoordinate ⁻¹' D
  have hS:IsOpen S:=hD.preimage diskCoordinate.continuous
  have hPre:diskCoordinate ⁻¹' ((fun w:ℂ=>a+w) ⁻¹' D)=
      (fun w:Spatial 2=>a'+w) ⁻¹' S:=by
    ext w
    change a+diskCoordinate w∈D ↔ diskCoordinate (a'+w)∈D
    rw [map_add]
    simp [a']
  have hT:Measurable (fun w:ℂ=>a+w):=(continuous_const.add continuous_id).measurable
  have hT':Measurable (fun w:Spatial 2=>a'+w):=(continuous_const.add continuous_id).measurable
  unfold jwComplexExit
  rw [hPre,Measure.map_map hT diskCoordinate.continuous.measurable]
  have hComp:(fun w:ℂ=>a+w)∘diskCoordinate=
      diskCoordinate∘(fun w:Spatial 2=>a'+w):=by
    funext w
    simp [Function.comp_def,a',map_add]
  rw [hComp,←Measure.map_map diskCoordinate.continuous.measurable hT',
    harmonicMeasure_translate_actual hS]
  congr 2
  simp [a',map_add]

/-- Actual first-exit law as measured in the inversion chart of infinity.
For the compact K constructed from an original bounded D at interior
x, its chart is exactly D-x. Boundary points in this chart are sent
back to the physical exterior compact by z↦z⁻¹. -/
def jwInfinityChartLaw (K:Set ℂ):Measure ℂ:=
  Measure.map (fun z:ℂ=>z⁻¹) (jwComplexExit (jwInfinityChart K) 0)

theorem jwInfinityChartLaw_original {D:Set ℂ}(hD:IsOpen D){x:ℂ}(hx:x∈D):
    jwInfinityChartLaw (jwInvertedCompact D x)=Measure.map (jwInvertAround x) (jwComplexExit D x):=by
  unfold jwInfinityChartLaw
  rw [jwInfinityChart_original hx]
  have hTr:=jwComplexExit_translate D hD x 0
  rw [add_zero] at hTr
  have hM:Measurable (fun w:ℂ=>x+w):=(continuous_const.add continuous_id).measurable
  rw [←hTr,Measure.map_map (jwInvertAround_measurable x) hM]
  congr 1
  funext z
  simp [Function.comp_def,jwInvertAround]

/-- Exact finite-pole target transfer from dimension-one full carrier
of the original chart-at-infinity law. Neither a planar dimension
theorem nor the equality with log equilibrium is assumed as a
proved fact here. -/
theorem jw_original_carrier_of_infinity {D:Set (Spatial 2)}(hD:IsOpen D)
    {x:Spatial 2}(hx:x∈D)
    {A:Set ℂ}(hA:MeasurableSet A)
    (hFull:jwInfinityChartLaw (jwInvertedCompact (diskCoordinate '' D) (diskCoordinate x)) Aᶜ=0)
    (hDim:dimH A≤1):
    ∃E:Set (Spatial 2),MeasurableSet E∧harmonicMeasure D x Eᶜ=0∧dimH E≤1:=by
  let U:=diskCoordinate '' D
  have hU:IsOpen U:=diskCoordinate.toHomeomorph.isOpenMap D hD
  have hxU:diskCoordinate x∈U:=mem_image_of_mem _ hx
  rw [jwInfinityChartLaw_original hU hxU] at hFull
  obtain ⟨F,hF,hFfull,hFdim⟩:=jw_inversion_pullback_full_carrier (diskCoordinate x)
    (jwComplexExit U (diskCoordinate x)) hA hFull hDim
  let E:=diskCoordinate ⁻¹' F
  refine ⟨E,hF.preimage diskCoordinate.continuous.measurable,?_,?_⟩
  · have hPre:diskCoordinate ⁻¹' U=D:=by
      unfold U
      rw [Set.preimage_image_eq _ diskCoordinate.injective]
    unfold jwComplexExit at hFfull
    rw [hPre,LinearIsometryEquiv.symm_apply_apply,
      Measure.map_apply diskCoordinate.continuous.measurable hF.compl] at hFfull
    exact hFfull
  · have hEq:E=diskCoordinate.symm '' F:=by
      ext z
      simp only [E,mem_preimage,mem_image]
      constructor
      · intro hz;exact ⟨diskCoordinate z,hz,diskCoordinate.symm_apply_apply z⟩
      · rintro ⟨w,hw,rfl⟩;simpa using hw
    rw [hEq,diskCoordinate.symm.isometry.dimH_image]
    exact hFdim

end Caloric.Actual
