import Caloric.ActualJWExteriorTestLimit

/-! Actual weak exit law limit for an arbitrary monotone increasing
sequence of bounded spatial open domains with bounded union.
The genuine first times increase to the union exit and actual
exit locations converge by continuous Wiener paths. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction
namespace Caloric.Actual
open Set Filter Metric MeasureTheory

theorem jw_harmonic_increasing_test_tendsto {n:ℕ}(hn:0<n)
    (U:ℕ→Set (Spatial n))(hU:∀N,IsOpen (U N))(hM:Monotone U)
    {D:Set (Spatial n)}(hD:D=⋃N,U N)(hB:Bornology.IsBounded D)
    (x:Spatial n)(f:Spatial n→ᵇℝ):
    Tendsto (fun N=>∫y,f y∂harmonicMeasure (U N) x) atTop
      (𝓝 (∫y,f y∂harmonicMeasure D x)):=by
  have hO:IsOpen D:=hD.symm ▸ isOpen_iUnion hU
  have hUB(N:ℕ):Bornology.IsBounded (U N):=
    hB.subset (hD.symm ▸ subset_iUnion U N)
  have hSup(p:SpatialPath n):harmonicExitTime D x p=⨆N,harmonicExitTime (U N) x p:=by
    have he:harmonicCylinder D=⋃N,harmonicCylinder (U N):=by
      unfold harmonicCylinder
      rw [hD,Set.preimage_iUnion]
    unfold harmonicExitTime
    rw [he]
    exact actual_exitTime_iUnion_mono _ (fun N=>harmonicCylinder_open (hU N))
      (fun i j hij z hz=>hM hij hz) (harmonicPole x) p
  have hPoint(p:SpatialPath n)(hFin:harmonicExitTime D x p≠∞):
      Tendsto (fun N=>harmonicExitPoint (U N) x p) atTop (𝓝 (harmonicExitPoint D x p)):=by
    have hMono:Monotone (fun N=>harmonicExitTime (U N) x p):=by
      intro i j hij
      exact exitTime_mono_domain (harmonicCylinder_open (hU i)) (harmonicCylinder_open (hU j))
        (fun z hz=>hM hij hz) (harmonicPole x) p
    have ht:=tendsto_atTop_iSup hMono
    rw [←hSup p] at ht
    have hT:= (ENNReal.tendsto_toNNReal hFin).comp ht
    simp_rw [harmonicExitPoint_formula]
    exact (continuous_const.add (p.continuous.const_smul (Real.sqrt 2))).continuousAt.tendsto.comp hT
  rw [ellipticExitTest_eq_path hn hO hB x f]
  simp_rw [fun N=>ellipticExitTest_eq_path hn (hU N) (hUB N) x f]
  apply tendsto_integral_of_dominated_convergence (fun _=>‖f‖)
  · intro N
    exact (f.continuous.measurable.comp (harmonicExitPoint_measurable (hU N) x)).aestronglyMeasurable
  · exact integrable_const _
  · intro N
    exact ae_of_all _ fun p=>f.norm_coe_le_norm _
  · filter_upwards [ellipticExitTime_finite_all hn hO hB x] with p hp
    exact f.continuous.continuousAt.tendsto.comp (hPoint p hp)

theorem jwComplexExit_increasing_test_tendsto
    (U:ℕ→Set ℂ)(hU:∀N,IsOpen (U N))(hM:Monotone U)
    {D:Set ℂ}(hD:D=⋃N,U N)(hB:Bornology.IsBounded D)
    (x:ℂ)(f:ℂ→ᵇℝ):
    Tendsto (fun N=>∫y,f y∂jwComplexExit (U N) x) atTop
      (𝓝 (∫y,f y∂jwComplexExit D x)):=by
  let V:ℕ→Set (Spatial 2):=fun N=>diskCoordinate ⁻¹' U N
  let A:=diskCoordinate ⁻¹' D
  let g:Spatial 2→ᵇℝ:=f.compContinuous ⟨diskCoordinate,diskCoordinate.continuous⟩
  have hA:A=⋃N,V N:=by unfold A V;rw [hD,Set.preimage_iUnion]
  have h:=jw_harmonic_increasing_test_tendsto (by norm_num:0<(2:ℕ)) V
    (fun N=>(hU N).preimage diskCoordinate.continuous) (fun i j hij=>preimage_mono (hM hij))
    hA (complexChart_bounded hB) (diskCoordinate.symm x) g
  unfold jwComplexExit
  simp_rw [integral_map diskCoordinate.continuous.measurable.aemeasurable
    f.continuous.measurable.aestronglyMeasurable]
  exact h

end Caloric.Actual
