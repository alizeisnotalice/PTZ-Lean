import Caloric.ActualJWPointRemoval
import Caloric.ActualHarmonicTruncation

/-! Exact finite exterior to increasing ball truncations, testing
after actual inversion. Finite original exits eventually agree
along the same continuous path. If an original path never exits,
its bounded truncations exit at radius at least N and invert to
zero. Tests vanishing at zero remove that contribution. This
proves a limit for subprobability original exterior law, without
assuming recurrence. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction
namespace Caloric.Actual
open Set Filter Metric MeasureTheory ProbabilityTheory Complex
set_option maxHeartbeats 1800000

theorem jwComplexExit_test_path {D:Set ℂ}(hD:IsOpen D)(z:ℂ)(f:ℂ→ᵇℝ):
    (∫w,f w∂jwComplexExit D z)=
      ∫p:SpatialPath 2,if harmonicExitTime (diskCoordinate ⁻¹' D) (diskCoordinate.symm z) p≠∞
        then f (diskCoordinate (harmonicExitPoint (diskCoordinate ⁻¹' D) (diskCoordinate.symm z) p))
        else 0 ∂wienerMeasure 2:=by
  let V:=diskCoordinate ⁻¹' D
  let x:=diskCoordinate.symm z
  let A:={p:SpatialPath 2|harmonicExitTime V x p≠∞}
  have hV:IsOpen V:=hD.preimage diskCoordinate.continuous
  have hA:MeasurableSet A:=(harmonicExitTime_measurable hV x) (measurableSet_singleton (∞:ℝ≥0∞)).compl
  unfold jwComplexExit harmonicMeasure
  rw [Measure.map_map diskCoordinate.continuous.measurable (harmonicExitPoint_measurable hV x)]
  rw [integral_map (diskCoordinate.continuous.measurable.comp (harmonicExitPoint_measurable hV x)).aemeasurable
    f.continuous.measurable.aestronglyMeasurable,←integral_indicator hA]
  apply integral_congr_ae
  exact ae_of_all _ (fun p=>by simp [Set.indicator,Function.comp_def,A,V,x])

theorem jwComplexExit_inv_test_path {D:Set ℂ}(hD:IsOpen D)(z:ℂ)(f:ℂ→ᵇℝ):
    (∫w,f w∂Measure.map (Inv.inv:ℂ→ℂ) (jwComplexExit D z))=
      ∫p:SpatialPath 2,if harmonicExitTime (diskCoordinate ⁻¹' D) (diskCoordinate.symm z) p≠∞
        then f ((diskCoordinate (harmonicExitPoint (diskCoordinate ⁻¹' D) (diskCoordinate.symm z) p))⁻¹)
        else 0 ∂wienerMeasure 2:=by
  let V:=diskCoordinate ⁻¹' D
  let x:=diskCoordinate.symm z
  let A:={p:SpatialPath 2|harmonicExitTime V x p≠∞}
  have hV:IsOpen V:=hD.preimage diskCoordinate.continuous
  have hA:MeasurableSet A:=(harmonicExitTime_measurable hV x) (measurableSet_singleton (∞:ℝ≥0∞)).compl
  unfold jwComplexExit harmonicMeasure
  rw [Measure.map_map diskCoordinate.continuous.measurable (harmonicExitPoint_measurable hV x),
    Measure.map_map measurable_inv (diskCoordinate.continuous.measurable.comp (harmonicExitPoint_measurable hV x))]
  rw [integral_map (measurable_inv.comp (diskCoordinate.continuous.measurable.comp
      (harmonicExitPoint_measurable hV x))).aemeasurable f.continuous.measurable.aestronglyMeasurable,
      ←integral_indicator hA]
  apply integral_congr_ae
  exact ae_of_all _ (fun p=>by simp [Set.indicator,Function.comp_def,A,V,x])

theorem jwComplexTruncate_preimage (D:Set ℂ)(N:ℕ):
    diskCoordinate ⁻¹' (D∩ball 0 (N:ℝ))=harmonicTruncated (diskCoordinate ⁻¹' D) N:=by
  ext x
  simp [harmonicTruncated,mem_ball,dist_zero_right]

theorem harmonicTruncated_eventually_same_exit {n:ℕ}{D:Set (Spatial n)}
    (hD:IsOpen D)(x:Spatial n)(p:SpatialPath n)
    (hFin:harmonicExitTime D x p≠∞):
    ∀ᶠN:ℕ in atTop,harmonicExitTime (harmonicTruncated D N) x p=harmonicExitTime D x p∧
      harmonicExitPoint (harmonicTruncated D N) x p=harmonicExitPoint D x p:=by
  let τ:ℝ≥0:=(harmonicExitTime D x p).toNNReal
  let F:ℝ≥0→Spatial n:=fun u=>x+√(2:ℝ)•p u
  have hF:Continuous F:=by dsimp [F];fun_prop
  have hC:IsCompact (F '' Icc 0 τ):=isCompact_Icc.image hF
  obtain ⟨R,hR⟩:=hC.isBounded.subset_ball (0:Spatial n)
  obtain ⟨N0,hN0⟩:=exists_nat_gt R
  filter_upwards [eventually_ge_atTop N0] with N hN
  apply harmonicTruncated_same_exit hD x p hFin
  intro u hu
  have hin:F u∈ball 0 R:=hR (mem_image_of_mem F ⟨zero_le,hu⟩)
  exact ball_subset_ball (hN0.le.trans (by exact_mod_cast hN)) hin

theorem harmonicTruncated_no_exit_large {n:ℕ}{D:Set (Spatial n)}
    (hD:IsOpen D)(x:Spatial n)(p:SpatialPath n)
    (hNo:harmonicExitTime D x p=∞){N:ℕ}
    (hFin:harmonicExitTime (harmonicTruncated D N) x p≠∞):
    (N:ℝ)≤‖harmonicExitPoint (harmonicTruncated D N) x p‖:=by
  have hIn:harmonicExitPoint (harmonicTruncated D N) x p∈D:=by
    rw [harmonicExitPoint_formula]
    apply harmonic_before_exit hD
    rw [hNo]
    exact ENNReal.coe_lt_top
  have hOut:=harmonic_exit_outside (harmonicTruncated_open hD N) hFin
  by_contra! h
  exact hOut ⟨hIn,by simpa [mem_ball,dist_zero_right] using h⟩

/-- Full actual inverted test limit, with only the datum f(0)=0.
The physical measure is genuinely the finite-exit submeasure.
No total mass equality is assumed, even for an unbounded D. -/
theorem jwExterior_inv_test_tendsto {D:Set ℂ}(hD:IsOpen D)(z:ℂ)
    (f:ℂ→ᵇℝ)(hf0:f 0=0):
    Tendsto (fun N:ℕ=>∫w,f w∂Measure.map (Inv.inv:ℂ→ℂ)
      (jwComplexExit (D∩ball 0 (N:ℝ)) z)) atTop
      (𝓝 (∫w,f w∂Measure.map (Inv.inv:ℂ→ℂ) (jwComplexExit D z))) :=by
  let V:=diskCoordinate ⁻¹' D
  let x:=diskCoordinate.symm z
  let P:=wienerMeasure 2
  let F(N:ℕ)(p:SpatialPath 2):ℝ:=
    f ((diskCoordinate (harmonicExitPoint (harmonicTruncated V N) x p))⁻¹)
  let H(p:SpatialPath 2):ℝ:=
    if harmonicExitTime V x p≠∞ then f ((diskCoordinate (harmonicExitPoint V x p))⁻¹) else 0
  have hV:IsOpen V:=hD.preimage diskCoordinate.continuous
  have hFin(N:ℕ):∀ᵐp∂P,harmonicExitTime (harmonicTruncated V N) x p≠∞:=
    ellipticExitTime_finite_all (by norm_num) (harmonicTruncated_open hV N)
      (harmonicTruncated_bounded V N) x
  have hEq(N:ℕ):(∫w,f w∂Measure.map (Inv.inv:ℂ→ℂ)
      (jwComplexExit (D∩ball 0 (N:ℝ)) z))=∫p,F N p∂P:=by
    rw [jwComplexExit_inv_test_path (hD.inter isOpen_ball),jwComplexTruncate_preimage]
    apply integral_congr_ae
    filter_upwards [hFin N] with p hp
    simp [F,x,V,hp]
  simp_rw [hEq]
  rw [jwComplexExit_inv_test_path hD]
  change Tendsto (fun N:ℕ=>∫p,F N p∂P) atTop (𝓝 (∫p,H p∂P))
  apply tendsto_integral_of_dominated_convergence (fun _=>‖f‖)
  · intro N
    exact (f.continuous.measurable.comp (measurable_inv.comp (diskCoordinate.continuous.measurable.comp
      (harmonicExitPoint_measurable (harmonicTruncated_open hV N) x)))).aestronglyMeasurable
  · exact integrable_const _
  · intro N
    exact ae_of_all _ fun p=>f.norm_coe_le_norm _
  · filter_upwards [ae_all_iff.mpr hFin] with p hp
    by_cases he:harmonicExitTime V x p≠∞
    · have ht:Tendsto (fun _ :ℕ=>f ((diskCoordinate (harmonicExitPoint V x p))⁻¹))
          atTop (𝓝 (H p)):=by
        simpa [H,he] using (tendsto_const_nhds : Tendsto
          (fun _ :ℕ=>f ((diskCoordinate (harmonicExitPoint V x p))⁻¹)) atTop
          (𝓝 (f ((diskCoordinate (harmonicExitPoint V x p))⁻¹))))
      apply ht.congr'
      filter_upwards [harmonicTruncated_eventually_same_exit hV x p he] with N hn
      simp [F,hn.2]
    · have hNo:harmonicExitTime V x p=∞:=not_not.mp he
      have hNorm:Tendsto (fun N:ℕ=>‖diskCoordinate (harmonicExitPoint (harmonicTruncated V N) x p)‖)
          atTop atTop:=by
        apply tendsto_atTop_mono (fun N=>?_) (tendsto_natCast_atTop_atTop (R:=ℝ))
        rw [diskCoordinate.norm_map]
        exact harmonicTruncated_no_exit_large hV x p hNo (hp N)
      have hInv:Tendsto (fun N:ℕ=>(diskCoordinate (harmonicExitPoint (harmonicTruncated V N) x p))⁻¹)
          atTop (𝓝 0):=by
        apply tendsto_zero_iff_norm_tendsto_zero.mpr
        simp only [norm_inv]
        change Tendsto ((fun N:ℕ=>‖diskCoordinate (harmonicExitPoint (harmonicTruncated V N) x p)‖)⁻¹) atTop (𝓝 0)
        exact hNorm.inv_tendsto_atTop
      have ht:=f.continuous.continuousAt.tendsto.comp hInv
      simpa [F,H,hNo,hf0,Function.comp_def] using ht

end Caloric.Actual
