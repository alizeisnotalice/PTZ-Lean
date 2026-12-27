import Caloric.ActualJWExteriorChartLaw

/-! True finite exterior poles tending to infinity converge weakly
to the actual inversion-chart law. No assumption of logarithmic
equilibrium is needed for this limit. The bounded chart boundary
is compact and avoids zero, so each physically bounded continuous
datum pulls back to a continuous datum there, and the true
bounded-domain exit-test continuity applies at zero. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Complex

theorem jwComplexExit_test_continuousOn {D:Set ℂ}(hD:IsOpen D)(hB:Bornology.IsBounded D)
    (hC:Dᶜ.Nonempty)(f:ℂ→ᵇℝ):
    ContinuousOn (fun z=>∫w,f w∂jwComplexExit D z) D:=by
  let V:=diskCoordinate ⁻¹' D
  let F:Spatial 2→ᵇℝ:=f.compContinuous ⟨diskCoordinate,diskCoordinate.continuous⟩
  have hV:=hD.preimage diskCoordinate.continuous
  have hVB:=complexChart_bounded hB
  have hVC:Vᶜ.Nonempty:=by
    obtain ⟨y,hy⟩:=hC
    exact ⟨diskCoordinate.symm y,by simpa [V] using hy⟩
  have hCont:=ellipticExitTest_continuousOn (by norm_num:0<(2:ℕ)) hV hVC hVB F
  have hEq:(fun z=>∫w,f w∂jwComplexExit D z)=
      (fun x=>ellipticRealExit V F x)∘diskCoordinate.symm:=by
    funext z
    unfold jwComplexExit ellipticRealExit
    rw [integral_map diskCoordinate.continuous.measurable.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    rfl
  rw [hEq]
  exact hCont.comp diskCoordinate.symm.continuous.continuousOn (fun x hx=>by simpa [V] using hx)

theorem jwComplexExit_exterior_map_back {K:Set ℂ}(hK:IsCompact K){r:ℝ}(hr:0<r)
    (hInner:ball 0 r⊆K){z:ℂ}(hz:z∉K):
    jwComplexExit Kᶜ z=
      Measure.map (Inv.inv:ℂ→ℂ) (jwComplexExit (jwInfinityChart K) z⁻¹):=by
  have h:=congrArg (Measure.map (Inv.inv:ℂ→ℂ))
    (jwComplexExit_exterior_inversion_actual hK hr hInner hz)
  rw [Measure.map_map measurable_inv measurable_inv,
    show (Inv.inv:ℂ→ℂ)∘Inv.inv=id by funext w;simp,Measure.map_id] at h
  exact h

theorem jwInfinityLaw_far_test_tendsto {K:Set ℂ}(hK:IsCompact K){r:ℝ}(hr:0<r)
    (hInner:ball 0 r⊆K)(z:ℕ→ℂ)
    (hz:Tendsto (fun j=>‖z j‖) atTop atTop)(f:ℂ→ᵇℝ):
    Tendsto (fun j=>∫w,f w∂jwComplexExit Kᶜ (z j)) atTop
      (𝓝 (∫w,f w∂jwInfinityChartLaw K)):=by
  let D:=jwInfinityChart K
  have hO:=jwInfinityChart_open_compact hK
  have hB:=jwInfinityChart_bounded_of_inner_ball hr hInner
  have h0:(0:ℂ)∈D:=Or.inl rfl
  have hC:Dᶜ.Nonempty:=by
    obtain ⟨R,hR,hRB⟩:=hB.exists_pos_norm_lt
    refine ⟨(R:ℂ),?_⟩
    intro h
    have hh:=hRB _ h
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR] at hh
    exact (lt_irrefl _) hh
  have hKf:IsCompact (frontier D):=
    (isCompact_iff_isClosed_bounded).2 ⟨isClosed_frontier,hB.closure.subset frontier_subset_closure⟩
  have hZero:∀w∈frontier D,w≠0:=by
    intro w hw h
    subst w
    rw [frontier,hO.interior_eq] at hw
    exact hw.2 h0
  obtain ⟨g,hg⟩:=ellipticContinuousOn_compact_extend hKf
    (f.continuous.continuousOn.comp (fun w hw=>(continuousAt_inv₀ (hZero w hw)).continuousWithinAt)
      (fun _ _=>mem_univ _))
  have hzFar:∀ᶠj in atTop,z j∉K:=by
    obtain ⟨R,hR,hRK⟩:=hK.isBounded.exists_pos_norm_lt
    filter_upwards [hz.eventually_ge_atTop R] with j hj hk
    exact (hRK _ hk).not_ge hj
  have hInv:Tendsto (fun j=> (z j)⁻¹) atTop (𝓝 0):=by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [norm_inv]
    change Tendsto ((fun j:ℕ=>‖z j‖)⁻¹) atTop (𝓝 0)
    exact hz.inv_tendsto_atTop
  have hCont:= (jwComplexExit_test_continuousOn hO hB hC g 0 h0).continuousAt (hO.mem_nhds h0)
  have ht:=hCont.tendsto.comp hInv
  have hEq:∀ᶠj in atTop,(∫w,f w∂jwComplexExit Kᶜ (z j))=
      ∫w,g w∂jwComplexExit D ((z j)⁻¹):=by
    filter_upwards [hzFar] with j hj
    have hzD:(z j)⁻¹∈D:=Or.inr (by simpa only [inv_inv] using hj)
    rw [jwComplexExit_exterior_map_back hK hr hInner hj,
      MeasureTheory.integral_map measurable_inv.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [ae_iff.mpr (jwComplexExit_frontier_full hO hzD)] with w hw
    exact (hg w hw).symm
  have hTarget:(∫w,f w∂jwInfinityChartLaw K)=(∫w,g w∂jwComplexExit D 0):=by
    unfold jwInfinityChartLaw
    rw [MeasureTheory.integral_map measurable_inv.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [ae_iff.mpr (jwComplexExit_frontier_full hO h0)] with w hw
    exact (hg w hw).symm
  rw [hTarget]
  exact ht.congr' (hEq.mono fun _ h=>h.symm)

end Caloric.Actual
