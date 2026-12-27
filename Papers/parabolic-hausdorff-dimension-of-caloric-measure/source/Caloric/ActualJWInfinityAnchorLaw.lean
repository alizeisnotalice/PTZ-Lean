import Caloric.ActualJWPhysicalInfinityLimit

/-! Infinity law of a compact with a genuine arbitrary interior
anchor, exact physical far-pole limit and independence of the
anchor. Modified disk configurations may move or remove the old
anchor, so this identity is needed at each actual stopping stage.
No uniqueness of energy minimizers is assumed. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Complex
set_option maxHeartbeats 1500000

def jwShiftCompact (K:Set ℂ)(a:ℂ):Set ℂ:=(fun w:ℂ=>a+w) ⁻¹' K

theorem jwShiftCompact_compact {K:Set ℂ}(hK:IsCompact K)(a:ℂ):
    IsCompact (jwShiftCompact K a):=by
  have hEq:jwShiftCompact K a=(fun w:ℂ=>w-a) '' K:=by
    ext z
    constructor
    · intro hz
      exact ⟨a+z,hz,by ring⟩
    · rintro ⟨w,hw,rfl⟩
      change a+(w-a)∈K
      rwa [show a+(w-a)=w by ring]
  rw [hEq]
  exact hK.image (continuous_id.sub continuous_const)

theorem jwShiftCompact_contains {K:Set ℂ}{a:ℂ}{r:ℝ}
    (hInner:ball a r⊆K):ball (0:ℂ) r⊆jwShiftCompact K a:=by
  intro w hw
  apply hInner
  rw [mem_ball,dist_eq_norm,show a+w-a=w by ring]
  simpa [mem_ball,dist_zero_right] using hw

def jwInfinityLawAt (K:Set ℂ)(a:ℂ):Measure ℂ:=
  Measure.map (fun w:ℂ=>a+w) (jwInfinityChartLaw (jwShiftCompact K a))

theorem jwInfinityLawAt_far_test_tendsto {K:Set ℂ}(hK:IsCompact K){a:ℂ}{r:ℝ}(hr:0<r)
    (hInner:ball a r⊆K)(z:ℕ→ℂ)
    (hz:Tendsto (fun j=>‖z j‖) atTop atTop)(f:ℂ→ᵇℝ):
    Tendsto (fun j=>∫w,f w∂jwComplexExit Kᶜ (z j)) atTop
      (𝓝 (∫w,f w∂jwInfinityLawAt K a)):=by
  let L:=jwShiftCompact K a
  let y:ℕ→ℂ:=fun j=>z j-a
  let T:ℂ→ℂ:=fun w=>a+w
  have hT:Measurable T:=(continuous_const.add continuous_id).measurable
  let g:ℂ→ᵇℝ:=f.compContinuous ⟨T,continuous_const.add continuous_id⟩
  have hY:Tendsto (fun j=>‖y j‖) atTop atTop:=by
    apply Filter.tendsto_atTop.mpr
    intro R
    filter_upwards [hz.eventually_ge_atTop (R+‖a‖)] with j hj
    change R≤‖z j-a‖
    have hh:‖z j‖≤‖z j-a‖+‖a‖:=by
      simpa [sub_add_cancel] using norm_add_le (z j-a) a
    linarith
  have ht:=jwInfinityLaw_far_test_tendsto (jwShiftCompact_compact hK a) hr
    (jwShiftCompact_contains hInner) y hY g
  have he(j:ℕ):(∫w,f w∂jwComplexExit Kᶜ (z j))=∫w,g w∂jwComplexExit Lᶜ (y j):=by
    have hM:=jwComplexExit_translate Kᶜ hK.isClosed.isOpen_compl a (y j)
    change Measure.map T (jwComplexExit Lᶜ (y j))=jwComplexExit Kᶜ (a+y j) at hM
    have hey:a+y j=z j:=by dsimp [y];ring
    rw [hey] at hM
    rw [←hM,MeasureTheory.integral_map hT.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    rfl
  have hTarget:(∫w,f w∂jwInfinityLawAt K a)=∫w,g w∂jwInfinityChartLaw L:=by
    unfold jwInfinityLawAt
    rw [MeasureTheory.integral_map hT.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    rfl
  rw [hTarget]
  change Tendsto (fun j:ℕ=>∫w,g w∂jwComplexExit Lᶜ (y j)) atTop
    (𝓝 (∫w,g w∂jwInfinityChartLaw L)) at ht
  exact ht.congr' (Eventually.of_forall fun j=>(he j).symm)

theorem jwInfinityLawAt_anchor_independent {K:Set ℂ}(hK:IsCompact K)
    {a b:ℂ}{r s:ℝ}(hr:0<r)(hs:0<s)(hA:ball a r⊆K)(hB:ball b s⊆K):
    jwInfinityLawAt K a=jwInfinityLawAt K b:=by
  haveI:IsFiniteMeasure (jwInfinityLawAt K a):=by
    unfold jwInfinityLawAt jwInfinityChartLaw jwComplexExit harmonicMeasure
    infer_instance
  haveI:IsFiniteMeasure (jwInfinityLawAt K b):=by
    unfold jwInfinityLawAt jwInfinityChartLaw jwComplexExit harmonicMeasure
    infer_instance
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let z:ℕ→ℂ:=fun N=>(N:ℂ)
  have hz:Tendsto (fun j=>‖z j‖) atTop atTop:=by
    simpa [z] using (tendsto_natCast_atTop_atTop (R:=ℝ))
  exact tendsto_nhds_unique (jwInfinityLawAt_far_test_tendsto hK hr hA z hz f)
    (jwInfinityLawAt_far_test_tendsto hK hs hB z hz f)

theorem jwInfinityLawAt_probability {K:Set ℂ}(hK:IsCompact K){a:ℂ}{r:ℝ}
    (hr:0<r)(hA:ball a r⊆K):IsProbabilityMeasure (jwInfinityLawAt K a):=by
  let L:=jwShiftCompact K a
  letI:=jwInfinityChartLaw_probability (jwInfinityChart_open_compact (jwShiftCompact_compact hK a))
    (jwInfinityChart_bounded_of_inner_ball hr (jwShiftCompact_contains hA))
  unfold jwInfinityLawAt
  exact (Measure.isProbabilityMeasure_map_iff (continuous_const.add continuous_id).measurable.aemeasurable).2 inferInstance

end Caloric.Actual
