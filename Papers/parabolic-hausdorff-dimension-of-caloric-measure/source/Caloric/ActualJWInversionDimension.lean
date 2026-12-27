import Caloric.ActualJWInversionGeometry
import Caloric.ActualJWFirstHitPartition

/-! Actual inversion preserves the carrier dimension upper bound.
It is locally Lipschitz on countably many closed radial shells,
with just a singleton exception; arbitrary Borel original carrier
is the measurable preimage of a target full-measure carrier.
No assumed equivalence of equilibrium and harmonic measure:
that identity is a separate exact analytic obligation. -/
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Complex

theorem jwInvertBack_dimH_le (x:ℂ)(A:Set ℂ):
    dimH (jwInvertBack x '' A)≤dimH A:=by
  let r(k:ℕ):ℝ:=1/((k:ℝ)+1)
  let B(k:ℕ):Set ℂ:=A∩{w|r k≤‖w‖}
  have hr(k:ℕ):0<r k:=by unfold r;positivity
  have hA:A=(A∩{0})∪⋃k,B k:=by
    ext w
    constructor
    · intro hw
      by_cases hz:w=0
      · exact Or.inl ⟨hw,hz⟩
      · have hn:0<‖w‖:=norm_pos_iff.mpr hz
        obtain ⟨k,hk⟩:=exists_nat_ge (1/‖w‖)
        refine Or.inr (mem_iUnion.mpr ⟨k,hw,?_⟩)
        unfold r
        have hk':1≤‖w‖*(k:ℝ):=by
          have hh:1≤(k:ℝ)*‖w‖:=(div_le_iff₀ hn).1 hk
          simpa [mul_comm] using hh
        apply (div_le_iff₀ (by positivity:0<(k:ℝ)+1)).2
        nlinarith
    · rintro (hw|hw)
      · exact hw.1
      · obtain ⟨k,hk⟩:=mem_iUnion.mp hw
        exact hk.1
  have hS:dimH (jwInvertBack x '' (A∩{0}))≤dimH A:=by
    have hSub:jwInvertBack x '' (A∩{0})⊆{x}:=by
      rintro w ⟨z,⟨hz,h0⟩,rfl⟩
      simp [show z=0 from h0,jwInvertBack]
    exact (dimH_mono hSub).trans (by simp)
  have hB(k:ℕ):dimH (jwInvertBack x '' B k)≤dimH A:=
    ((jwInvertBack_lipschitzOn x (hr k)).mono inter_subset_right).dimH_image_le.trans
      (dimH_mono inter_subset_left)
  conv_lhs => rw [hA,Set.image_union,Set.image_iUnion]
  rw [dimH_union,dimH_iUnion,max_le_iff]
  exact ⟨hS,iSup_le hB⟩

theorem jwInvertAround_preimage_eq_image (x:ℂ)(A:Set ℂ):
    jwInvertAround x ⁻¹' A=jwInvertBack x '' A:=by
  ext z
  constructor
  · intro hz
    exact ⟨jwInvertAround x z,hz,jwInvertBack_around x z⟩
  · rintro ⟨w,hw,rfl⟩
    change jwInvertAround x (jwInvertBack x w)∈A
    rwa [jwInvertAround_back]

theorem jw_inversion_pullback_full_carrier (x:ℂ)(μ:Measure ℂ)
    {A:Set ℂ}(hA:MeasurableSet A)(hFull:(Measure.map (jwInvertAround x) μ) Aᶜ=0)
    (hDim:dimH A≤1):
    ∃E:Set ℂ,MeasurableSet E∧μ Eᶜ=0∧dimH E≤1:=by
  let E:=jwInvertAround x ⁻¹' A
  refine ⟨E,hA.preimage (jwInvertAround_measurable x),?_,?_⟩
  · rw [Measure.map_apply (jwInvertAround_measurable x) hA.compl] at hFull
    exact hFull
  · rw [show E=jwInvertAround x ⁻¹' A from rfl,jwInvertAround_preimage_eq_image]
    exact (jwInvertBack_dimH_le x A).trans hDim

end Caloric.Actual
