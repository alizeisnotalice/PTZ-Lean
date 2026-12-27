import Caloric.ActualJWStokesDisk
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Smooth localization of a one-form around an arbitrary compact
set. The two nested open neighborhoods ensure that the resulting
global C¹ form agrees with the original on a neighborhood, including
its first derivative. No cutoff is presumed to be differentiable
at an actual singularity. Source-only. -/
noncomputable section
open scoped Topology MeasureTheory ENNReal NNReal Classical
namespace Caloric.Actual
open Set Filter Metric MeasureTheory
set_option maxHeartbeats 2200000

theorem jw_smooth_form_extension {K U:Set ℂ}(hK:IsCompact K)(hU:IsOpen U)(hKU:K⊆U)
    (ω:JWRealOneForm)(hω:ContDiffOn ℝ 1 ω U):
    ∃ν:JWRealOneForm,ContDiff ℝ 1 ν∧∀z∈K,ν=ᶠ[𝓝 z]ω:=by
  obtain ⟨W,hW,hKW,hWU,hWC⟩:=exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨V,hV,hKV,hVW,hVC⟩:=exists_open_between_and_isCompact_closure hK hW hKW
  obtain ⟨χ,hχ,_,hχsupp,hχone⟩:=exists_contDiff_support_eq_eq_one_iff
    (n:=1) hW isClosed_closure hVW
  let ν:JWRealOneForm:=fun z=>χ z • ω z
  refine ⟨ν,?_,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz:z∈U
    · exact hχ.contDiffAt.smul (hω.contDiffAt (hU.mem_nhds hz))
    · have hNot:z∉closure W:=fun h=>hz (hWU h)
      have hZero:ν=ᶠ[𝓝 z](fun _=>0):=by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hNot] with y hy
        have hyW:y∉W:=fun h=>hy (subset_closure h)
        have hχ0:χ y=0:=by
          by_contra hn
          exact hyW (hχsupp ▸ (show y∈Function.support χ from hn))
        simp [ν,hχ0]
      exact contDiffAt_const.congr_of_eventuallyEq hZero
  · intro z hz
    filter_upwards [hV.mem_nhds (hKV hz)] with y hy
    have hOne:= (hχone y).mp (subset_closure hy)
    simp [ν,hOne]

/-- The actual curl vanishes on the safe compact set once the
one-form is extended; equal derivatives follow from neighborhood
agreement, not just equality at a point. -/
theorem jw_form_extension_closed {K U:Set ℂ}(hK:IsCompact K)(hU:IsOpen U)(hKU:K⊆U)
    (ω:JWRealOneForm)(hω:ContDiffOn ℝ 1 ω U)
    (hClosed:∀z∈K,∀v w:ℂ,fderiv ℝ ω z v w=fderiv ℝ ω z w v):
    ∃ν:JWRealOneForm,ContDiff ℝ 1 ν∧EqOn ν ω K∧∀z∈K,jwFormCurl ν z=0:=by
  obtain ⟨ν,hν,hEq⟩:=jw_smooth_form_extension hK hU hKU ω hω
  refine ⟨ν,hν,fun z hz=>(hEq z hz).eq_of_nhds,?_⟩
  intro z hz
  unfold jwFormCurl
  rw [(hEq z hz).fderiv_eq,hClosed z hz (1:ℂ) Complex.I,sub_self]

#print axioms jw_smooth_form_extension
#print axioms jw_form_extension_closed
end Caloric.Actual
