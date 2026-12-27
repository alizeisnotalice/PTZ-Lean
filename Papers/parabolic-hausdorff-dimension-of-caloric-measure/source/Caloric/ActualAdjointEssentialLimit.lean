import Caloric.ActualEssentialBoundaryLimit
import Caloric.ActualImmediateAffineTransfer

/-! The adjoint uses the original essential boundary of the reflected
domain, with physical forward Wiener exit measure reflected exactly.
Thus data on the reflected essential subspace have the same full
boundary limit, without imposing the wrong time orientation. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction ProbabilityTheory Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Function Real Metric
set_option maxHeartbeats 1400000

theorem actual_timeReflect_image_eq_preimage {n:ℕ}(Ω:Set (SpaceTime n)):
    timeReflect '' Ω=timeReflect ⁻¹' Ω:=by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change timeReflect (timeReflect y)∈Ω
    rwa [timeReflect_involutive]
  · intro hx
    exact ⟨timeReflect x,hx,timeReflect_involutive x⟩

def actualAdjointEssentialExitMeasure {n:ℕ}(Ω:Set (SpaceTime n))(z:SpaceTime n):
    Measure (bgEssentialBoundary (timeReflect '' Ω)):=
  (Measure.map timeReflect (caloricMeasure (wienerMeasure n) .forward Ω z)).comap Subtype.val

theorem actualAdjointEssentialExitMeasure_eq {n:ℕ}{Ω:Set (SpaceTime n)}
    (hΩ:IsOpen Ω)(z:SpaceTime n):
    actualAdjointEssentialExitMeasure Ω z=actualEssentialExitMeasure (timeReflect '' Ω) (timeReflect z):=by
  unfold actualAdjointEssentialExitMeasure actualEssentialExitMeasure
  rw [←reflection_caloricMeasure (wienerMeasure n) .forward hΩ z]
  rfl

theorem actual_adjoint_essential_boundary_test {n:ℕ}{Ω:Set (SpaceTime n)}(hΩ:IsOpen Ω)
    (hC:Ωᶜ.Nonempty){a b:ℝ}(hab:a<b)(hTime:∀w∈Ω,timeValue w.2∈Ioo a b)
    (q:bgEssentialBoundary (timeReflect '' Ω))
    (hReg:wienerMeasure n (actualImmediateReturn .forward Ω (timeReflect q.val))=1)
    (zj:ℕ→SpaceTime n)(hInside:∀j,zj j∈Ω)
    (hz:Tendsto zj atTop (𝓝 (timeReflect q.val)))
    (φ:bgEssentialBoundary (timeReflect '' Ω)→ᵇℝ):
    Tendsto (fun j=>∫w,φ w∂actualAdjointEssentialExitMeasure Ω (zj j)) atTop (𝓝 (φ q)):=by
  let V:=timeReflect '' Ω
  have hV:IsOpen V:=by
    unfold V
    rw [actual_timeReflect_image_eq_preimage]
    exact hΩ.preimage timeReflect_isometry.continuous
  have hVC:Vᶜ.Nonempty:=by
    obtain ⟨v,hv⟩:=hC
    refine ⟨timeReflect v,?_⟩
    unfold V
    rw [actual_timeReflect_image_eq_preimage]
    change timeReflect (timeReflect v)∉Ω
    rwa [timeReflect_involutive]
  have hT:∀w∈V,timeValue w.2∈Ioo (-b) (-a):=by
    rintro _ ⟨w,hw,rfl⟩
    have h:=hTime w hw
    change -b < -timeValue w.2 ∧ -timeValue w.2 < -a
    exact ⟨by linarith [h.2],by linarith [h.1]⟩
  have hR:wienerMeasure n (actualImmediateReturn .backward V q.val)=1:=by
    have he:actualBlockReflect (n:=n) 0=timeReflect:=by
      funext w
      simp [actualBlockReflect,timeReflect]
    have h:=actual_immediate_reflect 0 .backward hΩ hC q.val
    rw [he,←actual_timeReflect_image_eq_preimage] at h
    exact h.trans hReg
  have hZ:Tendsto (fun j=>timeReflect (zj j)) atTop (𝓝 q.val):=by
    have ht:Tendsto (fun j=>timeReflect (zj j)) atTop (𝓝 (timeReflect (timeReflect q.val))):=
      timeReflect_isometry.continuous.continuousAt.tendsto.comp hz
    rwa [timeReflect_involutive] at ht
  have h:=actual_essential_boundary_test hV hVC (by linarith: -b< -a) hT q hR
    (fun j=>timeReflect (zj j)) (fun j=>mem_image_of_mem _ (hInside j)) hZ φ
  simp_rw [actualAdjointEssentialExitMeasure_eq hΩ]
  exact h

end Caloric.Actual
