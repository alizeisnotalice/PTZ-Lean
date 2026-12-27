import Caloric.ActualJWParametrizedContours
import Caloric.ActualJWGreenOneForm

/-! Genuine radial homotopy between a smooth level contour and a
constant-radius circle in a closed noncritical annulus. Both seam
paths are identical by exact periodicity. The closed actual Green
form, not an assumed integration identity, then has equal integrals
on the contours. -/
noncomputable section
open scoped Topology unitInterval ENNReal NNReal MeasureTheory
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex

def jwRadialHomotopyMap (c:ℂ)(r:ℝ)(ρ:ℝ→ℝ)(p:ℝ×ℝ):ℂ:=
    c+((1-p.1)*r+p.1*ρ ((2*π)*p.2)) • circleMap 0 1 ((2*π)*p.2)

theorem jwRadialHomotopyMap_contDiff (c:ℂ)(r:ℝ)(ρ:ℝ→ℝ)(hρ:ContDiff ℝ 2 ρ):
    ContDiff ℝ 2 (jwRadialHomotopyMap c r ρ):=by
  have hs:ContDiff ℝ 2 (fun p:ℝ×ℝ=>(2*π)*p.2):=contDiff_const.mul contDiff_snd
  exact contDiff_const.add ((((contDiff_const.sub contDiff_fst).mul contDiff_const).add
    (contDiff_fst.mul (hρ.comp hs))).smul ((contDiff_circleMap 0 1).comp hs))

theorem jwRadialHomotopyMap_norm (c:ℂ)(r:ℝ)(ρ:ℝ→ℝ)(p:ℝ×ℝ)
    (hR:0≤(1-p.1)*r+p.1*ρ ((2*π)*p.2)):
    ‖jwRadialHomotopyMap c r ρ p-c‖=(1-p.1)*r+p.1*ρ ((2*π)*p.2):=by
  unfold jwRadialHomotopyMap
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hR,norm_circleMap_zero,abs_one,mul_one]

theorem jwRadialHomotopyMap_zero (c:ℂ)(r:ℝ)(ρ:ℝ→ℝ)(t:ℝ):
    jwRadialHomotopyMap c r ρ (0,t)=circleMap c r ((2*π)*t):=by
  simp [jwRadialHomotopyMap,Complex.real_smul,circleMap]

theorem jwRadialHomotopyMap_one (c:ℂ)(r:ℝ)(ρ:ℝ→ℝ)(t:ℝ):
    jwRadialHomotopyMap c r ρ (1,t)=jwRadialGraph c ρ ((2*π)*t):=by
  simp [jwRadialHomotopyMap,jwRadialGraph]

theorem jwRadialHomotopyMap_seam (c:ℂ)(r:ℝ)(ρ:ℝ→ℝ)
    (hPer:Function.Periodic ρ (2*π))(s:ℝ):
    jwRadialHomotopyMap c r ρ (s,1)=jwRadialHomotopyMap c r ρ (s,0):=by
  have h1:ρ (2*π)=ρ 0:=by simpa using hPer 0
  have h2:circleMap 0 1 (2*π)=circleMap 0 1 0:=by simpa using periodic_circleMap 0 1 0
  simp only [jwRadialHomotopyMap,mul_one,mul_zero,h1,h2]

theorem jw_actual_radial_Green_circle_integral (μ:Measure ℂ)[IsFiniteMeasure μ]
    {K:Set ℂ}(hK:IsCompact K)(γ:ℝ)(c:ℂ){a b r:ℝ}
    (ha:0<a)(hR:r∈Icc a b)(ρ:ℝ→ℝ)
    (hρ:ContDiff ℝ 2 ρ)(hPer:Function.Periodic ρ (2*π))
    (hBand:∀θ,ρ θ∈Icc a b)
    (hSafe:∀z∈jwClosedAnnulus c a b,z∉K ∧ jwCauchy μ K z≠0):
    (∫θ in (0:ℝ)..2*π,jwActualGreenOneForm μ K γ
      (jwRadialGraph c ρ θ) (deriv (jwRadialGraph c ρ) θ))=
      ∫θ in (0:ℝ)..2*π,jwActualGreenOneForm μ K γ
        (circleMap c r θ) (circleMap 0 r θ*Complex.I):=by
  let P:=jwRadialGraph c ρ
  let Q:=circleMap c r
  let p:=jwScaledCurvePath Q (continuous_circleMap c r)
  have hPC:ContDiff ℝ 2 P:=jwRadialGraph_contDiff hρ
  let q:=jwScaledCurvePath P hPC.continuous
  let F:=jwRadialHomotopyMap c r ρ
  have hFC:ContDiff ℝ 2 F:=jwRadialHomotopyMap_contDiff c r ρ hρ
  let φ:(p:C(I,ℂ)).Homotopy q:=
    { toFun:=fun xy=>F (xy.1.val,xy.2.val)
      continuous_toFun:=hFC.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
      map_zero_left:=fun t=>jwRadialHomotopyMap_zero c r ρ t.val
      map_one_left:=fun t=>jwRadialHomotopyMap_one c r ρ t.val }
  let T:=jwClosedAnnulus c a b
  have hT:IsClosed T:=
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
  have hφ:∀s∈Ioo (0:I) 1,∀u∈Ioo (0:I) 1,φ (s,u)∈T:=by
    intro s hs u hu
    let R:ℝ:=(1-s.val)*r+s.val*ρ ((2*π)*u.val)
    have hR0:a≤R:=by
      have h1:=mul_le_mul_of_nonneg_left hR.1 (sub_nonneg.mpr s.property.2)
      have h2:=mul_le_mul_of_nonneg_left (hBand ((2*π)*u.val)).1 s.property.1
      unfold R
      nlinarith only [h1,h2]
    have hR1:R≤b:=by
      have h1:=mul_le_mul_of_nonneg_left hR.2 (sub_nonneg.mpr s.property.2)
      have h2:=mul_le_mul_of_nonneg_left (hBand ((2*π)*u.val)).2 s.property.1
      unfold R
      nlinarith only [h1,h2]
    change a≤‖F (s.val,u.val)-c‖ ∧ ‖F (s.val,u.val)-c‖≤b
    rw [jwRadialHomotopyMap_norm c r ρ _ (ha.le.trans hR0)]
    exact ⟨hR0,hR1⟩
  have hSmooth:ContDiffOn ℝ 2
      (fun xy:ℝ×ℝ=>Set.IccExtend zero_le_one (φ.extend xy.1) xy.2) (Icc 0 1):=by
    apply hFC.contDiffOn.congr
    intro xy hxy
    have hs:xy.1∈Icc (0:ℝ) 1:=⟨hxy.1.1,hxy.2.1⟩
    have ht:xy.2∈Icc (0:ℝ) 1:=⟨hxy.1.2,hxy.2.2⟩
    rw [Set.IccExtend_of_mem zero_le_one _ ht,ContinuousMap.Homotopy.extend_apply_of_mem_I φ hs]
    rfl
  have hOm:=jwActualGreenOneForm_homotopy μ hK γ φ
    (fun z hz=>hSafe z (by rwa [hT.closure_eq] at hz)) hφ hSmooth
  have hSeam:∀s:I,φ (s,1)=φ (s,0):=fun s=>jwRadialHomotopyMap_seam c r ρ hPer s.val
  have hSame:(φ.evalAt 1).extend=(φ.evalAt 0).extend:=by
    ext t
    simp only [Path.extend,Set.IccExtend_apply]
    exact hSeam _
  have hI:curveIntegral (jwActualGreenOneForm μ K γ) (φ.evalAt 1)=
      curveIntegral (jwActualGreenOneForm μ K γ) (φ.evalAt 0):=by
    simp only [curveIntegral_eq_intervalIntegral_deriv,hSame]
  rw [hI] at hOm
  have hEq:curveIntegral (jwActualGreenOneForm μ K γ) p=
      curveIntegral (jwActualGreenOneForm μ K γ) q:=add_right_cancel hOm
  have hQ:=jwScaledCurvePath_integral (jwActualGreenOneForm μ K γ) Q (contDiff_circleMap c r)
  have hP':=jwScaledCurvePath_integral (jwActualGreenOneForm μ K γ) P hPC
  have hQangle:(∫θ in (0:ℝ)..2*π,jwActualGreenOneForm μ K γ (Q θ) (deriv Q θ))=
      ∫θ in (0:ℝ)..2*π,jwActualGreenOneForm μ K γ (circleMap c r θ) (circleMap 0 r θ*Complex.I):=by
    simp [Q,deriv_circleMap]
  rw [←hQangle,←hP',←hQ]
  exact hEq.symm

end Caloric.Actual
