import Caloric.ActualHeatKernel
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Actual physical Gaussian spatial and time differential formulas,
independent of the later contact-Hessian construction. Draft. -/
noncomputable section
open scoped Topology InnerProductSpace BigOperators
namespace Caloric.Actual
open Set Filter Real

theorem physicalHeat_spatial_hasFDerivAt {n : ℕ} (x : Spatial n) {t : ℝ} (ht : 0<t) :
    HasFDerivAt (fun y=>heatKernel y t)
      ((-heatKernel x t/(2*t)) • innerSL ℝ x) x := by
  have hnorm : HasFDerivAt (fun y : Spatial n=>‖y‖^2) (2 • innerSL ℝ x) x :=
    (by simpa using (hasFDerivAt_id x).norm_sq)
  have hE := (hnorm.const_mul (-(4*t)⁻¹)).exp
  have h := hE.const_mul ((4*π*t)^(-(n:ℝ)/2))
  convert h using 1
  · funext y
    rw [heatKernel,if_pos ht]
    congr 1
    ring_nf
  · ext y
    simp [heatKernel,ht]
    field_simp [ht.ne']
    ring

theorem heatKernel_line_deriv {n : ℕ} (x e : Spatial n) {t : ℝ} (ht : 0<t) (r : ℝ) :
    deriv (fun v : ℝ=>heatKernel (x+v • e) t) r=
      -heatKernel (x+r • e) t/(2*t)*⟪x+r • e,e⟫_ℝ := by
  have h := (physicalHeat_spatial_hasFDerivAt (x+r • e) ht).comp r
    (((hasDerivAt_id r).smul_const e).const_add x).hasFDerivAt
  simpa [Function.comp_def,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,mul_add] using h.hasDerivAt.deriv

theorem heatKernel_time_hasDerivAt {n : ℕ} (x : Spatial n) {t : ℝ} (ht : 0<t) :
    HasDerivAt (fun u=>heatKernel x u)
      (heatKernel x t*(-(n:ℝ)/(2*t)+‖x‖^2/(4*t^2))) t := by
  let base (u : ℝ) := 4*π*u
  let ex (u : ℝ) := -‖x‖^2/(4*u)
  have hb : HasDerivAt base (4*π) t := by
    simpa [base] using (hasDerivAt_id t).const_mul (4*π)
  have hb0 : base t≠0 := by unfold base;positivity
  have hp := hb.rpow_const (p:=-(n:ℝ)/2) (Or.inl hb0)
  have hE : HasDerivAt ex (‖x‖^2/(4*t^2)) t := by
    have hd := (hasDerivAt_const t (-‖x‖^2)).div
      ((hasDerivAt_id t).const_mul (4:ℝ)) (by positivity : (4:ℝ)*t≠0)
    convert hd using 1
    · funext u;unfold ex;rfl
    · simp only [id_eq];field_simp [ht.ne'];ring
  have hg := hp.mul hE.exp
  have hEq : (fun u=>heatKernel x u)=ᶠ[𝓝 t]
      (fun u=>(base u)^(-(n:ℝ)/2)*exp (ex u)) := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    simp [heatKernel,base,ex,show 0<u from hu]
  apply (hg.congr_of_eventuallyEq hEq).congr_deriv
  have hp2 : (base t)^(-(n:ℝ)/2-1)=(base t)^(-(n:ℝ)/2)/(base t) := by
    exact Real.rpow_sub_one (show base t≠0 from hb0) _
  rw [hp2]
  simp [heatKernel,ht,base,ex]
  field_simp [ht.ne',Real.pi_ne_zero] <;> ring


end Caloric.Actual
