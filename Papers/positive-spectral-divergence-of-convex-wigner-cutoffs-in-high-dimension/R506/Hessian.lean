import R506.Smoothing
import Mathlib.Analysis.Convex.Deriv
open Set
open scoped InnerProductSpace ContDiff
noncomputable section
namespace PTZ.R506
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {ι : Type*} [Fintype ι]

private theorem line_path (z v : V) (t : ℝ) : HasDerivAt (fun s : ℝ => z+s • v) v t := by
  simpa using (((hasDerivAt_id t).smul_const v).const_add z)

private theorem first_line {F : V → ℝ} (hf : Differentiable ℝ F) (z v : V) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F (z+s • v)) (fderiv ℝ F (z+t • v) v) t :=
  (hf _).hasFDerivAt.comp_hasDerivAt t (line_path z v t)

private theorem second_line {F : V → ℝ} (hf : Differentiable ℝ F) (hf' : Differentiable ℝ (fderiv ℝ F))
    (z v : V) (t : ℝ) :
    deriv (deriv (fun s : ℝ => F (z+s • v))) t = fderiv ℝ (fderiv ℝ F) (z+t • v) v v := by
  rw [show deriv (fun s : ℝ => F (z+s • v)) = _ from funext fun s => (first_line hf z v s).deriv]
  have hc := ((hf' _).hasFDerivAt.comp_hasDerivAt t (line_path z v t)).clm_apply
    (hasDerivAt_const t v)
  simpa using hc.deriv

theorem smooth_diff (L R h : ℝ) (u : ι → V) :
    ContDiff ℝ 2 (smoothDef L R h u) := by
  unfold smoothDef
  have hN : ContDiff ℝ 2 (fun x : V => ‖x‖^2) := contDiff_norm_sq ℝ
  have hi (i : ι) : ContDiff ℝ 2 (fun x => ⟪u i,x⟫_ℝ) := (innerSL ℝ (u i)).contDiff
  fun_prop

theorem hessian_pos {L : ℝ} (hL : 0 < L) (R h : ℝ) (u : ι → V) (z v : V) (hv : v≠0) :
    0 < fderiv ℝ (fderiv ℝ (smoothDef L R h u)) z v v := by
  have hs := smooth_diff L R h u
  have hd := hs.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ (smoothDef L R h u)) :=
    (hs.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hh := line_curvature_pos hL R h u z v hv
  simpa only [second_line hd hd2,zero_smul,add_zero] using hh

theorem smooth_line_convex {L : ℝ} (hL : 0 < L) (R h : ℝ) (u : ι → V) (z v : V) :
    ConvexOn ℝ univ (fun t : ℝ => smoothDef L R h u (z+t • v)) := by
  by_cases hv : v=0
  · subst v; simp; exact convexOn_const _ convex_univ
  have hs := smooth_diff L R h u
  have hd := hs.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ (smoothDef L R h u)) :=
    (hs.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hl : ContDiff ℝ 2 (fun t : ℝ => smoothDef L R h u (z+t • v)) := by fun_prop
  have hld : ContDiff ℝ 1 (deriv fun t : ℝ => smoothDef L R h u (z+t • v)) := hl.deriv'
  apply convexOn_univ_of_deriv2_nonneg (hl.differentiable (by norm_num)) (hld.differentiable (by norm_num))
  intro x; change 0 ≤ deriv (deriv (fun t : ℝ => smoothDef L R h u (z+t • v))) x
  rw [second_line hd hd2]; exact (hessian_pos hL R h u _ _ hv).le

theorem smooth_sublevel_convex {L : ℝ} (hL : 0 < L) (R h : ℝ) (u : ι → V) :
    Convex ℝ {z | smoothDef L R h u z ≤ 0} := by
  intro x hx y hy a b ha hb hab
  have h := (smooth_line_convex hL R h u x (y-x)).2 (mem_univ (0:ℝ)) (mem_univ (1:ℝ)) ha hb hab
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,zero_smul,one_smul,add_zero,add_sub_cancel] at h
  change smoothDef _ _ _ _ x ≤ 0 at hx
  change smoothDef _ _ _ _ y ≤ 0 at hy
  have path : x + b • (y-x) = a • x + b • y := by
    calc
      _ = (1-b) • x + b • y := by module
      _ = _ := by rw [show 1-b=a by linarith]
  rw [path] at h
  exact h.trans (add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx) (mul_nonpos_of_nonneg_of_nonpos hb hy))

theorem regular_level {L R h : ℝ} (hL : 0 < L) (u : ι → V)
    (hz0 : smoothDef L R h u 0 < 0) (z : V) (hz : smoothDef L R h u z = 0) :
    fderiv ℝ (smoothDef L R h u) z ≠ 0 := by
  intro hbad
  have hd := (smooth_diff L R h u).differentiable (by norm_num)
  have hline := first_line hd (0:V) z 1
  have bound := (smooth_line_convex hL R h u (0:V) z).slope_le_of_hasDerivAt
    (mem_univ 0) (mem_univ 1) (by norm_num) hline
  simp [slope_def_field,hbad,hz] at bound
  linarith

theorem smooth_regularAnalytic {d : ℕ} {L R h : ℝ} (hL : 0 < L) (u : ι → Phase d)
    (hz0 : smoothDef L R h u 0 < 0) :
    regularAnalyticPositive {z | smoothDef L R h u z ≤ 0} :=
  ⟨smoothDef L R h u, smooth_analytic L R h u,rfl,
    fun z hz => ⟨regular_level hL u hz0 z hz,fun v hv _ => hessian_pos hL R h u z v hv⟩⟩
end PTZ.R506
