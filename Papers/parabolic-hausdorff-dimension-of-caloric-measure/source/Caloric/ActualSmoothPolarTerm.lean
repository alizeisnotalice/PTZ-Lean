import Caloric.ActualSmoothHeatSuper
import Caloric.ActualHeatWindow
import Caloric.ActualPotentialTail

/-! A literal smooth heat supersolution attached to every parabolic
ball, equals a normalized original heat kernel on that entire ball,
and has time-slab integral proportional only to the d-dimensional
cover weight. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory InnerProductSpace BigOperators Classical
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real
set_option maxHeartbeats 1500000

def actualPolarSource {n:ℕ}(w:SpaceTime n)(r:ℝ):OrdinaryST n:=
  (w.1,timeValue w.2-2*r^2)

def actualPolarSmoothTerm {n:ℕ}(w:SpaceTime n)(r:ℝ)(z:OrdinaryST n):ℝ:=
  (r^n/actualPolarKernelC n)*truncatedPhysicalHeat (r^2) (z-actualPolarSource w r)

theorem actualPolarSmoothTerm_contDiff {n:ℕ}(w:SpaceTime n){r:ℝ}(hr:0<r):
    ContDiff ℝ 2 (actualPolarSmoothTerm w r):=
  contDiff_const.mul ((truncatedPhysicalHeat_contDiff (sq_pos_of_pos hr)).comp
    (contDiff_id.sub contDiff_const))

theorem actualPolarSmoothTerm_nonneg {n:ℕ}(w:SpaceTime n){r:ℝ}(hr:0<r)(z:OrdinaryST n):
    0≤actualPolarSmoothTerm w r z:=
  mul_nonneg (div_nonneg (pow_nonneg hr.le _) (actualPolarKernelC_pos n).le)
    (truncatedPhysicalHeat_nonneg _ _)

theorem actualPolarSmoothTerm_super {n:ℕ}(w:SpaceTime n){r:ℝ}(hr:0<r)(z:OrdinaryST n):
    physDefect (actualPolarSmoothTerm w r) z≤0:=by
  let a:=actualPolarSource w r
  let ε:=r^2
  let v:=truncatedPhysicalHeat (n:=n) ε
  have hv:ContDiff ℝ 2 v:=truncatedPhysicalHeat_contDiff (sq_pos_of_pos hr)
  have hvT:ContDiff ℝ 2 (fun y:OrdinaryST n=>v (-a+y)):=hv.comp (contDiff_const.add contDiff_id)
  have he:actualPolarSmoothTerm w r=(fun y=>(r^n/actualPolarKernelC n)*v (-a+y)):=by
    funext y
    unfold actualPolarSmoothTerm
    congr 2 <;> abel
  rw [he,physDefect_const_mul hvT,physDefect_translate_plus hv]
  exact mul_nonpos_of_nonneg_of_nonpos
    (div_nonneg (pow_nonneg hr.le _) (actualPolarKernelC_pos n).le)
    (truncatedPhysicalHeat_super (sq_pos_of_pos hr) _)

theorem actualPolarSmoothTerm_ball_lower {n:ℕ}(w z:SpaceTime n){r:ℝ}(hr:0<r)
    (hz:z∈ball w r):
    1≤actualPolarSmoothTerm w r (paraValue z):=by
  have hd:dist z w<r:=hz
  rw [parabolic_dist,max_lt_iff] at hd
  have hTime:=abs_lt.mp ((sqrt_abs_lt_iff hr).1 hd.2)
  let u:=timeValue z.2-(timeValue w.2-2*r^2)
  have hL:r^2≤u:=by unfold u;linarith [hTime.1]
  have hU:u≤3*r^2:=by unfold u;linarith [hTime.2]
  have hNorm:‖z.1-w.1‖≤2*r:=by linarith [hd.1]
  have hc:positiveTimeCut (r^2/3) u=1:=
    positiveTimeCut_one (by positivity) (by nlinarith [hL,sq_nonneg r])
  have hK:=actual_heat_lag_lower hr hL hU hNorm
  change 1≤(r^n/actualPolarKernelC n)*
    (positiveTimeCut (r^2/3) u*heatKernel (z.1-w.1) u)
  rw [hc,one_mul]
  calc
    _=(r^n/actualPolarKernelC n)*(actualPolarKernelC n/r^n):=by
      field_simp [(actualPolarKernelC_pos n).ne',ne_of_gt (pow_pos hr n)]
    _≤_:=mul_le_mul_of_nonneg_left hK (div_nonneg (pow_nonneg hr.le _) (actualPolarKernelC_pos n).le)

theorem actualPolarSmoothTerm_upper_shift {n:ℕ}(w:SpaceTime n){r:ℝ}(hr:0<r)(z:OrdinaryST n):
    actualPolarSmoothTerm w r z≤
      (r^n/actualPolarKernelC n)*shiftedPhysicalHeat (actualPolarSource w r) z:=
  mul_le_mul_of_nonneg_left (truncatedPhysicalHeat_le_kernel (r^2) _) (div_nonneg (pow_nonneg hr.le _) (actualPolarKernelC_pos n).le)

theorem actualPolarSmoothTerm_window {n:ℕ}(w:SpaceTime n){r:ℝ}(hr:0<r)(a b:ℝ):
    (∫⁻ z in univ×ˢIcc a b,ENNReal.ofReal (actualPolarSmoothTerm w r z)
      ∂(volume:Measure (OrdinaryST n)))≤
      ENNReal.ofReal (r^n/actualPolarKernelC n)*volume (Icc a b):=by
  let q:OrdinaryST n→ℝ:=fun z=>(Icc a b).indicator (fun _=>1) z.2
  have hq:Measurable q:=(measurable_const.indicator measurableSet_Icc).comp measurable_snd
  have hqB:∀z,‖q z‖≤1:=by
    intro z;by_cases h:z.2∈Icc a b <;> simp [q,h]
  have hqS:∀z:OrdinaryST n,z.2∉Icc a b→q z=0:=by intro z hz;simp [q,hz]
  calc
    _≤∫⁻ z in univ×ˢIcc a b,ENNReal.ofReal
        ((r^n/actualPolarKernelC n)*shiftedPhysicalHeat (actualPolarSource w r) z) :=
      lintegral_mono fun z=>ENNReal.ofReal_le_ofReal (actualPolarSmoothTerm_upper_shift w hr z)
    _=ENNReal.ofReal (r^n/actualPolarKernelC n)*
        ∫⁻ z in univ×ˢIcc a b,ENNReal.ofReal (shiftedPhysicalHeat (actualPolarSource w r) z):=by
      simp_rw [ENNReal.ofReal_mul (div_nonneg (pow_nonneg hr.le _) (actualPolarKernelC_pos n).le)]
      exact lintegral_const_mul _ (ENNReal.measurable_ofReal.comp (shiftedPhysicalHeat_measurable _))
    _≤_:=by
      apply mul_le_mul_right
      have hB:=physical_heat_window_bound (actualPolarSource w r) (a:=a) (b:=b)
        (by norm_num :0≤(1:ℝ)) q hq hqB hqS
      have he:(∫⁻ z in univ×ˢIcc a b,ENNReal.ofReal (shiftedPhysicalHeat (actualPolarSource w r) z))=
        ∫⁻ z,ENNReal.ofReal ‖shiftedPhysicalHeat (actualPolarSource w r) z*q z‖:=by
        rw [←lintegral_indicator (MeasurableSet.univ.prod measurableSet_Icc)]
        apply lintegral_congr
        intro z
        by_cases hz:z.2∈Icc a b <;> simp [q,hz,Real.norm_of_nonneg (shiftedPhysicalHeat_nonneg _ _)]
      rw [he]
      simpa using hB

def actualPolarAwayC (n:ℕ)(δ:ℝ):ℝ:=
  max (actualPolarPrefactor n (δ^2/48)) (heatDecayConstant n/(δ/2)^n)

theorem actualPolarAwayC_pos (n:ℕ){δ:ℝ}(hδ:0<δ):0<actualPolarAwayC n δ:=
  (actualPolarPrefactor_pos n (by positivity)).trans_le (le_max_left _ _)

theorem actualPolarSmoothTerm_away {n:ℕ}(w z:SpaceTime n){r δ:ℝ}
    (hr:0<r)(hδ:0<δ)(hDist:δ≤dist z w):
    actualPolarSmoothTerm w r (paraValue z)≤
      (r^n/actualPolarKernelC n)*actualPolarAwayC n δ:=by
  let p:=paraValue z-actualPolarSource w r
  change (r^n/actualPolarKernelC n)*truncatedPhysicalHeat (r^2) p≤_
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (pow_nonneg hr.le _) (actualPolarKernelC_pos n).le)
  by_cases hLarge:δ/4≤r
  · by_cases hLag:p.2≤r^2/3
    · unfold truncatedPhysicalHeat
      rw [positiveTimeCut_zero (by positivity) hLag,zero_mul]
      exact (actualPolarAwayC_pos n hδ).le
    · have ha:0<δ^2/48:=by positivity
      have hSq:(δ/4)^2≤r^2:=pow_le_pow_left₀ (by positivity) hLarge 2
      have hLag':δ^2/48≤p.2:=by nlinarith
      exact (truncatedPhysicalHeat_le_kernel _ _).trans
        ((actual_heat_lag_upper p.1 ha hLag').trans (le_max_left _ _))
  · let y:=paraMake (actualPolarSource w r)
    have hShift:dist y w≤2*r:=by
      rw [parabolic_dist]
      change max ‖w.1-w.1‖ (√|timeValue w.2-2*r^2-timeValue w.2|)≤2*r
      rw [sub_self,norm_zero,show timeValue w.2-2*r^2-timeValue w.2= -(2*r^2) by ring,
        abs_neg,abs_of_nonneg (by positivity :0≤2*r^2),max_eq_right (sqrt_nonneg _)]
      have hS:=Real.sq_sqrt (by positivity:0≤2*r^2)
      by_contra! h
      nlinarith [sqrt_nonneg (2*r^2)]
    have hTriangle:=dist_triangle z y w
    have hSep:δ/2≤dist z y:=by linarith
    have hK:=heatSource_far_bound (z:=y) (w:=z) (by positivity:0<δ/2) hSep
    exact (truncatedPhysicalHeat_le_kernel _ _).trans
      (hK.trans (le_max_right _ _))


end Caloric.Actual
