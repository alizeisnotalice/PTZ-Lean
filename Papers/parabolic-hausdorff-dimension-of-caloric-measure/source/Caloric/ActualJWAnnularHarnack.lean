import Caloric.ActualJWAnnularEquilibrium
import Mathlib.Analysis.Complex.Harmonic.Poisson

/-! Quantitative annular Harnack comparison across the entire middle
circle, using sixty-four actual half-radius Poisson disks. The
constant is deliberately loose and independent of radius, mass,
carrier configuration, and stopping parameters. -/
noncomputable section
open scoped Topology ENNReal NNReal MeasureTheory RealInnerProductSpace
namespace Caloric.Actual
open Set Filter MeasureTheory Metric Real Complex InnerProductSpace

theorem jw_disk_poisson_half_bounds (c w z:ℂ){R:ℝ}(hR:0<R)
    (hw:‖w-c‖≤R/2)(hz:‖z-c‖=R):
    1/3≤poissonKernel c w z ∧ poissonKernel c w z≤3:=by
  let d:=‖w-c‖
  have hd:0≤d:=norm_nonneg _
  have hd2:d≤R/2:=hw
  have hLo:R-d≤‖z-w‖:=by
    have hT:=norm_add_le (z-w) (w-c)
    rw [sub_add_sub_cancel,hz] at hT
    linarith
  have hHi:‖z-w‖≤R+d:=by
    have hT:=norm_add_le (z-c) (c-w)
    rw [sub_add_sub_cancel,hz,norm_sub_rev c w] at hT
    exact hT
  have hPos:0<‖z-w‖:=by linarith
  unfold poissonKernel
  rw [hz,show (z-c)-(w-c)=z-w by abel]
  change 1/3≤(R^2-d^2)/‖z-w‖^2 ∧ (R^2-d^2)/‖z-w‖^2≤3
  constructor
  · apply (le_div_iff₀ (sq_pos_of_pos hPos)).2
    have hh:=sq_le_sq₀ (norm_nonneg (z-w)) (by linarith:0≤R+d) |>.mpr hHi
    nlinarith [mul_nonneg (show 0≤R-2*d by linarith) (show 0≤R+d by positivity)]
  · apply (div_le_iff₀ (sq_pos_of_pos hPos)).2
    have hh:=sq_le_sq₀ (by linarith:0≤R-d) (norm_nonneg (z-w)) |>.mpr hLo
    nlinarith [mul_nonneg (show 0≤R-2*d by linarith) (show 0≤R-d by linarith)]

theorem jw_positive_harmonic_disk_half_harnack {G:ℂ→ℝ}{c w:ℂ}{R:ℝ}
    (hR:0<R)(hG:HarmonicOnNhd G (closedBall c R))
    (hPos:∀z∈closedBall c R,0≤G z)(hw:‖w-c‖≤R/2):
    G c/3≤G w ∧ G w≤3*G c:=by
  have hwB:w∈ball c R:=by rw [mem_ball,dist_eq_norm];linarith
  have hEq:=hG.circleAverage_poissonKernel_smul hwB
  have hGA:HarmonicOnNhd G (closedBall c |R|):=by simpa [abs_of_pos hR] using hG
  have hMean:=hGA.circleAverage_eq
  have hContG:ContinuousOn G (sphere c |R|):=
    hG.continuousOn.mono (by simpa [abs_of_pos hR] using (sphere_subset_closedBall (x:=c) (ε:=R)))
  have hContP:ContinuousOn (poissonKernel c w) (sphere c |R|):=by
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    exact Complex.continuous_re.comp_continuousOn
      (continuousOn_herglotzRieszKernel_sphere (show w∉sphere c |R| by
        intro h
        have hh:‖w-c‖=R:=by simpa [mem_sphere,dist_eq_norm,abs_of_pos hR] using h
        linarith))
  have hI:CircleIntegrable (poissonKernel c w • G) c R:=
    (hContP.fun_smul hContG).circleIntegrable'
  have hIL:CircleIntegrable ((1/3:ℝ) • G) c R:=by
    change CircleIntegrable (fun z=>(1/3:ℝ) • G z) c R
    exact ((continuousOn_const : ContinuousOn (fun _:ℂ=>(1/3:ℝ)) _).fun_smul hContG).circleIntegrable'
  have hIU:CircleIntegrable ((3:ℝ) • G) c R:=by
    change CircleIntegrable (fun z=>(3:ℝ) • G z) c R
    exact ((continuousOn_const : ContinuousOn (fun _:ℂ=>(3:ℝ)) _).fun_smul hContG).circleIntegrable'
  have hL:=Real.circleAverage_mono hIL hI (fun z hz=>by
    have hzR:‖z-c‖=R:=by simpa [mem_sphere,dist_eq_norm,abs_of_pos hR] using hz
    have hN:=hPos z (by simpa [mem_closedBall,dist_eq_norm,hzR])
    exact mul_le_mul_of_nonneg_right (jw_disk_poisson_half_bounds c w z hR hw hzR).1 hN)
  have hU:=Real.circleAverage_mono hI hIU (fun z hz=>by
    have hzR:‖z-c‖=R:=by simpa [mem_sphere,dist_eq_norm,abs_of_pos hR] using hz
    have hN:=hPos z (by simpa [mem_closedBall,dist_eq_norm,hzR])
    exact mul_le_mul_of_nonneg_right (jw_disk_poisson_half_bounds c w z hR hw hzR).2 hN)
  rw [hEq,Real.circleAverage_smul,hMean] at hL hU
  exact ⟨by simpa [smul_eq_mul,div_eq_mul_inv,mul_comm] using hL,by simpa [smul_eq_mul] using hU⟩

theorem jw_middle_circle_ball_subset (c:ℂ){r:ℝ}(hr:0<r)(θ:ℝ):
    closedBall (circleMap c (2*r) θ) (r/2)⊆jwAnnulus c r (3*r):=by
  intro z hz
  have hR:‖circleMap c (2*r) θ-c‖=2*r:=by
    rw [circleMap_sub_center,norm_circleMap_zero,abs_of_nonneg (by positivity)]
  have hD:‖z-circleMap c (2*r) θ‖≤r/2:=by simpa [mem_closedBall,dist_eq_norm] using hz
  have hT:=norm_add_le (z-circleMap c (2*r) θ) (circleMap c (2*r) θ-c)
  have hU:=norm_add_le (circleMap c (2*r) θ-z) (z-c)
  rw [sub_add_sub_cancel,hR] at hT
  rw [sub_add_sub_cancel,norm_sub_rev (circleMap c (2*r) θ) z,hR] at hU
  apply (jwAnnulus_mem c z r (3*r)).mpr
  constructor <;> linarith

theorem jw_annular_midcircle_harnack (G:ℂ→ℝ)(c:ℂ){r:ℝ}(hr:0<r)
    (hG:HarmonicOnNhd G (jwAnnulus c r (3*r)))
    (hPos:∀z∈jwAnnulus c r (3*r),0≤G z)
    {θ φ:ℝ}(hθ:θ∈Icc 0 (2*π))(hφ:φ∈Icc 0 (2*π)):
    G (circleMap c (2*r) φ)≤(3:ℝ)^64*G (circleMap c (2*r) θ):=by
  let Δ:ℝ:=(φ-θ)/64
  let P:ℕ→ℂ:=fun k=>circleMap c (2*r) (θ+k*Δ)
  have hDiff:|φ-θ|≤2*π:=abs_le.mpr ⟨by linarith [hθ.2,hφ.1],by linarith [hφ.2,hθ.1]⟩
  have hStep:∀k,‖P (k+1)-P k‖≤r/4:=by
    intro k
    have h:= (lipschitzWith_circleMap c (2*r)).dist_le_mul (θ+(k+1:ℕ)*Δ) (θ+k*Δ)
    rw [Real.dist_eq,dist_eq_norm,Real.coe_nnabs,abs_of_nonneg (by positivity:0≤2*r)] at h
    have he:θ+((k+1:ℕ):ℝ)*Δ-(θ+(k:ℝ)*Δ)=Δ:=by push_cast;ring
    rw [he,show |Δ|=|φ-θ|/64 by unfold Δ;rw [abs_div];norm_num] at h
    have hPi:π<4:=Real.pi_lt_four
    exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hDiff hr.le,mul_pos hr (sub_pos.mpr hPi)])
  have h1:∀k,G (P (k+1))≤3*G (P k):=by
    intro k
    have hSub:closedBall (P k) (r/2)⊆jwAnnulus c r (3*r):=
      jw_middle_circle_ball_subset c hr (θ+k*Δ)
    exact (jw_positive_harmonic_disk_half_harnack (half_pos hr) (hG.mono hSub)
      (fun z hz=>hPos z (hSub hz)) (by rw [div_div,show (2:ℝ)*2=4 by norm_num];exact hStep k)).2
  have hIter:∀k,G (P k)≤(3:ℝ)^k*G (P 0):=by
    intro k
    induction k with
    | zero=>simp
    | succ k ih=>
      exact (h1 k).trans (by rw [pow_succ];nlinarith [mul_le_mul_of_nonneg_left ih (by norm_num:0≤(3:ℝ))])
  have h0:P 0=circleMap c (2*r) θ:=by simp [P]
  have h64:P 64=circleMap c (2*r) φ:=by
    unfold P Δ
    norm_num
    congr 1
    ring
  simpa only [h0,h64] using hIter 64

end Caloric.Actual
