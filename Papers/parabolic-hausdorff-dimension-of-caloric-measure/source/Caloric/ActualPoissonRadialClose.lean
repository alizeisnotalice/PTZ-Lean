import Caloric.ActualPlanarComplexTransport

/-! The verified analytic radial Poisson approximation proof with
an additional arbitrarily small radial contraction requirement.
Identical estimates, with one extra minimum factor. Source-only. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter Metric MeasureTheory Complex Real InnerProductSpace
set_option maxHeartbeats 2200000

theorem ellipticPoisson_uniform_radial_close (f:ℂ→ᵇℝ){ε η:ℝ}(hε:0<ε)(hη:0<η):
    ∃ κ:ℝ,0<κ∧κ<1∧1-η<κ∧∀z∈sphere (0:ℂ) 1,
      ‖ellipticPoisson f (κ • z)-f z‖≤ε:=by
  have hK:IsCompact (sphere (0:ℂ) 1):=isCompact_sphere _ _
  have hUni:=hK.uniformContinuousOn_of_continuous
    (f.continuous.continuousOn : ContinuousOn f (sphere (0:ℂ) 1))
  obtain ⟨δ,hδ,hMod⟩:=Metric.uniformContinuousOn_iff.mp hUni (ε/2) (half_pos hε)
  let d:=min (η/2) (min (min (1/2) (δ/2)) (ε*δ^2/(64*(‖f‖+1))))
  have hd:0<d:=by unfold d;positivity
  let κ:=1-d
  have hκ:0<κ:=by
    have hD:d≤1/2:=(min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    unfold κ
    linarith
  have hκ1:κ<1:=by unfold κ;linarith
  have hκnear:1-η<κ:=by
    have hD:d≤η/2:=min_le_left _ _
    unfold κ
    linarith
  refine ⟨κ,hκ,hκ1,hκnear,?_⟩
  intro z hz
  let w:ℂ:=κ • z
  have hZ:‖z‖=1:=by simpa [mem_sphere,dist_zero_right] using hz
  have hW:‖w‖=κ:=by simp [w,norm_smul,Real.norm_of_nonneg hκ.le,hZ]
  have hw:w∈ball (0:ℂ) 1:=by simpa [mem_ball,dist_zero_right,hW] using hκ1
  have hZ_w:dist z w=d:=by
    have he:z-w=(1-κ) • z:=by
      rw [sub_smul,one_smul]
    rw [dist_eq_norm,he,
      norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hκ1.le),hZ,mul_one]
    unfold κ
    ring
  let P:=poissonKernel 0 w
  have hP:ContinuousOn P (sphere (0:ℂ) 1):=ellipticPoissonKernel_continuousOn hw
  have hPn:∀y∈sphere (0:ℂ) 1,0≤P y:=fun y hy=>ellipticPoisson_nonneg_kernel hw hy
  have hPI:CircleIntegrable P 0 1:=hP.circleIntegrable' 
  have hM:Real.circleAverage P 0 1=1:=ellipticPoisson_mass hw
  have hM1:CircleIntegrable (fun y=>P y*f y) 0 1:=
    (hP.mul f.continuous.continuousOn).circleIntegrable'
  have hM2:CircleIntegrable (fun y=>f z*P y) 0 1:=
    (continuousOn_const.mul hP).circleIntegrable'
  have hEq:ellipticPoisson f w-f z=Real.circleAverage (fun y=>P y*(f y-f z)) 0 1:=by
    rw [show (fun y=>P y*(f y-f z))=(fun y=>P y*f y-f z*P y) from by
      funext y;ring,Real.circleAverage_fun_sub hM1 hM2,
      show (fun y=>f z*P y)=(fun y=>f z • P y) from rfl,
      Real.circleAverage_fun_smul,hM,smul_eq_mul,mul_one,ellipticPoisson]
  let C:=8*‖f‖*(1-κ^2)/δ^2
  have hκsq:0≤1-κ^2:=by nlinarith
  have hPoint:∀y∈sphere (0:ℂ) 1,‖P y*(f y-f z)‖≤(ε/2)*P y+C:=by
    intro y hy
    rw [norm_mul,Real.norm_of_nonneg (hPn y hy)]
    have hC:0≤C:=by unfold C; exact div_nonneg (mul_nonneg (by positivity) hκsq) (sq_nonneg _)
    by_cases hClose:dist y z<δ
    · have hDiff:‖f y-f z‖≤ε/2:=by simpa [dist_eq_norm] using (hMod y hy z hz hClose).le
      exact (mul_le_mul_of_nonneg_left hDiff (hPn y hy)).trans
        (by rw [mul_comm (P y)];exact le_add_of_nonneg_right hC)
    · have hFar:δ/2≤dist y w:=by
        have hTriangle:=dist_triangle y w z
        have hD:d≤δ/2:=(min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
        rw [dist_comm w z,hZ_w] at hTriangle
        linarith [le_of_not_gt hClose]
      have hNorm:‖y‖=1:=by simpa [mem_sphere,dist_zero_right] using hy
      have hK:P y≤(1-κ^2)/(δ/2)^2:=by
        unfold P poissonKernel
        simp only [sub_zero,hNorm,hW,one_pow]
        rw [←dist_eq_norm]
        apply div_le_div_of_nonneg_left (by nlinarith) (by positivity)
        nlinarith [dist_nonneg (x:=y) (y:=w)]
      have hDiff:‖f y-f z‖≤2*‖f‖:=(norm_sub_le _ _).trans
        (by linarith [f.norm_coe_le_norm y,f.norm_coe_le_norm z])
      have hB:=mul_le_mul hK hDiff (norm_nonneg _) (div_nonneg hκsq (sq_nonneg _))
      have he:(1-κ^2)/(δ/2)^2*(2*‖f‖)=C:=by unfold C;field_simp;ring
      rw [he] at hB
      exact hB.trans (le_add_of_nonneg_left (mul_nonneg (half_pos hε).le (hPn y hy)))
  have hI:CircleIntegrable (fun y=>‖P y*(f y-f z)‖) 0 1:=
    ((hP.mul (f.continuous.continuousOn.sub continuousOn_const)).norm).circleIntegrable'
  have hR:CircleIntegrable (fun y=>(ε/2)*P y+C) 0 1:=
    ((continuousOn_const.mul hP).add continuousOn_const).circleIntegrable'
  have hBound:‖Real.circleAverage (fun y=>P y*(f y-f z)) 0 1‖≤ε/2+C:=
    (Real.norm_circleAverage_le_circleAverage_norm).trans (by
      have H:=Real.circleAverage_mono hI hR (by simpa using hPoint)
      have hJ:CircleIntegrable (fun y:ℂ=>(ε/2)*P y) 0 1:=(continuousOn_const.mul hP).circleIntegrable'
      have hCj:CircleIntegrable (fun _ : ℂ=>C) 0 1:=continuous_const.continuousOn.circleIntegrable'
      rw [Real.circleAverage_fun_add hJ hCj,
        show (fun y=>(ε/2)*P y)=(fun y=>(ε/2) • P y) from rfl,
        Real.circleAverage_fun_smul,hM,smul_eq_mul,mul_one,Real.circleAverage_const] at H
      exact H)
  have hCsmall:C≤ε/2:=by
    have hD:d≤ε*δ^2/(64*(‖f‖+1)):=(min_le_right _ _).trans (min_le_right _ _)
    have hD2:d*(64*(‖f‖+1))≤ε*δ^2:=(le_div_iff₀ (by positivity)).mp hD
    have h1:1-κ^2≤2*d:=by unfold κ;nlinarith
    have h2:8*‖f‖*(1-κ^2)≤16*‖f‖*d:=by
      nlinarith [mul_le_mul_of_nonneg_left h1 (show 0≤8*‖f‖ by positivity)]
    unfold C
    apply (div_le_iff₀ (sq_pos_of_pos hδ)).mpr
    nlinarith [norm_nonneg f,mul_nonneg (norm_nonneg f) hd.le]
  rw [hEq]
  exact hBound.trans (by linarith)

#print axioms ellipticPoisson_uniform_radial_close
end Caloric.Actual
