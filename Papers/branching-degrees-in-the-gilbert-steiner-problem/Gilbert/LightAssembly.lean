import Gilbert.MajorityLevels
noncomputable section
open scoped BigOperators RealInnerProductSpace
namespace GS.Multiscale
/-- The non-dominant light branch, normalized by total mass to the power p.
The two squared components are assembled with a uniform strict margin. -/
theorem light_glue {u θ A c δ x y z:ℝ} (θ0:0≤θ) (θ1:θ≤1) (u0:0≤u) (u2:u^2≤θ)
    (A0:0≤A) (A1:A≤1) (c0:0≤c) (c1:c≤1) (d0:0≤δ) (d1:δ≤1)
    (margin:max (A^2) c+9*δ ≤ 1) (x0:0≤x) (y0:0≤y) (z0:0≤z)
    (ax:x≤A*u+δ) (trans:y≤δ+z) (low:z^2≤c*(1-θ)+δ^2) :
    x^2+y^2≤1 := by
  have u1:u≤1 := by nlinarith only [u2,θ1,sq_nonneg (u-1)]
  have au0:=mul_nonneg A0 u0
  have au1: A*u≤1 := (mul_le_mul A1 u1 u0 (by norm_num)).trans_eq (by ring)
  have cz:c*(1-θ)≤1 := (mul_le_mul_of_nonneg_left (by linarith : 1-θ≤1) c0).trans (by simpa using c1)
  have dd:=mul_le_mul_of_nonneg_left d1 d0
  have z2:z≤2 := by nlinarith only [low,cz,dd,d1,sq_nonneg (z-2)]
  have xa:=mul_self_le_mul_self x0 ax
  have ya:=mul_self_le_mul_self y0 trans
  have ea:=mul_le_mul_of_nonneg_right au1 d0
  have ey:=mul_le_mul_of_nonneg_right z2 d0
  have X:=mul_le_mul_of_nonneg_left u2 (sq_nonneg A)
  have cx:=mul_le_mul_of_nonneg_right (le_max_left (A^2) c) θ0
  have cy:=mul_le_mul_of_nonneg_right (le_max_right (A^2) c) (sub_nonneg.mpr θ1)
  nlinarith only [xa,ya,ea,ey,dd,low,X,cx,cy,margin]

/-- Exact diagonal budget for a class of small leaves of mass at most βW. -/
theorem light_gram {α:Type*} {d:ℕ} (I:Finset α) (v:α→Space d) (m t:α→ℝ)
    {p μ B W Z:ℝ} (hp:1/2<p) (μ0:0≤μ) (B0:0≤B) (Z0:0≤Z)
    (mass:∀ i∈I,0 ≤ m i) (cap:∀ i∈I,m i ≤ B) (coef:∀ i∈I,t i∈Set.Icc (0:ℝ) 1)
    (unit:∀ i∈I,‖v i‖≤1) (coh:∀ i∈I,∀ j∈I,i≠j→⟪v i,v j⟫≤μ)
    (sum:∑ i∈I,m i≤W) (small:∑ i∈I,(m i)^p≤Z) :
    ‖∑ i∈I,(t i*(m i)^p) • v i‖^2 ≤ B^(2*p-1)*W+μ*Z^2 := by
  classical
  let w:=fun i=>t i*(m i)^p
  have nn i (hi:i∈I):0≤w i := mul_nonneg (coef i hi).1 (Real.rpow_nonneg (mass i hi) p)
  have capw i (hi:i∈I):w i≤(m i)^p := by simpa only [one_mul] using mul_le_mul_of_nonneg_right (coef i hi).2 (Real.rpow_nonneg (mass i hi) p)
  have R:=gram_weighted I v w μ μ0 nn unit coh
  have diag i (hi:i∈I) : (w i)^2≤B^(2*p-1)*m i := by
    have pow:((m i)^p)^2=(m i)^(2*p) := by rw [mul_comm (2:ℝ),Real.rpow_mul (mass i hi),Real.rpow_two]
    have identity : (m i)^(2*p)=(m i)^(2*p-1)*m i := by
      conv_lhs => rw [show 2*p=(2*p-1)+1 by ring]
      exact Real.rpow_add_one' (mass _ hi) (by linarith)
    have ww:=mul_self_le_mul_self (nn i hi) (capw i hi)
    rw [←sq,←sq,pow,identity] at ww
    exact ww.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (mass _ hi) (cap _ hi) (by linarith)) (mass _ hi))
  have D:=Finset.sum_le_sum diag
  rw [←Finset.mul_sum] at D
  have S:∑ i∈I,w i≤Z := (Finset.sum_le_sum capw).trans small
  have ss:=mul_self_le_mul_self (Finset.sum_nonneg nn) S
  rw [←sq,←sq] at ss
  exact R.trans (add_le_add (D.trans (mul_le_mul_of_nonneg_left sum (Real.rpow_nonneg B0 _))) (mul_le_mul_of_nonneg_left ss μ0))
end GS.Multiscale
