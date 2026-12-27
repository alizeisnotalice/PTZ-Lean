import Caloric.ActualBGMaximum
import Caloric.ActualBGChainGeometry
import Caloric.ActualCylinderContinuousData

/-! Heat-invariant affine contraction of the true centered compact parabolic cylinder. -/
noncomputable section
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory BoundedContinuousFunction Classical
namespace Caloric.Actual
open Set Filter MeasureTheory ProbabilityTheory Metric Real Function
set_option maxHeartbeats 1800000

def bgHeatLinear {n:ℕ}(κ:ℝ):OrdinaryST n→L[ℝ] OrdinaryST n:=
  (κ • ContinuousLinearMap.fst ℝ (Spatial n) ℝ).prod
    (κ^2 • ContinuousLinearMap.snd ℝ (Spatial n) ℝ)

def bgHeatContract {n:ℕ}(z:OrdinaryST n)(κ:ℝ)(w:OrdinaryST n):OrdinaryST n:=
  z+bgHeatLinear κ (w-z)

theorem bgHeatContract_contDiff {n:ℕ}(z:OrdinaryST n)(κ:ℝ):
    ContDiff ℝ 2 (bgHeatContract z κ):=
  contDiff_const.add ((bgHeatLinear κ).contDiff.comp (contDiff_id.sub contDiff_const))

theorem bgHeatContract_deriv {n:ℕ}(z w:OrdinaryST n)(κ:ℝ):
    HasFDerivAt (bgHeatContract z κ) (bgHeatLinear κ) w:=by
  unfold bgHeatContract
  simpa using (((bgHeatLinear κ).hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const z)).const_add z)

theorem bgHeatLinear_space {n:ℕ}(κ:ℝ)(i:Fin n):
    bgHeatLinear κ (physSpaceDir n i)=κ • physSpaceDir n i:=by
  ext <;> simp [bgHeatLinear,physSpaceDir]

theorem bgHeatLinear_time {n:ℕ}(κ:ℝ):
    bgHeatLinear κ (physTimeDir n)=κ^2 • physTimeDir n:=by
  ext <;> simp [bgHeatLinear,physTimeDir]

theorem bgHeatContract_partial {n:ℕ}{g:OrdinaryST n→ℝ}(hg:ContDiff ℝ 1 g)
    (z w e:OrdinaryST n)(κ c:ℝ)(he:bgHeatLinear κ e=c • e):
    ordinaryPartial e (g∘bgHeatContract z κ) w=
      c*ordinaryPartial e g (bgHeatContract z κ w):=by
  unfold ordinaryPartial
  rw [((hg.differentiable (by norm_num) (bgHeatContract z κ w)).hasFDerivAt.comp w
    (bgHeatContract_deriv z w κ)).fderiv]
  simp [he,smul_eq_mul]

theorem bgHeatContract_second {n:ℕ}{g:OrdinaryST n→ℝ}(hg:ContDiff ℝ 2 g)
    (z w e:OrdinaryST n)(κ c:ℝ)(he:bgHeatLinear κ e=c • e):
    ordinarySecond e (g∘bgHeatContract z κ) w=
      c^2*ordinarySecond e g (bgHeatContract z κ w):=by
  unfold ordinarySecond
  rw [funext (fun y=>bgHeatContract_partial (hg.of_le (by norm_num)) z y e κ c he)]
  change (fderiv ℝ (fun y=>c*ordinaryPartial e g (bgHeatContract z κ y)) w) e = c^2*(fderiv ℝ (ordinaryPartial e g) (bgHeatContract z κ w)) e
  have hF:HasFDerivAt (fun y=>c*ordinaryPartial e g (bgHeatContract z κ y))
    (c • ((fderiv ℝ (ordinaryPartial e g) (bgHeatContract z κ w)).comp (bgHeatLinear κ))) w:=
      (((ordinaryPartial_contDiff e hg).differentiable (by norm_num) _).hasFDerivAt.comp w
        (bgHeatContract_deriv z w κ)).const_mul c
  rw [hF.fderiv]
  simp [he,smul_eq_mul]
  ring

theorem bgHeatContract_defect {n:ℕ}{g:OrdinaryST n→ℝ}(hg:ContDiff ℝ 2 g)
    (z w:OrdinaryST n)(κ:ℝ):
    physDefect (g∘bgHeatContract z κ) w=κ^2*physDefect g (bgHeatContract z κ w):=by
  unfold physDefect physLap
  simp_rw [bgHeatContract_second hg z w _ κ κ (bgHeatLinear_space κ _),
    bgHeatContract_partial (hg.of_le (by norm_num)) z w _ κ (κ^2) (bgHeatLinear_time κ),
    ←Finset.mul_sum]
  ring

theorem bgHeatContract_fixed {n:ℕ}(z:OrdinaryST n)(κ:ℝ):
    bgHeatContract z κ z=z:=by simp [bgHeatContract,bgHeatLinear]

theorem bgLocalBall_eq_cylinder {n:ℕ}(Ω:Set (SpaceTime n))(z:SpaceTime n)
    (hr:0<bgLocalRadius Ω z):
    bgLocalBall Ω z=actualBallCylinder z.1 (bgLocalRadius Ω z)
      (timeValue z.2-(bgLocalRadius Ω z)^2) (timeValue z.2+(bgLocalRadius Ω z)^2):=by
  ext w
  rw [bgLocalBall,mem_ball,parabolic_dist,actualBallCylinder_mem]
  rw [max_lt_iff,sqrt_abs_lt_iff hr,abs_lt]
  simp only [mem_ball,dist_eq_norm,mem_Ioo]
  constructor <;> rintro ⟨h₁,h₂,h₃⟩ <;> exact ⟨h₁,by linarith,by linarith⟩

theorem bgClosedCenteredCylinder_eq_ball {n:ℕ}(z:SpaceTime n){r:ℝ}(hr:0<r):
    paraMake '' bgClosedCylinder z.1 r (timeValue z.2-r^2) (timeValue z.2+r^2)=closedBall z r:=by
  ext w
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [mem_closedBall,parabolic_dist,max_le_iff]
    refine ⟨hy.1,?_⟩
    have hAbs:|y.2-timeValue z.2|≤r^2:=abs_le.mpr ⟨by linarith [hy.2.1],by linarith [hy.2.2]⟩
    exact (Real.sqrt_le_iff).2 ⟨hr.le,hAbs⟩
  · intro hw
    refine ⟨paraValue w,?_ ,paraMake_value w⟩
    rw [mem_closedBall,parabolic_dist,max_le_iff] at hw
    have ht:|timeValue w.2-timeValue z.2|≤r^2:=(Real.sqrt_le_iff).1 hw.2 |>.2
    rw [abs_le] at ht
    change ‖w.1-z.1‖≤r ∧ timeValue z.2-r^2≤timeValue w.2 ∧ timeValue w.2≤timeValue z.2+r^2
    exact ⟨hw.1,by linarith [ht.1],by linarith [ht.2]⟩

theorem bgHeatContract_centered_dist {n:ℕ}(z w:OrdinaryST n){κ:ℝ}(hκ:0≤κ):
    dist (paraMake (bgHeatContract z κ w)) (paraMake z)=
      κ*dist (paraMake w) (paraMake z):=by
  rw [parabolic_dist,parabolic_dist]
  change max ‖z.1+κ • (w.1-z.1)-z.1‖ (√|z.2+κ^2*(w.2-z.2)-z.2|)=
    κ*max ‖w.1-z.1‖ (√|w.2-z.2|)
  rw [show z.1+κ • (w.1-z.1)-z.1=κ • (w.1-z.1) by abel,
    show z.2+κ^2*(w.2-z.2)-z.2=κ^2*(w.2-z.2) by ring,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg hκ,abs_mul,abs_of_nonneg (sq_nonneg κ),
    Real.sqrt_mul (sq_nonneg κ),Real.sqrt_sq hκ]
  rcases le_total ‖w.1-z.1‖ (√|w.2-z.2|) with h|h
  · rw [max_eq_right h,max_eq_right (mul_le_mul_of_nonneg_left h hκ)]
  · rw [max_eq_left h,max_eq_left (mul_le_mul_of_nonneg_left h hκ)]

theorem bgHeatContract_moved_dist {n:ℕ}(z w:OrdinaryST n){κ r:ℝ}
    (hκ:0≤κ)(hκ1:κ≤1)(hr:0≤r)(hw:dist (paraMake w) (paraMake z)≤r):
    dist (paraMake (bgHeatContract z κ w)) (paraMake w)≤r*√(1-κ^2):=by
  have h1:0≤1-κ:=sub_nonneg.mpr hκ1
  have h2:0≤1-κ^2:=by nlinarith
  have hsq:1-κ≤√(1-κ^2):=by
    nlinarith [Real.sqrt_nonneg (1-κ^2),Real.sq_sqrt h2]
  rw [parabolic_dist,max_le_iff] at hw
  change ‖w.1-z.1‖≤r ∧ √|w.2-z.2|≤r at hw
  rw [parabolic_dist,max_le_iff]
  constructor
  · change ‖z.1+κ • (w.1-z.1)-w.1‖≤_
    rw [show z.1+κ • (w.1-z.1)-w.1= (κ-1) • (w.1-z.1) by
      rw [sub_smul,one_smul];abel,norm_smul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hκ1)]
    have hA:=mul_le_mul_of_nonneg_left hw.1 h1
    have hB:=mul_le_mul_of_nonneg_right hsq hr
    nlinarith
  · change √|z.2+κ^2*(w.2-z.2)-w.2|≤_
    rw [show z.2+κ^2*(w.2-z.2)-w.2= -(1-κ^2)*(w.2-z.2) by ring,abs_mul,abs_neg,abs_of_nonneg h2,
      Real.sqrt_mul h2]
    exact (mul_le_mul_of_nonneg_left hw.2 (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _)


end Caloric.Actual
