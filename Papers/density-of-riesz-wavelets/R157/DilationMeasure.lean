import R157.DilationShell
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
namespace R157
open Set Filter Real Finset MeasureTheory Metric
open scoped ENNReal Topology BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {d:ℕ}

def detAbs (B:Aut d):ℝ:=|LinearMap.det B.toLinearEquiv.toLinearMap|
lemma detAbs_pos (B:Aut d):0<detAbs B:=abs_pos.mpr (LinearEquiv.isUnit_det' B.toLinearEquiv).ne_zero
lemma detAbs_mul (B C:Aut d):detAbs (B*C)=detAbs B*detAbs C:=by
  unfold detAbs
  rw [ContinuousLinearEquiv.toLinearEquiv_mul]
  have he:((B.toLinearEquiv*C.toLinearEquiv).toLinearMap)=(B.toLinearEquiv.toLinearMap*C.toLinearEquiv.toLinearMap):=rfl
  rw [he,map_mul,abs_mul]
lemma detAbs_one:detAbs (1:Aut d)=1:=by
  unfold detAbs
  change |LinearMap.det (1: X d→ₗ[ℝ]X d)|=1
  simp
lemma detAbs_pow (B:Aut d)(n:ℕ):detAbs (B^n)=detAbs B^n:=by
  induction n with
  |zero=>simp [detAbs_one]
  |succ n ih=>rw [pow_succ,detAbs_mul,ih,pow_succ]
lemma detAbs_inv (B:Aut d):detAbs B⁻¹=(detAbs B)⁻¹:=by
  have H:=detAbs_mul B⁻¹ B
  rw [inv_mul_cancel,detAbs_one] at H
  have he:detAbs B⁻¹=1 / detAbs B:=(eq_div_iff (detAbs_pos B).ne').2 H.symm
  simpa only [one_div] using he
lemma detAbs_zpow (B:Aut d)(j:ℤ):detAbs (B^j)=(detAbs B)^j:=by
  induction j using Int.induction_on with
  |zero=>simp [detAbs_one]
  |succ j ih=>rw [zpow_add_one,detAbs_mul,ih,zpow_add_one₀ (detAbs_pos B).ne']
  |pred j ih=>rw [zpow_sub_one,detAbs_mul,ih,detAbs_inv,zpow_sub_one₀ (detAbs_pos B).ne']
lemma dilation_image_measure (B:Aut d)(s:Set (X d)):
    volume (B '' s)=ENNReal.ofReal (detAbs B)*volume s:=
  Measure.addHaar_image_continuousLinearEquiv volume B s
lemma dilation_quasi (B:Aut d):QuasiMeasurePreserving B volume volume:=
  MeasureTheory.Measure.ContinuousLinearMap.quasiMeasurePreserving volume B.toContinuousLinearMap
    (LinearEquiv.isUnit_det' B.toLinearEquiv).ne_zero

lemma expansive_delta_gt_one (D:DilationData d):1<detAbs D.B:=by
  let U:=Metric.ball (0:X (d+1)) 1
  let S:X (d+1)→ₗ[ℝ]X (d+1):=(1/2:ℝ)•LinearMap.id
  have hs:(↑((D.B⁻¹)^D.N):X (d+1)→X (d+1)) '' U⊆S '' U:=by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨(2:ℝ)•((D.B⁻¹)^D.N) x,?_ ,?_⟩
    · change (2:ℝ)•((D.B⁻¹)^D.N) x∈Metric.ball (0:X (d+1)) 1
      rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
      have hX:‖x‖<1:=by simpa [U,Metric.mem_ball,dist_zero_right] using hx
      linarith [D.contract x]
    · change (1/2:ℝ)•((2:ℝ)•((D.B⁻¹)^D.N) x)=_
      rw [smul_smul];norm_num
  have hμ:=measure_mono (μ:=volume) hs
  have hDet:LinearMap.det S=(1/2:ℝ)^(d+1):=by
    unfold S
    rw [LinearMap.det_smul,LinearMap.det_id,mul_one,finrank_euclideanSpace,Fintype.card_fin]
  rw [dilation_image_measure,detAbs_pow,detAbs_inv,Measure.addHaar_image_linearMap volume S,hDet,abs_of_nonneg (by positivity)] at hμ
  have h0:volume U≠0:=(Metric.measure_ball_pos volume _ (by norm_num)).ne'
  have htop:volume U≠⊤:=measure_ball_lt_top.ne
  have hFinite:(ENNReal.ofReal ((1/2:ℝ)^(d+1))*volume U)≠⊤:=ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop
  have hL:=ENNReal.toReal_mono hFinite hμ
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg (inv_pos.mpr (detAbs_pos _)).le _),ENNReal.toReal_ofReal (pow_nonneg (by norm_num : (0:ℝ)≤1/2) _)] at hL
  have hVol:0<(volume U).toReal:=ENNReal.toReal_pos h0 htop
  have hR:((detAbs D.B)⁻¹)^D.N≤(1/2:ℝ)^(d+1):=by
    by_contra! H
    exact (not_le_of_gt (mul_lt_mul_of_pos_right H hVol)) hL
  by_contra! H
  have H1:1≤((detAbs D.B)⁻¹)^D.N:=one_le_pow₀ ((one_le_inv₀ (detAbs_pos _)).2 H)
  have H2:(1/2:ℝ)^(d+1)<1:=pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  linarith

end
end R157
