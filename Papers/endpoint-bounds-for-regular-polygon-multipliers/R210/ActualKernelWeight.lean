import R210.ActualRotatingMax
namespace R210.Actual
open MeasureTheory Set Filter Metric Matrix
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 2000000

def weightScale (x:Plane):ℝ:=1 + |x 0| + |x 1|
def weight (x:Plane):ℝ:=(weightScale x)^(-6:ℤ)
def weightMoment (x:Plane):ℝ:=weight x*(weightScale x)^2

lemma scale_ge_one (x:Plane):1≤weightScale x:=by unfold weightScale;linarith [abs_nonneg (x 0),abs_nonneg (x 1)]
lemma scale_ge_norm (x:Plane):1+‖x‖≤weightScale x:=by
  have hS:‖x‖≤|x 0| + |x 1|:=by
    have h:=PiLp.norm_sq_eq_of_L2 (fun _:Fin 2=>ℝ) x
    rw [Fin.sum_univ_two] at h
    simp only [Real.norm_eq_abs,sq_abs] at h
    nlinarith [norm_nonneg x,abs_nonneg (x 0),abs_nonneg (x 1),sq_abs (x 0),sq_abs (x 1),mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1))]
  unfold weightScale;linarith

lemma weight_positive (x:Plane):0<weight x:=zpow_pos (by linarith [scale_ge_one x]) _
lemma weight_continuous :Continuous weight:=by
  unfold weight
  apply Continuous.zpow₀ (by unfold weightScale;fun_prop)
  intro x
  exact Or.inl (by linarith [scale_ge_one x])
lemma weightMoment_continuous :Continuous weightMoment:=by unfold weightMoment;exact weight_continuous.mul (by unfold weightScale;fun_prop)

lemma weightMoment_eq (x:Plane):weightMoment x=(weightScale x)^(-4:ℤ):=by
  unfold weightMoment weight
  have hn:weightScale x≠0:=by linarith [scale_ge_one x]
  rw [←zpow_natCast (weightScale x) 2,←zpow_add₀ hn];norm_num

lemma weightMoment_integrable :Integrable weightMoment:=by
  have H:Integrable (fun x:Plane=>(1+‖x‖)^(-4:ℝ)) volume:=integrable_one_add_norm (by simp [Plane,R493.DVec];norm_num)
  apply H.mono' weightMoment_continuous.aestronglyMeasurable
  filter_upwards with x
  rw [weightMoment_eq,Real.norm_eq_abs,abs_of_pos (zpow_pos (by linarith [scale_ge_one x]) _),←Real.rpow_intCast]
  norm_num
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (scale_ge_norm x) (by norm_num)

lemma weight_integrable :Integrable weight:=by
  apply weightMoment_integrable.mono' weight_continuous.aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_pos (weight_positive x),weightMoment]
  exact le_mul_of_one_le_right (weight_positive x).le (by nlinarith [scale_ge_one x])

def shiftMatrix (lam mu θ:ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
  !![-Real.sin θ/lam,Real.cos θ/mu;Real.cos θ/lam,Real.sin θ/mu]
def shiftLinear (lam mu θ:ℝ):Plane→ₗ[ℝ]Plane:=Matrix.toEuclideanLin (shiftMatrix lam mu θ)
lemma shiftLinear_apply (lam mu θ:ℝ) (x:Plane):shiftLinear lam mu θ x=shift lam mu θ (x 0) (x 1):=by
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [shiftLinear,Matrix.toEuclideanLin_apply,shiftMatrix,shift,normal,tangent,Matrix.mulVec,dotProduct,Fin.sum_univ_two,div_eq_mul_inv] <;> ring

lemma shiftLinear_det {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu) (θ:ℝ):
    LinearMap.det (shiftLinear lam mu θ)=-(lam*mu)⁻¹:=by
  rw [shiftLinear,Matrix.toEuclideanLin_eq_toLin_orthonormal,LinearMap.det_toLin,Matrix.det_fin_two]
  simp [shiftMatrix]
  calc
    _ = -(Real.cos θ^2+Real.sin θ^2)*(lam*mu)⁻¹:=by simp only [div_eq_mul_inv,_root_.mul_inv_rev];ring
    _ = _:=by rw [Real.cos_sq_add_sin_sq];ring

lemma shiftLinear_map {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu) (θ:ℝ):
    Measure.map (shiftLinear lam mu θ) (volume:Measure Plane)=ENNReal.ofReal (lam*mu) • volume:=by
  have hd:=shiftLinear_det hlam hmu θ
  have hne:LinearMap.det (shiftLinear lam mu θ)≠0:=by rw [hd];exact neg_ne_zero.mpr (inv_ne_zero (mul_pos hlam hmu).ne')
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hne,hd,inv_neg,inv_inv,abs_neg,abs_of_pos (mul_pos hlam hmu)]

lemma coord_shift (lam mu θ:ℝ) (x:Plane):
    coord θ (shiftLinear lam mu θ x)=x 1/mu:=by
  rw [shiftLinear_apply]
  unfold coord shift tangent normal
  simp [PiLp.add_apply,PiLp.smul_apply]
  have h:=Real.cos_sq_add_sin_sq θ
  calc
    _ = (x 1/mu)*(Real.cos θ^2+Real.sin θ^2):=by ring
    _ = _:=by rw [h,mul_one]

lemma tac_shift (lam mu θ:ℝ) (x:Plane):
    tac θ (shiftLinear lam mu θ x)=x 0/lam:=by
  rw [shiftLinear_apply]
  unfold tac shift tangent normal
  simp [PiLp.add_apply,PiLp.smul_apply]
  have h:=Real.cos_sq_add_sin_sq θ
  calc
    _ = (x 0/lam)*(Real.cos θ^2+Real.sin θ^2):=by ring
    _ = _:=by rw [h,mul_one]

def kernelP (lam mu θ:ℝ) (z:Plane):ℝ:=lam*mu*(1+lam * |tac θ z| + mu * |coord θ z|)^(-6:ℤ)
lemma kernelP_change {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu) (θ:ℝ) (x:Plane):
    kernelP lam mu θ (shiftLinear lam mu θ x)=lam*mu*weight x:=by
  unfold kernelP weight weightScale
  rw [coord_shift,tac_shift,abs_div,abs_div,abs_of_pos hlam,abs_of_pos hmu]
  rw [mul_div_cancel₀ _ hlam.ne',mul_div_cancel₀ _ hmu.ne']

lemma kernelP_continuous {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu) (θ:ℝ):Continuous (kernelP lam mu θ):=by
  unfold kernelP
  apply continuous_const.mul
  apply Continuous.zpow₀
  · exact (continuous_const.add (continuous_const.mul (tac_continuous θ).abs)).add
      (continuous_const.mul (coord_continuous θ).abs)
  · intro x
    exact Or.inl (by positivity)

lemma kernelP_integral_change {lam mu:ℝ} (hlam:0 < lam) (hmu:0 < mu)
    (θ:ℝ) (g:Plane→ℝ) (hg:Measurable g):
    (∫ z,kernelP lam mu θ z*g z)=∫ x,weight x*g (shiftLinear lam mu θ x):=by
  have hc:0 < lam*mu:=mul_pos hlam hmu
  have H:=integral_map (shiftLinear lam mu θ).continuous_of_finiteDimensional.measurable.aemeasurable
    (((kernelP_continuous hlam hmu θ).measurable.mul hg).aestronglyMeasurable :
      AEStronglyMeasurable (fun z=>kernelP lam mu θ z*g z) (Measure.map (shiftLinear lam mu θ) volume))
  rw [shiftLinear_map hlam hmu θ,integral_smul_measure,ENNReal.toReal_ofReal hc.le,smul_eq_mul] at H
  simp_rw [kernelP_change hlam hmu θ, mul_assoc,integral_const_mul] at H
  exact mul_left_cancel₀ hmu.ne' (mul_left_cancel₀ hlam.ne' H)

end
end R210.Actual
