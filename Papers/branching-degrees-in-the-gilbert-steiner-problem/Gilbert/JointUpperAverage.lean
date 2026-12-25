import Gilbert.JointUpperMoments
import Gilbert.JointUpperFamily
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators RealInnerProductSpace ENNReal Classical
noncomputable section
namespace GS.JointUpper
set_option maxHeartbeats 2400000
namespace Family
variable {d:ℕ} {ι:Type*} (F:Family d ι)
def chosen (t:ℝ) (g:Space d) : Finset ι := F.s.filter (fun i=>t*‖F.z i‖ ≤ inner ℝ g (F.z i))
def X (t:ℝ) (g:Space d) : ℝ := F.cutFrac (F.chosen t g)
def Z (t:ℝ) (g:Space d) : Space d := F.cutVec (F.chosen t g)
def Q (t:ℝ) (g:Space d) : ℝ := F.quota (F.chosen t g)
lemma chosen_subset (t:ℝ) (g:Space d) : F.chosen t g⊆F.s := Finset.filter_subset _ _
lemma X_sum (t:ℝ) (g:Space d) :
    F.X t g = F.N⁻¹*(∑ i∈F.s,capSelect t (F.z i) g) := by
  have h : ((F.chosen t g).card:ℝ)=∑ i∈F.chosen t g,(1:ℝ) := by simp
  unfold X cutFrac
  rw [h,chosen,Finset.sum_filter]
  simp only [capSelect,step]
  ring
lemma Z_sum (t:ℝ) (g:Space d) :
    F.Z t g= F.N⁻¹ • ∑ i∈F.s,capSelect t (F.z i) g • F.z i := by
  unfold Z cutVec chosen
  rw [Finset.sum_filter]
  congr 1
  apply Finset.sum_congr rfl; intro i hi
  unfold capSelect step
  split_ifs <;> simp
lemma X_meas (t:ℝ) : Measurable (F.X t) := by
  have H : F.X t = fun g=>F.N⁻¹*(∑ i∈F.s,capSelect t (F.z i) g) := funext (F.X_sum t)
  rw [H]
  exact measurable_const.mul (Finset.measurable_sum _ fun i _=>capSelect_meas _ _)
lemma Z_meas (t:ℝ) : Measurable (F.Z t) := by
  have H : F.Z t = fun g=>F.N⁻¹ • ∑ i∈F.s,capSelect t (F.z i) g • F.z i := funext (F.Z_sum t)
  rw [H]
  exact measurable_const.smul (Finset.measurable_sum _ fun i _=>(capSelect_meas _ _).smul measurable_const)
lemma Q_eq (t:ℝ) (g:Space d) : F.Q t g=‖F.Z t g‖^2/(F.X t g) := rfl
lemma Q_meas (t:ℝ) : Measurable (F.Q t) := by
  have H : F.Q t = fun g=>‖F.Z t g‖^2/(F.X t g) := funext (F.Q_eq t)
  rw [H]; exact ((F.Z_meas _).norm.pow_const _).div (F.X_meas _)
lemma X_nonneg (t:ℝ) (g:Space d) : 0 ≤ F.X t g := F.cutFrac_nonneg _
lemma X_le_one (t:ℝ) (g:Space d) : F.X t g ≤ 1 := F.cutFrac_le_one (F.chosen_subset t g)
lemma Z_norm (t:ℝ) (g:Space d) : ‖F.Z t g‖ ≤ 2*F.X t g := F.cutVec_le (F.chosen_subset t g)
lemma Q_nonneg (t:ℝ) (g:Space d) : 0 ≤ F.Q t g := (F.quota_bound (F.chosen_subset t g)).1
lemma Q_le_four (t:ℝ) (g:Space d) : F.Q t g ≤ 4 := (F.quota_bound (F.chosen_subset t g)).2
lemma X_int (t:ℝ) : Integrable (F.X t) (gaussianSpace d) := (integrable_const (1:ℝ) (μ:=gaussianSpace d)).mono' (F.X_meas _).aestronglyMeasurable
  (Eventually.of_forall fun g=>by rw [Real.norm_eq_abs,abs_of_nonneg (F.X_nonneg _ _)]; exact F.X_le_one _ _)
lemma Q_int (t:ℝ) : Integrable (F.Q t) (gaussianSpace d) := (integrable_const (4:ℝ) (μ:=gaussianSpace d)).mono' (F.Q_meas _).aestronglyMeasurable
  (Eventually.of_forall fun g=>by rw [Real.norm_eq_abs,abs_of_nonneg (F.Q_nonneg _ _)]; exact F.Q_le_four _ _)
lemma Z_inner_int (t:ℝ) : Integrable (fun g=>inner ℝ F.u (F.Z t g)) (gaussianSpace d) := by
  apply (integrable_const (2:ℝ) (μ:=gaussianSpace d)).mono' ((innerSL ℝ F.u).continuous.measurable.comp (F.Z_meas _)).aestronglyMeasurable
  filter_upwards with g
  change ‖inner ℝ F.u (F.Z t g)‖ ≤ 2
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (by rw [F.unit,one_mul]; linarith [F.Z_norm t g,F.X_le_one t g])

lemma X_normsq_int (t:ℝ) : Integrable (fun g=>F.X t g*‖g‖^2) (gaussianSpace d) := by
  apply (gaussian_normsq_int d).mono' ((F.X_meas _).mul (by fun_prop)).aestronglyMeasurable
  filter_upwards with g
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (F.X_nonneg _ _) (sq_nonneg _))]
  simpa using mul_le_mul_of_nonneg_right (F.X_le_one t g) (sq_nonneg ‖g‖)

lemma proj_int (t:ℝ) : Integrable (fun g=>inner ℝ g (F.Z t g)) (gaussianSpace d) := by
  simp_rw [Z_sum,real_inner_smul_right,inner_sum]
  simp_rw [real_inner_smul_right]
  exact (integrable_finset_sum _ fun i _=>capSelect_inner_int t (F.z i)).const_mul _

theorem X_mean (hd:0<d) (t:ℝ) :
    ∫ g,F.X t g ∂gaussianSpace d=capMass t := by
  simp_rw [X_sum]
  rw [integral_const_mul,integral_finset_sum _ (fun i _=>capSelect_int _ _)]
  rw [Finset.sum_congr rfl (fun i hi=>(capSelect_moments hd (F.z_ne_zero hi) t).1),Finset.sum_const,nsmul_eq_mul]
  change F.N⁻¹*(F.N*capMass t)=_
  rw [←mul_assoc,inv_mul_cancel₀ F.N_pos.ne',one_mul]

theorem Z_linear_mean (hd:0<d) (t:ℝ) :
    ∫ g,inner ℝ F.u (F.Z t g) ∂gaussianSpace d=0 := by
  simp_rw [Z_sum,real_inner_smul_right,inner_sum,real_inner_smul_right]
  rw [integral_const_mul,integral_finset_sum _ (fun i _=>(capSelect_int t (F.z i)).mul_const _)]
  simp_rw [integral_mul_const]
  rw [Finset.sum_congr rfl (fun i hi=>by
    rw [(capSelect_moments hd (F.z_ne_zero hi) t).1]),←Finset.mul_sum,←inner_sum,F.geom.1,inner_zero_right,mul_zero,mul_zero]

theorem proj_mean_lower (hd:0<d) (t:ℝ) :
    t*capMass t*F.L ≤ ∫ g,inner ℝ g (F.Z t g) ∂gaussianSpace d := by
  simp_rw [Z_sum,real_inner_smul_right,inner_sum,real_inner_smul_right]
  rw [integral_const_mul,integral_finset_sum _ (fun i _=>capSelect_inner_int _ _)]
  have H := Finset.sum_le_sum (s:=F.s) fun i hi=>(capSelect_moments hd (F.z_ne_zero hi) t).2.1
  rw [←Finset.mul_sum] at H
  unfold L
  rw [div_eq_inv_mul]
  convert mul_le_mul_of_nonneg_left H (inv_nonneg.mpr F.N_pos.le) using 1
  ring

theorem X_normsq_mean (hd:0<d) (t:ℝ) :
    ∫ g,F.X t g*‖g‖^2 ∂gaussianSpace d=((d:ℝ)-1)*capMass t+capSecond t := by
  simp_rw [X_sum,mul_assoc,Finset.sum_mul]
  rw [integral_const_mul,integral_finset_sum _ (fun i _=>capSelect_normsq_int _ _)]
  rw [Finset.sum_congr rfl (fun i hi=>(capSelect_moments hd (F.z_ne_zero hi) t).2.2),
    Finset.sum_const,nsmul_eq_mul]
  change F.N⁻¹*(F.N*(((d:ℝ)-1)*capMass t+capSecond t))=_
  rw [←mul_assoc,inv_mul_cancel₀ F.N_pos.ne',one_mul]

/-- Concavity tangent with no auxiliary assumption of Jensen. -/
lemma pow_tangent {x y q:ℝ} (hx:0 ≤ x) (hy:0<y) (hq:0 ≤ q) (hq':q ≤ 1) :
    x^q ≤ y^q+q*y^(q-1)*(x-y) := by
  have H := rpow_one_add_le_one_add_mul_self (s:=x/y-1) (by linarith [div_nonneg hx hy.le]) hq hq'
  rw [show 1+(x/y-1)=x/y by ring,Real.div_rpow hx hy.le] at H
  have h := mul_le_mul_of_nonneg_right H (Real.rpow_nonneg hy.le q)
  rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hy q).ne'] at h
  rw [Real.rpow_sub_one hy.ne']
  apply h.trans_eq
  field_simp [hy.ne']; ring

lemma power_mean_le (hd:0<d) (t:ℝ) {q:ℝ} (hq:0<q) (hq':q ≤ 1) :
    ∫ g,(F.X t g)^q ∂gaussianSpace d ≤ (capMass t)^q := by
  let τ := capMass t
  have hτ : 0<τ := capMass_pos t
  have hPow : Integrable (fun g=>(F.X t g)^q) (gaussianSpace d) := by
    apply (integrable_const (1:ℝ) (μ:=gaussianSpace d)).mono' ((Real.continuous_rpow_const hq.le).measurable.comp (F.X_meas _)).aestronglyMeasurable
    filter_upwards with g
    simp only [Function.comp_apply]
    rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (F.X_nonneg _ _) _)]
    exact Real.rpow_le_one (F.X_nonneg _ _) (F.X_le_one _ _) hq.le
  have H := integral_mono hPow ((integrable_const (τ^q)).add (((F.X_int t).sub (integrable_const τ)).const_mul _))
    (fun g=>pow_tangent (F.X_nonneg _ _) hτ hq.le hq')
  change (∫ g,(F.X t g)^q ∂gaussianSpace d) ≤
    ∫ g,τ^q+q*τ^(q-1)*(F.X t g-τ) ∂gaussianSpace d at H
  rw [integral_add (f:=fun _=>τ^q) (g:=fun g=>q*τ^(q-1)*(F.X t g-τ))
      (integrable_const _) (((F.X_int t).sub (integrable_const τ)).const_mul _),
    integral_const_mul,integral_sub (f:=F.X t) (g:=fun _=>τ) (F.X_int t) (integrable_const _),
    integral_const,integral_const,measureReal_univ_eq_one,one_smul,one_smul,F.X_mean hd t] at H
  change _ ≤ τ^q+q*τ^(q-1)*(τ-τ) at H
  simpa using H

theorem Q_mean_upper (hd:0<d) (t:ℝ) :
    ∫ g,F.Q t g ∂gaussianSpace d ≤ F.b^2*((capMass t)^(2*F.p-1)-capMass t) := by
  let q := 2*F.p-1
  have hq : 0<q := by dsimp[q]; linarith [F.pp]
  have hq' : q ≤ 1 := by dsimp[q]; linarith [F.p1]
  have hPow : Integrable (fun g=>(F.X t g)^q) (gaussianSpace d) :=
    (integrable_const (1:ℝ) (μ:=gaussianSpace d)).mono' ((Real.continuous_rpow_const hq.le).measurable.comp (F.X_meas _)).aestronglyMeasurable
      (Eventually.of_forall fun g=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (F.X_nonneg _ _) _)]
        exact Real.rpow_le_one (F.X_nonneg _ _) (F.X_le_one _ _) hq.le)
  have hp (g:Space d) : 2*F.b*inner ℝ F.u (F.Z t g)+F.Q t g ≤ F.b^2*((F.X t g)^q-F.X t g) :=
    F.cut_inequality (F.chosen_subset t g)
  have H := integral_mono (((F.Z_inner_int t).const_mul _).add (F.Q_int t))
    ((hPow.sub (F.X_int t)).const_mul _) hp
  change (∫ g,2*F.b*inner ℝ F.u (F.Z t g)+F.Q t g ∂gaussianSpace d) ≤
    ∫ g,F.b^2*((F.X t g)^q-F.X t g) ∂gaussianSpace d at H
  rw [integral_add (f:=fun g=>2*F.b*inner ℝ F.u (F.Z t g)) (g:=F.Q t)
      ((F.Z_inner_int t).const_mul _) (F.Q_int t),integral_const_mul,
    integral_const_mul,integral_sub (f:=fun g=>(F.X t g)^q) (g:=F.X t) hPow (F.X_int t),
    F.Z_linear_mean hd t,F.X_mean hd t,mul_zero,zero_add] at H
  exact H.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (F.power_mean_le hd t hq hq') _) (sq_nonneg _))
end Family
end GS.JointUpper
