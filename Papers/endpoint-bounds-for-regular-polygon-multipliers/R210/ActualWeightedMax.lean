import R210.ActualKernelWeight
namespace R210.Actual
open MeasureTheory Set Filter Finset
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3000000

lemma weight_sq_integrable_of_bounded {g:Plane→ℝ} (hg:Measurable g) {B:ℝ} (hB:∀ x,0≤g x ∧ g x≤B):
    Integrable (fun x=>weight x*g x^2):=by
  have B0:0≤B:=(hB 0).1.trans (hB 0).2
  apply (weight_integrable.mul_const (B^2)).mono' (weight_continuous.measurable.mul (hg.pow_const 2)).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (weight_positive x).le (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hB x).1 (hB x).2 2) (weight_positive x).le

lemma weight_mul_integrable_of_bounded {g:Plane→ℝ} (hg:Measurable g) {B:ℝ} (hB:∀ x,0≤g x ∧ g x≤B):
    Integrable (fun x=>weight x*g x):=by
  apply (weight_integrable.mul_const B).mono' (weight_continuous.measurable.mul hg).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (weight_positive x).le (hB x).1)]
  exact mul_le_mul_of_nonneg_left (hB x).2 (weight_positive x).le

lemma weighted_Cauchy {g:Plane→ℝ} (hg:Measurable g) {B:ℝ} (hB:∀ x,0≤g x ∧ g x≤B):
    (∫ x,weight x*g x)^2≤(∫ x,weight x)*(∫ x,weight x*g x^2):=by
  let A:=∫ x,weight x
  let a:=∫ x,weight x*g x
  let b:=∫ x,weight x*g x^2
  have hA:0<A:=by
    unfold A
    rw [integral_pos_iff_support_of_nonneg (fun x=>(weight_positive x).le) weight_integrable]
    have h:Function.support weight=univ:=by ext x;simp [(weight_positive x).ne']
    rw [h]
    simp
  have ha:=weight_mul_integrable_of_bounded hg hB
  have hb:=weight_sq_integrable_of_bounded hg hB
  have H:Integrable (fun x=>A^2*(weight x*g x^2)-(2*A*a)*(weight x*g x)+a^2*weight x):=
    ((hb.const_mul _).sub (ha.const_mul _)).add (weight_integrable.const_mul _)
  have hNN:0≤∫ x,(A^2*(weight x*g x^2)-(2*A*a)*(weight x*g x)+a^2*weight x):=by
    apply integral_nonneg
    intro x
    have h: A^2*(weight x*g x^2)-(2*A*a)*(weight x*g x)+a^2*weight x=weight x*(A*g x-a)^2:=by ring
    change 0≤A^2*(weight x*g x^2)-(2*A*a)*(weight x*g x)+a^2*weight x
    rw [h];exact mul_nonneg (weight_positive x).le (sq_nonneg _)
  have E:(∫ x,A^2*(weight x*g x^2)-(2*A*a)*(weight x*g x)+a^2*weight x)=A^2*b-(2*A*a)*a+a^2*A:=by
    rw [integral_add (f:=fun x=>A^2*(weight x*g x^2)-(2*A*a)*(weight x*g x)) (g:=fun x=>a^2*weight x) ((hb.const_mul _).sub (ha.const_mul _)) (weight_integrable.const_mul _),
      integral_sub (f:=fun x=>A^2*(weight x*g x^2)) (g:=fun x=>(2*A*a)*(weight x*g x)) (hb.const_mul _) (ha.const_mul _),integral_const_mul,integral_const_mul,integral_const_mul]
  rw [E] at hNN
  change 0≤A^2*b-(2*A*a)*a+a^2*A at hNN
  change a^2≤A*b
  have H':0≤A*(A*b-a^2):=by linarith
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right H' hA)

lemma weighted_square_transport (g:Plane→Plane→ℝ)
    (hgm:Measurable (Function.uncurry g)) {B K:ℝ} (hB:∀ z x,0≤g z x∧g z x≤B)
    (hK:0≤K)
    (hL:∀ z,Integrable (fun x=>g z x^2)∧(∫ x,g z x^2)≤K*(weightScale z)^2):
    Integrable (fun x=>(∫ z,weight z*g z x)^2)∧
    (∫ x,(∫ z,weight z*g z x)^2)≤(∫ z,weight z)*(∫ z,weightMoment z)*K:=by
  let Q:Plane×Plane→ℝ:=fun p=>weight p.1*g p.1 p.2 ^2
  have hQm:Measurable Q:=(weight_continuous.measurable.comp measurable_fst).mul (hgm.pow_const 2)
  have hQn:∀ p,0≤Q p:=fun p=>mul_nonneg (weight_positive p.1).le (sq_nonneg _)
  have hQi:Integrable Q (volume.prod volume):=by
    apply (integrable_prod_iff hQm.aestronglyMeasurable).mpr
    constructor
    · exact Eventually.of_forall fun z=>show Integrable (fun x=>weight z*g z x^2) from (hL z).1.const_mul _
    · apply (weightMoment_integrable.mul_const K).mono'
        hQm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable
      filter_upwards with z
      have H:(∫ x,‖Q (z,x)‖)=weight z*(∫ x,g z x^2):=by
        simp_rw [Real.norm_eq_abs,abs_of_nonneg (hQn (z,_))]
        change (∫ x,weight z*g z x^2)=_;rw [integral_const_mul]
      rw [H,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (weight_positive z).le (integral_nonneg (fun _=>sq_nonneg _))),weightMoment]
      calc
        _ ≤weight z*(K*(weightScale z)^2):=mul_le_mul_of_nonneg_left (hL z).2 (weight_positive z).le
        _ = _:=by ring
  have hGm:Measurable (fun p:Plane×Plane=>weight p.1*g p.1 p.2):=
    (weight_continuous.measurable.comp measurable_fst).mul hgm
  have hG:Measurable (fun x=>∫ z,weight z*g z x):=
    hGm.stronglyMeasurable.integral_prod_left'.measurable
  have hI:Integrable (fun x=>(∫ z,weight z*g z x)^2):=by
    apply (hQi.integral_prod_right.const_mul (∫ z,weight z)).mono' (hG.pow_const 2).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact weighted_Cauchy ((hgm.comp (measurable_id.prodMk measurable_const))) (fun z=>hB z x)
  refine ⟨hI,?_⟩
  calc
    _ ≤ ∫ x,(∫ z,weight z)*(∫ z,Q (z,x)):=integral_mono hI (hQi.integral_prod_right.const_mul _)
      (fun x=>weighted_Cauchy (hgm.comp (measurable_id.prodMk measurable_const)) (fun z=>hB z x))
    _ = (∫ z,weight z)*(∫ z,∫ x,Q (z,x)):=by rw [integral_const_mul,←integral_integral_swap hQi]
    _ ≤ (∫ z,weight z)*(∫ z,weightMoment z*K):=by
      apply mul_le_mul_of_nonneg_left _ (integral_nonneg (fun x=>(weight_positive x).le))
      apply integral_mono hQi.integral_prod_left (weightMoment_integrable.mul_const K)
      intro z
      change (∫ x,weight z*g z x^2)≤weight z*(weightScale z)^2*K
      rw [integral_const_mul,show weight z*(weightScale z)^2*K=weight z*(K*(weightScale z)^2) by ring]
      exact mul_le_mul_of_nonneg_left (hL z).2 (weight_positive z).le
    _ = _:=by rw [integral_mul_const];ring

end
end R210.Actual
