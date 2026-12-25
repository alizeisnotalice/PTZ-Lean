import R17.PotentialKernel

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000
variable {d:ℕ} [Nonempty (Fin d)]

def potentialSizeConstant (d:ℕ) (B R:ℝ):ℝ :=
  B*(4*R)^(d:ℝ)/(d:ℝ)
def potentialDiffConstant (d:ℕ) (B L R:ℝ):ℝ :=
  potentialSizeConstant d B R+2*L*(8*R)^((d:ℝ)+1)/((d:ℝ)+1)

lemma potentialIntegral_bound_power {ψ:X d→ℝ} (hψ:Measurable ψ) {B R:ℝ}
    (hB:0≤B) (hR:0<R) (hS:tsupport ψ⊆closedBall 0 R)
    (hbound:∀x,|ψ x|≤B) {x y:X d} (hx:‖x‖≤R) (hxy:x≠y) :
    |potentialIntegral ψ x y|≤potentialSizeConstant d B R*‖x-y‖^(-(d:ℝ)) := by
  have H:=(potentialIntegral_estimate hψ hB hR hS hbound hx hxy).2
  refine H.trans_eq ?_
  rw [Real.div_rpow (norm_nonneg _) (by positivity),Real.rpow_neg (by positivity : 0≤4*R)]
  unfold potentialSizeConstant
  rw [div_inv_eq_mul]
  ring

theorem potentialKernel_size {ψ:X d→ℝ} (hψ:Measurable ψ) {B R:ℝ}
    (hB:0≤B) (hR:0<R) (hS:tsupport ψ⊆closedBall 0 R)
    (hbound:∀x,|ψ x|≤B) {x y:X d} (hx:‖x‖≤R) (hxy:x≠y) :
    ‖potentialKernel ψ x y‖≤potentialSizeConstant d B R*‖x-y‖^(1-(d:ℝ)) := by
  unfold potentialKernel
  rw [norm_smul,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_right
    (potentialIntegral_bound_power hψ hB hR hS hbound hx hxy) (norm_nonneg _)).trans_eq ?_
  have hpow : ‖x-y‖^(-(d:ℝ))*‖x-y‖=‖x-y‖^(1-(d:ℝ)) := by
    calc
      _ = ‖x-y‖^(-(d:ℝ))*‖x-y‖^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add (norm_pos_iff.mpr (sub_ne_zero.mpr hxy))]; congr 1; ring
  rw [mul_assoc,hpow]

theorem potentialIntegral_difference {ψ:X d→ℝ} {L:ℝ≥0} (hψ:LipschitzWith L ψ)
    {B R:ℝ} (hB:0≤B) (hR:0<R) (hS:tsupport ψ⊆closedBall 0 R)
    (hbound:∀x,|ψ x|≤B) {x y y':X d} (hx:‖x‖≤R)
    (hfar:2*‖y-y'‖<‖x-y‖) :
    |potentialIntegral ψ x y-potentialIntegral ψ x y'|≤
      (L:ℝ)*‖y-y'‖*(8*R)^((d:ℝ)+1)/((d:ℝ)+1)*‖x-y‖^(-(d:ℝ)-1) := by
  have hr:0<‖x-y‖:=(by positivity:0≤2*‖y-y'‖).trans_lt hfar
  have hxy:x≠y:=sub_ne_zero.mp (norm_ne_zero_iff.mp hr.ne')
  have htri:‖x-y‖≤‖x-y'‖+‖y-y'‖:=by
    have H:=norm_add_le (x-y') (y'-y)
    rw [show x-y'+(y'-y)=x-y by abel,norm_sub_rev y' y] at H
    exact H
  have hr':0<‖x-y'‖:=by linarith
  have hxy':x≠y':=sub_ne_zero.mp (norm_ne_zero_iff.mp hr'.ne')
  have hI:=(potentialIntegral_estimate hψ.continuous.measurable hB hR hS hbound hx hxy).1
  have hI':=(potentialIntegral_estimate hψ.continuous.measurable hB hR hS hbound hx hxy').1
  let a:=‖x-y‖/(8*R)
  have ha:0<a:=div_pos hr (by positivity)
  have hcut:2*R*a<‖x-y‖ := by
    dsimp [a]
    rw [←mul_div_assoc]
    exact (div_lt_iff₀ (by positivity)).2 (by nlinarith only [mul_pos hr hR])
  have hcut':2*R*a<‖x-y'‖ := by
    dsimp [a]
    rw [←mul_div_assoc]
    exact (div_lt_iff₀ (by positivity)).2
      (by nlinarith only [mul_pos (show 0<‖x-y'‖*4-‖x-y‖ by linarith) hR])
  let F:ℝ→ℝ:=fun t=>t^(-(d:ℝ)-1)*(ψ (x+t⁻¹ • (y-x))-ψ (x+t⁻¹ • (y'-x)))
  have hF:Measurable F := by
    unfold F
    exact (measurable_id.pow_const _).mul
      ((hψ.continuous.measurable.comp (measurable_const.add (measurable_id.inv.smul measurable_const))).sub
        (hψ.continuous.measurable.comp (measurable_const.add (measurable_id.inv.smul measurable_const))))
  have hFbound:∀t∈Ioc (0:ℝ) 1,a<t→|F t|≤((L:ℝ)*‖y-y'‖)*t^(-(d:ℝ)-2):=by
    intro t ht _
    unfold F
    have H:=hψ.dist_le_mul (x+t⁻¹ • (y-x)) (x+t⁻¹ • (y'-x))
    rw [Real.dist_eq,dist_eq_norm,add_sub_add_left_eq_sub,←smul_sub,
      show y-x-(y'-x)=y-y' by abel,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht.1)] at H
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
    refine (mul_le_mul_of_nonneg_left H (Real.rpow_nonneg ht.1.le _)).trans_eq ?_
    have he : t^(-(d:ℝ)-1)*t⁻¹=t^(-(d:ℝ)-2) := by
      rw [←Real.rpow_neg_one,←Real.rpow_add ht.1]
      congr 1
      ring
    calc
      t^(-(d:ℝ)-1)*((L:ℝ)*(t⁻¹*‖y-y'‖))=
        ((L:ℝ)*‖y-y'‖)*(t^(-(d:ℝ)-1)*t⁻¹):=by ring
      _=_:=by rw [he]
  have hDz:∀t∈Ioc (0:ℝ) 1,t≤a→F t=0:=by
    intro t ht hta
    unfold F
    rw [potential_bump_zero hR hS hx ht.1 hta hcut,
      potential_bump_zero hR hS hx ht.1 hta hcut',sub_self,mul_zero]
  have hd:0≤(d:ℝ):=Nat.cast_nonneg _
  have H:=cutoff_integral_bound hF (a:=a) (q:= -(d:ℝ)-2)
    ha (by linarith) (show 0≤(L:ℝ)*‖y-y'‖ by positivity) hDz hFbound
  have heq : potentialIntegral ψ x y-potentialIntegral ψ x y'=
      ∫ t in Ioc (0:ℝ) 1,F t ∂volume:=by
    unfold potentialIntegral F
    simp_rw [mul_sub]
    rw [integral_sub hI hI']
  rw [heq]
  refine H.2.trans_eq ?_
  rw [show -(d:ℝ)-2+1= -((d:ℝ)+1) by ring,neg_div_neg_eq]
  dsimp [a]
  rw [Real.div_rpow (norm_nonneg _) (by positivity),Real.rpow_neg (by positivity : 0≤8*R),div_inv_eq_mul]
  rw [show -((d:ℝ)+1)= -(d:ℝ)-1 by ring]
  ring

/-- Actual far-field modulus of the source kernel. The proof directly
compares Lipschitz bump values; it does not assert regularity on the
singular diagonal. -/
theorem potentialKernel_difference {ψ:X d→ℝ} {L:ℝ≥0} (hψ:LipschitzWith L ψ)
    {B R:ℝ} (hB:0≤B) (hR:0<R) (hS:tsupport ψ⊆closedBall 0 R)
    (hbound:∀x,|ψ x|≤B) {x y y':X d} (hx:‖x‖≤R)
    (hfar:2*‖y-y'‖<‖x-y‖) :
    ‖potentialKernel ψ x y-potentialKernel ψ x y'‖≤
      potentialDiffConstant d B (L:ℝ) R*‖y-y'‖*‖x-y‖^(-(d:ℝ)) := by
  have hr:0<‖x-y‖:=(by positivity:0≤2*‖y-y'‖).trans_lt hfar
  have hxy:x≠y:=sub_ne_zero.mp (norm_ne_zero_iff.mp hr.ne')
  have htri:‖x-y'‖≤2*‖x-y‖:=by
    have HH:=norm_add_le (x-y) (y-y')
    rw [show x-y+(y-y')=x-y' by abel] at HH
    linarith
  let a:=potentialIntegral ψ x y
  let b:=potentialIntegral ψ x y'
  have heq : potentialKernel ψ x y-potentialKernel ψ x y'=
      a • (y'-y)+(a-b) • (x-y'):=by
    unfold potentialKernel a b
    rw [sub_smul,←add_sub_assoc,←smul_add]
    congr 2
    abel
  rw [heq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,norm_sub_rev y' y]
  have h1:=mul_le_mul_of_nonneg_right
    (potentialIntegral_bound_power hψ.continuous.measurable hB hR hS hbound hx hxy) (norm_nonneg (y-y'))
  have h2:=mul_le_mul
    (potentialIntegral_difference hψ hB hR hS hbound hx hfar) htri (norm_nonneg _) (by positivity)
  refine (add_le_add h1 h2).trans_eq ?_
  unfold potentialDiffConstant
  have hpow : ‖x-y‖^(-(d:ℝ)-1)*‖x-y‖=‖x-y‖^(-(d:ℝ)) := by
    calc
      _ = ‖x-y‖^(-(d:ℝ)-1)*‖x-y‖^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [←Real.rpow_add hr]; congr 1; ring
  rw [show ((L:ℝ)*‖y-y'‖*(8*R)^((d:ℝ)+1)/((d:ℝ)+1)*‖x-y‖^(-(d:ℝ)-1))*
      (2*‖x-y‖)=
      2*(L:ℝ)*‖y-y'‖*(8*R)^((d:ℝ)+1)/((d:ℝ)+1)*(‖x-y‖^(-(d:ℝ)-1)*‖x-y‖) by ring,hpow]
  ring

end
end R17
