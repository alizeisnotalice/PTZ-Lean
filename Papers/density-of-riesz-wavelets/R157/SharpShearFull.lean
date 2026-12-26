import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
namespace R157
open Real
noncomputable section

def shearUpper (b t:ℝ):ℝ:=(Real.sqrt (b^2+4*t^2)+b)/2
def shearLower (b t:ℝ):ℝ:=(Real.sqrt (b^2+4*t^2)-b)/2
lemma shearUpper_pos {b t:ℝ}(hb:0≤b)(ht:0<t):0<shearUpper b t:=by
  unfold shearUpper
  have h:0<Real.sqrt (b^2+4*t^2):=Real.sqrt_pos.2 (by nlinarith)
  linarith
lemma shearUpper_eq {b t:ℝ}:shearUpper b t^2=b*shearUpper b t+t^2:=by
  unfold shearUpper
  have h:=Real.sq_sqrt (show 0≤b^2+4*t^2 by positivity)
  nlinarith
lemma shearLower_mul_upper (b t:ℝ):shearLower b t*shearUpper b t=t^2:=by
  unfold shearLower shearUpper
  have h:=Real.sq_sqrt (show 0≤b^2+4*t^2 by positivity)
  nlinarith
lemma shearLower_pos {b t:ℝ}(hb:0≤b)(ht:0<t):0<shearLower b t:=by
  have h:=shearLower_mul_upper b t
  have hp:=shearUpper_pos hb ht
  by_contra! H
  have hN:=mul_nonpos_of_nonpos_of_nonneg H hp.le
  nlinarith
lemma shearUpper_mono {b c t:ℝ}(hb:0≤b)(hbc:b≤c):shearUpper b t≤shearUpper c t:=by
  unfold shearUpper
  have h:=Real.sqrt_le_sqrt (show b^2+4*t^2≤c^2+4*t^2 by nlinarith)
  linarith
lemma shearUpper_continuous (t:ℝ):Continuous (fun b=>shearUpper b t):=by
  unfold shearUpper
  fun_prop
lemma shearUpper_scale {b t a:ℝ}(ha:0<a):
    shearUpper (a*b) (a*t)=a*shearUpper b t:=by
  unfold shearUpper
  rw [show (a*b)^2+4*(a*t)^2=a^2*(b^2+4*t^2) by ring,Real.sqrt_mul (sq_nonneg a),Real.sqrt_sq ha.le]
  ring
lemma shearUpper_zero (t:ℝ)(ht:0≤t):shearUpper 0 t=t:=by
  unfold shearUpper
  rw [show (0:ℝ)^2+4*t^2=(2*t)^2 by ring,Real.sqrt_sq (by positivity)]
  ring
lemma shear_scalar_upper {b t x y:ℝ}(hb:0≤b)(ht:0<t):
    (t*x+b*y)^2+t^2*y^2≤shearUpper b t^2*(x^2+y^2):=by
  let k:=shearUpper b t
  have hk:0<k:=shearUpper_pos hb ht
  have hK:k*k=b*k+t*t:=by simpa only [k,pow_two] using (shearUpper_eq (b:=b) (t:=t))
  have he:k*((k^2*(x^2+y^2))-((t*x+b*y)^2+t^2*y^2))=b*(k*x-t*y)^2:=by
    linear_combination (k*(x^2+y^2)+b*y^2)*hK
  have h:0≤k*(k^2*(x^2+y^2)-((t*x+b*y)^2+t^2*y^2)):=by rw [he];positivity
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h hk)
lemma shear_scalar_attained {b t:ℝ}(hb:0≤b)(ht:0<t):
    (t*t+b*shearUpper b t)^2+t^2*shearUpper b t^2=
      shearUpper b t^2*(t^2+shearUpper b t^2):=by
  have he:t*t+b*shearUpper b t=shearUpper b t^2:=by nlinarith [shearUpper_eq (b:=b) (t:=t)]
  rw [he]
  ring
end
end R157
namespace R157
open Set Filter Real
open scoped Topology ComplexConjugate InnerProductSpace
noncomputable section
set_option maxHeartbeats 1500000
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]

def shear (N:H→L[ℂ]H)(t:ℝ):H→L[ℂ]H:=(t:ℂ) • ContinuousLinearMap.id ℂ H+N
lemma shear_apply (N:H→L[ℂ]H)(t:ℝ)(x:H):shear N t x=(t:ℂ)•x+N x:=rfl
lemma nilpotent_kernel (N:H→L[ℂ]H)(hN:∀x,N (N x)=0)(x:H):N x∈N.ker:=hN x
lemma ker_orthogonal_norm (N:H→L[ℂ]H){u v:H}(hu:u∈N.ker)(hv:v∈N.kerᗮ):
    ‖u+v‖^2=‖u‖^2+‖v‖^2:=
  by simpa only [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u v ((Submodule.mem_orthogonal _ _).1 hv u hu)

theorem nilpotent_shear_norm_upper (N:H→L[ℂ]H)(hN:∀x,N (N x)=0){t:ℝ}(ht:0<t):
    ‖shear N t‖≤shearUpper ‖N‖ t:=by
  letI : CompleteSpace N.ker := N.isClosed_ker.completeSpace_coe
  apply ContinuousLinearMap.opNorm_le_bound _ (shearUpper_pos (norm_nonneg N) ht).le
  intro x
  let u:=N.ker.starProjection x
  let v:=x-u
  have hu:u∈N.ker:=Submodule.starProjection_apply_mem N.ker x
  have hv:v∈N.kerᗮ:=Submodule.sub_starProjection_mem_orthogonal _
  have hEq:x=u+v:=by simp [v]
  have hNuv:N x=N v:=by rw [hEq,map_add,show N u=0 from hu,zero_add]
  have hU:(t:ℂ)•u+N v ∈ N.ker:=Submodule.add_mem _ (Submodule.smul_mem _ _ hu) (nilpotent_kernel N hN v)
  have hV:(t:ℂ)•v∈N.kerᗮ:=Submodule.smul_mem _ _ hv
  have hOut:shear N t x=((t:ℂ)•u+N v)+(t:ℂ)•v:=by
    rw [shear_apply,hNuv,hEq,smul_add]
    abel
  have hn1:‖(t:ℂ)•u+N v‖≤t*‖u‖+‖N‖*‖v‖:=by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    exact add_le_add le_rfl (N.le_opNorm v)
  have hK:0≤t*‖u‖+‖N‖*‖v‖:=by positivity
  have hxSq:=ker_orthogonal_norm N hu hv
  rw [←hEq] at hxSq
  apply le_of_sq_le_sq _ (mul_nonneg (shearUpper_pos (norm_nonneg N) ht).le (norm_nonneg _))
  rw [mul_pow,hxSq,hOut,ker_orthogonal_norm N hU hV,
    norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,mul_pow]
  exact (add_le_add ((sq_le_sq₀ (norm_nonneg _) hK).2 hn1) le_rfl).trans
    (shear_scalar_upper (norm_nonneg N) ht)

lemma nilpotent_shear_bound_unit_direction (N:H→L[ℂ]H)(hN:∀x,N (N x)=0)
    {t:ℝ}(ht:0<t){v:H}(hv:v∈N.kerᗮ)(hv1:‖v‖=1)(hNv:N v≠0):
    shearUpper ‖N v‖ t≤‖shear N t‖:=by
  let b:=‖N v‖
  let k:=shearUpper b t
  let u: H := ((t / b:ℝ):ℂ)•N v
  have hb:0<b:=norm_pos_iff.mpr hNv
  have hk:0<k:=shearUpper_pos hb.le ht
  have hu:u∈N.ker:=Submodule.smul_mem _ _ (nilpotent_kernel N hN v)
  have huN:‖u‖=t:=by
    unfold u
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (div_pos ht hb)]
    exact div_mul_cancel₀ _ hb.ne'
  let x:=u+(k:ℂ)•v
  have hV:(k:ℂ)•v∈N.kerᗮ:=Submodule.smul_mem _ _ hv
  have hX:‖x‖^2=t^2+k^2:=by
    unfold x
    rw [ker_orthogonal_norm N hu hV,huN,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hk,hv1,mul_one]
  have hXpos:0<‖x‖:=by
    by_contra! H
    have h0:‖x‖=0:=le_antisymm H (norm_nonneg _)
    rw [h0] at hX
    nlinarith
  have hOut:shear N t x=(((t:ℂ)*((t/b:ℝ):ℂ)+(k:ℂ))•N v)+(t:ℂ)•((k:ℂ)•v):=by
    rw [shear_apply,show x=u+(k:ℂ)•v from rfl,smul_add,map_add,show N u=0 from hu,map_smul,zero_add]
    unfold u
    rw [smul_smul,add_smul]
    abel
  have h1:(((t:ℂ)*((t/b:ℝ):ℂ)+(k:ℂ))•N v)∈N.ker:=Submodule.smul_mem _ _ (nilpotent_kernel N hN v)
  have h2:(t:ℂ)•((k:ℂ)•v)∈N.kerᗮ:=Submodule.smul_mem _ _ hV
  have hCoef:‖(t:ℂ)*((t/b:ℝ):ℂ)+(k:ℂ)‖=t*(t/b)+k:=by
    rw [←Complex.ofReal_mul,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have hY:‖shear N t x‖^2=k^2*‖x‖^2:=by
    rw [hOut,ker_orthogonal_norm N h1 h2,norm_smul,hCoef,norm_smul,norm_smul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ht,abs_of_pos hk,hv1,mul_one,hX]
    change ((t*(t/b)+k)*b)^2+(t*k)^2=k^2*(t^2+k^2)
    have hE:(t*(t/b)+k)*b=t*t+b*k:=by field_simp <;> ring
    rw [hE,mul_pow]
    exact shear_scalar_attained hb.le ht
  have he:‖shear N t x‖=k*‖x‖:=by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1
    rw [mul_pow]
    exact hY
  have H: k*‖x‖≤‖shear N t‖*‖x‖:=by rw [←he];exact (shear N t).le_opNorm x
  by_contra! h
  exact (not_le_of_gt (mul_lt_mul_of_pos_right h hXpos)) H

/-- The largest singular value of a genuine square-zero bounded
operator shear is attained as a supremum; norm attainment is not assumed. -/
theorem nilpotent_shear_norm (N:H→L[ℂ]H)(hN:∀x,N (N x)=0)[Nontrivial H]{t:ℝ}(ht:0<t):
    ‖shear N t‖=shearUpper ‖N‖ t:=by
  apply le_antisymm (nilpotent_shear_norm_upper N hN ht)
  by_cases hz:N=0
  · subst N
    rw [norm_zero,shearUpper_zero t ht.le]
    change t≤‖(t:ℂ)•ContinuousLinearMap.id ℂ H+0‖
    rw [add_zero,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,ContinuousLinearMap.norm_id,mul_one]
  letI : CompleteSpace N.ker := N.isClosed_ker.completeSpace_coe
  have hβ:0<‖N‖:=norm_pos_iff.mpr hz
  have hApprox:∀ b:ℝ,0<b→b<‖N‖→shearUpper b t≤‖shear N t‖:=by
    intro b hb hB
    have hExists:∃x:H,b*‖x‖<‖N x‖:=by
      by_contra! H
      exact (not_le_of_gt hB) (ContinuousLinearMap.opNorm_le_bound N hb.le H)
    obtain ⟨x,hx⟩:=hExists
    let v:=x-N.ker.starProjection x
    have hv:v∈N.kerᗮ:=Submodule.sub_starProjection_mem_orthogonal _
    have hU:N.ker.starProjection x∈N.ker:=Submodule.starProjection_apply_mem _ _
    have hNx:N v=N x:=by simp [v,show N (N.ker.starProjection x)=0 from hU]
    have hEq:x=N.ker.starProjection x+v:=by simp [v]
    have hNorm:‖v‖≤‖x‖:=by
      have H:=ker_orthogonal_norm N hU hv
      rw [←hEq] at H
      apply le_of_sq_le_sq _ (norm_nonneg _)
      nlinarith [sq_nonneg ‖N.ker.starProjection x‖]
    have hN':b*‖v‖<‖N v‖:=by rw [hNx];exact (mul_le_mul_of_nonneg_left hNorm hb.le).trans_lt hx
    have hv0:v≠0:=by intro h;rw [h,norm_zero,mul_zero,map_zero,norm_zero] at hN';exact (lt_irrefl _ hN')
    let w: H := ((‖v‖⁻¹:ℝ):ℂ)•v
    have hw:w∈N.kerᗮ:=Submodule.smul_mem _ _ hv
    have hvPos:0<‖v‖:=norm_pos_iff.mpr hv0
    have hw1:‖w‖=1:=by
      unfold w
      rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hvPos),inv_mul_cancel₀ hvPos.ne']
    have hbW:b<‖N w‖:=by
      unfold w
      rw [map_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hvPos),←div_eq_inv_mul]
      exact (lt_div_iff₀ hvPos).2 hN'
    have hNw:N w≠0:=by intro h;rw [h,norm_zero] at hbW;linarith
    exact (shearUpper_mono hb.le hbW.le).trans (nilpotent_shear_bound_unit_direction N hN ht hw hw1 hNw)
  have hClosure:‖N‖∈closure (Ioo (0:ℝ) ‖N‖):=by rw [closure_Ioo hβ.ne];exact ⟨hβ.le,le_rfl⟩
  have hSet:IsClosed {b:ℝ|shearUpper b t≤‖shear N t‖}:=isClosed_le (shearUpper_continuous t) continuous_const
  have hs : Ioo (0:ℝ) ‖N‖ ⊆ {b:ℝ|shearUpper b t≤‖shear N t‖}:=fun b hb=>hApprox b hb.1 hb.2
  exact (hSet.closure_subset_iff.mpr hs) hClosure

end
end R157
namespace R157
open Set Filter Real
open scoped Topology
noncomputable section
set_option maxHeartbeats 1200000
variable {H:Type*}[NormedAddCommGroup H][InnerProductSpace ℂ H][CompleteSpace H]

def inverseShear (N:H→L[ℂ]H)(t:ℝ):H→L[ℂ]H:=((t⁻¹:ℝ):ℂ)•ContinuousLinearMap.id ℂ H+((-(t^2)⁻¹:ℝ):ℂ)•N
lemma inverseShear_apply (N:H→L[ℂ]H)(t:ℝ)(x:H):
    inverseShear N t x=((t⁻¹:ℝ):ℂ)•x+((-(t^2)⁻¹:ℝ):ℂ)•N x:=rfl
lemma shear_inverse_left (N:H→L[ℂ]H)(hN:∀x,N (N x)=0){t:ℝ}(ht:0<t)(x:H):
    inverseShear N t (shear N t x)=x:=by
  rw [inverseShear_apply,shear_apply,smul_add,map_add,map_smul,hN,add_zero,smul_smul,smul_smul]
  have h1:((t⁻¹:ℝ):ℂ)*(t:ℂ)=1:=by exact_mod_cast inv_mul_cancel₀ ht.ne'
  have h2:((t⁻¹:ℝ):ℂ)+((-(t^2)⁻¹:ℝ):ℂ)*(t:ℂ)=0:=by
    exact_mod_cast (show t⁻¹+(-(t^2)⁻¹)*t=0 by field_simp <;> ring)
  rw [h1,one_smul,add_assoc,←add_smul,h2,zero_smul,add_zero]
lemma shear_inverse_right (N:H→L[ℂ]H)(hN:∀x,N (N x)=0){t:ℝ}(ht:0<t)(x:H):
    shear N t (inverseShear N t x)=x:=by
  rw [shear_apply,inverseShear_apply,smul_add,map_add,map_smul,map_smul,hN,smul_zero,add_zero,smul_smul,smul_smul]
  have h1:(t:ℂ)*((t⁻¹:ℝ):ℂ)=1:=by exact_mod_cast mul_inv_cancel₀ ht.ne'
  have h2:(t:ℂ)*((-(t^2)⁻¹:ℝ):ℂ)+((t⁻¹:ℝ):ℂ)=0:=by
    exact_mod_cast (show t*(-(t^2)⁻¹)+t⁻¹=0 by field_simp <;> ring)
  rw [h1,one_smul,add_assoc,←add_smul,h2,zero_smul,add_zero]
lemma inverseShear_norm (N:H→L[ℂ]H)(hN:∀x,N (N x)=0)[Nontrivial H]{t:ℝ}(ht:0<t):
    ‖inverseShear N t‖=(shearLower ‖N‖ t)⁻¹:=by
  let M:H→L[ℂ]H:=((-(t^2)⁻¹:ℝ):ℂ)•N
  have hM:∀x,M (M x)=0:=by
    intro x
    simp only [M,ContinuousLinearMap.smul_apply,map_smul,hN,smul_zero]
  change ‖shear M t⁻¹‖=(shearLower ‖N‖ t)⁻¹
  rw [nilpotent_shear_norm M hM (inv_pos.mpr ht)]
  have hm:‖M‖=(t^2)⁻¹*‖N‖:=by
    unfold M
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_neg,abs_of_pos (inv_pos.mpr (sq_pos_of_pos ht))]
  rw [hm,show t⁻¹=(t^2)⁻¹*t by field_simp]
  rw [shearUpper_scale (inv_pos.mpr (sq_pos_of_pos ht))]
  conv_rhs => rw [←one_div]
  apply (eq_div_iff (shearLower_pos (norm_nonneg N) ht).ne').2
  rw [mul_assoc,mul_comm (shearUpper ‖N‖ t),shearLower_mul_upper,inv_mul_cancel₀ (sq_pos_of_pos ht).ne']

/-- Sharp Hilbert-space Riesz-bound proposition for the actual
square-zero shear.  Sharpness means no larger lower or smaller upper
constant works for every vector. -/
theorem exact_shear_Riesz_bounds (N:H→L[ℂ]H)(hN:∀x,N (N x)=0)[Nontrivial H]{t:ℝ}(ht:0<t):
    (∀x:H,(shearLower ‖N‖ t)^2*‖x‖^2≤‖shear N t x‖^2 ∧
      ‖shear N t x‖^2≤(shearUpper ‖N‖ t)^2*‖x‖^2)∧
    (∀L:ℝ, (∀x:H,L*‖x‖^2≤‖shear N t x‖^2)→L≤(shearLower ‖N‖ t)^2)∧
    (∀U:ℝ, (∀x:H,‖shear N t x‖^2≤U*‖x‖^2)→(shearUpper ‖N‖ t)^2≤U):=by
  have hp:=shearLower_pos (norm_nonneg N) ht
  have hq:=shearUpper_pos (norm_nonneg N) ht
  have hS:=nilpotent_shear_norm N hN ht
  have hI:=inverseShear_norm N hN ht
  refine ⟨?_,?_,?_⟩
  · intro x
    have hU:‖shear N t x‖≤shearUpper ‖N‖ t*‖x‖:=by rw [←hS];exact (shear N t).le_opNorm x
    have hL:= (inverseShear N t).le_opNorm (shear N t x)
    rw [shear_inverse_left N hN ht,hI] at hL
    have hB:shearLower ‖N‖ t*‖x‖≤‖shear N t x‖:=by
      rw [←div_eq_inv_mul] at hL
      simpa only [mul_comm] using (le_div_iff₀ hp).mp hL
    exact ⟨by rw [←mul_pow];exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).2 hB,
      by rw [←mul_pow];exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hU⟩
  · intro L hL
    by_contra! H
    have hLp:0<L:=lt_trans (sq_pos_of_pos hp) H
    have hBound:‖inverseShear N t‖≤(Real.sqrt L)⁻¹:=by
      apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (Real.sqrt_nonneg _))
      intro x
      have h:=hL (inverseShear N t x)
      rw [shear_inverse_right N hN ht] at h
      rw [←div_eq_inv_mul]
      apply (le_div_iff₀ (Real.sqrt_pos.2 hLp)).2
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [mul_pow,Real.sq_sqrt hLp.le,mul_comm]
      exact h
    rw [hI] at hBound
    have hComp:Real.sqrt L≤shearLower ‖N‖ t:=(inv_le_inv₀ hp (Real.sqrt_pos.2 hLp)).1 hBound
    have hh:Real.sqrt L^2≤shearLower ‖N‖ t^2:=(sq_le_sq₀ (Real.sqrt_nonneg _) hp.le).2 hComp
    rw [Real.sq_sqrt hLp.le] at hh
    exact (not_le_of_gt H) hh
  · intro U hU
    have hUp:0≤U:=by
      obtain ⟨x,hx⟩:=exists_ne (0:H)
      by_contra! H
      exact (not_le_of_gt (mul_neg_of_neg_of_pos H (sq_pos_of_pos (norm_pos_iff.mpr hx)))) ((sq_nonneg _).trans (hU x))
    have hNorm:‖shear N t‖≤Real.sqrt U:=by
      apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
      intro x
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,Real.sq_sqrt hUp]
      exact hU x
    rw [hS] at hNorm
    have h:=(sq_le_sq₀ hq.le (Real.sqrt_nonneg U)).2 hNorm
    rw [Real.sq_sqrt hUp] at h
    exact h
end
end R157