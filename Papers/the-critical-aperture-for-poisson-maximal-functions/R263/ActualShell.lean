import R263.AngularIntegral
import R263.LowerBound
namespace R263
open MeasureTheory Set Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

lemma ballVolume_formula {d:ℕ} (hd:0<d):
    ballVolume d=ENNReal.ofReal (Real.pi^((d:ℝ)/2)/Gamma ((d:ℝ)/2+1)) := by
  letI:Nonempty (Fin d):=⟨⟨0,hd⟩⟩
  unfold ballVolume
  rw [EuclideanSpace.volume_ball (Fin d)]
  simp only [ENNReal.ofReal_one,one_pow,one_mul,Fintype.card_fin]
  congr 2
  rw [Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul Real.pi_pos.le]
  congr 1;ring

lemma shell_kernel_coeff (n:ℕ) {t:ℝ} (ht:0<t):
    ((n+1:ℕ):ℝ≥0∞)*ballVolume (n+1)*
      ENNReal.ofReal (Gamma (((n:ℝ)+3)/2)/Real.pi^(((n:ℝ)+3)/2)*t) =
    ENNReal.ofReal (((n:ℝ)+1)*t/Real.pi) := by
  rw [ballVolume_formula (by omega:0<n+1),← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  push_cast
  have hgamma:((n:ℝ)+1)/2+1=((n:ℝ)+3)/2:=by ring
  rw [hgamma,show ((n:ℝ)+3)/2=((n:ℝ)+1)/2+1 by ring,Real.rpow_add Real.pi_pos,Real.rpow_one]
  have hG:0<Gamma (((n:ℝ)+1)/2+1):=Gamma_pos_of_pos (by positivity)
  have hP:0<Real.pi^(((n:ℝ)+1)/2):=Real.rpow_pos_of_pos Real.pi_pos _
  congr 1
  field_simp [hG.ne',hP.ne',Real.pi_pos.ne']
  ring

def shellIntegrand (n:ℕ) (t b:ℝ) (g:ℝ→ℝ≥0∞) (r u:ℝ):ℝ≥0∞ :=
  ENNReal.ofReal ((r^(n+1)*angularWeight n u)/(shellD t b r u)^(((n:ℝ)+3)/2))*g r

lemma shellK_measurable (n:ℕ) (t b:ℝ) {g:ℝ→ℝ≥0∞} (hg:Measurable g):
    Measurable (fun v:ℝ×ℝ=>ENNReal.ofReal ((t^2+(b-v.1)^2+v.2^2)^(-(((n:ℝ)+3)/2)))*
      g (√(v.1^2+v.2^2))) := by
  have hA:Measurable (fun v:ℝ×ℝ=>t^2+(b-v.1)^2+v.2^2):=by fun_prop
  have hB:Measurable (fun v:ℝ×ℝ=>√(v.1^2+v.2^2)):=by fun_prop
  exact (hA.pow_const _).ennreal_ofReal.mul (hg.comp hB)

theorem actual_shell_integral (n:ℕ) {t:ℝ} (ht:0<t) (b:ℝ)
    {g:ℝ→ℝ≥0∞} (hg:Measurable g):
    poissonPos t (fun z:Space (n+2)=>g (radius z)) (axis b) =
      ENNReal.ofReal (((n:ℝ)+1)*t/Real.pi)*
      (∫⁻ r in Ioi (0:ℝ),∫⁻ u in Ioo (-1:ℝ) 1,shellIntegrand n t b g r u) := by
  let m:ℝ:=((n:ℝ)+3)/2
  let C:ℝ:=Gamma m/Real.pi^m*t
  have hm:0 < m:=by dsimp [m];positivity
  have hC:0≤C:=by dsimp[C];exact mul_nonneg (div_nonneg (Gamma_pos_of_pos hm).le (Real.rpow_nonneg Real.pi_pos.le _)) ht.le
  let K:ℝ×ℝ→ℝ≥0∞:=fun v=>ENNReal.ofReal ((t^2+(b-v.1)^2+v.2^2)^(-m))*g (√(v.1^2+v.2^2))
  have hK:Measurable K:=shellK_measurable n t b hg
  have hpt(z:Space (n+2)):poissonDensity t (axis b) z*g (radius z)=
      ENNReal.ofReal C*K (z 0,radius (tailVec z)) := by
    unfold poissonDensity poissonKernel
    have hz:radius z=√(z 0^2+radius (tailVec z)^2):=by unfold radius;rw [radiusSq_split];rfl
    rw [radiusSq_axis_sub,hz]
    push_cast
    rw [show ((n:ℝ)+1+1+1)/2=m by dsimp[m];ring]
    have hpow:0≤t^2+(b-z 0)^2+radius (tailVec z)^2:=by positivity
    change ENNReal.ofReal (C/(t^2+((b-z 0)^2+radius (tailVec z)^2))^m)*g (√(z 0^2+radius (tailVec z)^2))=_
    unfold K
    rw [← mul_assoc,← ENNReal.ofReal_mul hC]
    congr 2
    rw [Real.rpow_neg hpow,div_eq_mul_inv]
    congr 2
    ring
  unfold poissonPos
  simp_rw [hpt]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,integral_split_radial n K hK,
      angular_integral n K hK]
  rw [← mul_assoc]
  -- normalize the scalar coefficient and substitute rho/u coordinates.
  have hCeq:ENNReal.ofReal C*((↑(n+1):ℝ≥0∞)*ballVolume (n+1))=
      ENNReal.ofReal (((n:ℝ)+1)*t/Real.pi):=by
    rw [mul_comm]; exact shell_kernel_coeff n ht
  rw [hCeq]
  congr 1
  apply setLIntegral_congr_fun measurableSet_Ioi
  refine Eventually.of_forall fun r hr=>?_
  apply setLIntegral_congr_fun measurableSet_Ioo
  refine Eventually.of_forall fun u hu=>?_
  have hr0:0<r:=hr
  have hs:=angularScale_sq hu
  have hU:0<1-u^2:=by rw [← hs];exact sq_pos_of_pos (angularScale_pos hu)
  have hD0:0<t^2+(b-r*u)^2+(r*angularScale u)^2:=by positivity
  have hD:t^2+(b-r*u)^2+(r*angularScale u)^2=shellD t b r u:=by
    unfold shellD
    rw [mul_pow,hs]
    ring
  have hR:√((r*u)^2+(r*angularScale u)^2)=r:=by
    rw [mul_pow,mul_pow,hs,show r^2*u^2+r^2*(1-u^2)=r^2 by ring,sqrt_sq hr0.le]
  unfold K shellIntegrand
  rw [hR,hD,← mul_assoc,← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hr0.le _) (show 0≤angularWeight n u from Real.rpow_nonneg hU.le _))]
  congr 2
  rw [Real.rpow_neg (hD ▸ hD0).le,div_eq_mul_inv]

end
end R263
