import R245.ActualMainComplete
namespace R245
open MeasureTheory Set Filter Finset Complex
open scoped ENNReal NNReal Topology Classical
noncomputable section

/-- Literal chain rule equality in Eq. (5), before applying the sign of q-1. -/
theorem theorem_eq5_identity {d:ℕ} (q eps lam t:ℝ) (hla:0≤lam) (ht:0<t)
    {f:HeatSpace d→ℂ} (hf:Integrable f) (hfm:Measurable f) (x:HeatSpace d):
    (1+lam)*(∑ i,heatU2 q eps lam t f i x)-heatUT q eps lam t f x=
      2*q*(heatF lam t f x+eps)^(q-1)*heatQReal lam t f x+
      (1+lam)*q*(q-1)*(heatF lam t f x+eps)^(q-2)*(∑ i,(heatF1 lam t f i x)^2):=by
  unfold heatUT heatU2
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  have hID:=heatF_subcaloric_identity lam t hla ht hf hfm x
  let F:=heatF lam t f x+eps
  let Q:=heatQReal lam t f x
  let S:=∑ i,heatF2 lam t f i x
  let T:=heatFT lam t f x
  let G:=∑ i,(heatF1 lam t f i x)^2
  change (1+lam)*S-T=2*Q at hID
  change (1+lam)*(q*(q-1)*F^(q-2)*G+q*F^(q-1)*S)-q*F^(q-1)*T=
    2*q*F^(q-1)*Q+(1+lam)*q*(q-1)*F^(q-2)*G
  calc
    _=q*F^(q-1)*((1+lam)*S-T)+(1+lam)*q*(q-1)*F^(q-2)*G:=by ring
    _=_:=by rw [hID];ring

#print axioms theorem_eq5_identity
/-- Eq. (6) for bounded continuous integrable inputs of finite p-energy;
actual heat comparison is discharged, including zero aperture. -/
theorem theorem_eq6_actual {d:ℕ} (p p0 lam:ℝ) (hp:1<p) (hp2:p<2)
    (hla:0≤lam) (hp0lo:1+lam/(1+lam)<p0) (hp0p:p0<p)
    {f:HeatSpace d→ℂ} (hf:Continuous f) (hI:Integrable f volume) (M:ℝ) (hM:∀ y,‖f y‖≤M):
    (∫⁻ x,∫⁻ t in Ioi (0:ℝ),heatWeightedEn (p/2) lam t f x)≤
      (ENNReal.ofReal (eta p lam))⁻¹*complexInputEnergy p f:=by
  have hp0:1<p0:=by linarith [div_nonneg hla (by linarith:0≤1+lam)]
  have heta:0<eta p lam:=(eta_pos_iff hp hp2).2 ((hypercontractivity_threshold_iff hp hp2 hla).1 (hp0lo.trans hp0p))
  exact heatWeightedEn_global_energy p p0 lam hp hp2 (by linarith) hp0p hla heta hI hf.measurable
    (heatComparison_bounded p0 lam hp0 hla (by linarith) hf hI M hM)

/-- Eq. (7), including the zero-aperture case via the unaveraged
actual Gaussian gradient formula. -/
theorem theorem_eq7_actual {d:ℕ} (p lam t:ℝ) (x:HeatSpace d) (ht:0<t) (hla:0≤lam):
    actualQ lam t (gaussInput d) x=
      ENNReal.ofReal (Real.exp (-radiusSq x) *
       (Real.exp (exponent d p lam t (radiusSq x)) *
        (radiusSq x/(1+cParam lam*t)^2+2*(d:ℝ)*lam*t/((1+2*t)*(1+cParam lam*t))))) := by
  rcases eq_or_lt_of_le hla with h0|hpos
  · subst lam
    rw [actualQ,zero_mul,heatPos_zero,heatGradSq_gauss t x ht]
    congr 1
    let u:ℝ:=1+2*t
    have hu:0<u:=by dsimp[u];positivity
    simp only [cParam,mul_zero,add_zero,zero_mul,zero_div]
    change u^(-(d:ℝ)-2)*radiusSq x*Real.exp (-radiusSq x/u)=
      Real.exp (-radiusSq x)*(Real.exp (exponent d p 0 t (radiusSq x))*(radiusSq x/u^2))
    have he:exponent d p 0 t (radiusSq x)=-(d:ℝ)*Real.log u+radiusSq x*(1-1/u):=by
      dsimp [exponent,cParam,u];ring
    rw [he,Real.exp_add,mul_comm (-(d:ℝ)) (Real.log u),←Real.rpow_def_of_pos hu]
    have hp2:u^(-2:ℝ)=(u^2)⁻¹:=by rw [Real.rpow_neg hu.le,show (2:ℝ)=(↑(2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
    rw [show -(d:ℝ)-2=-(d:ℝ)+(-2:ℝ) by ring,Real.rpow_add hu,hp2]
    have hex:Real.exp (-radiusSq x)*Real.exp (radiusSq x*(1-1/u))=Real.exp (-radiusSq x/u):=by
      rw [←Real.exp_add];congr 1;ring
    rw [←hex]
    ring
  · exact actualQ_gauss_exact p lam t x ht hpos

#print axioms theorem_eq7_actual
#print axioms theorem_eq6_actual
#print axioms theorem_2_1_actual
#print axioms theorem_2_1_subcritical_actual
#print axioms heatComparison_bounded
#print axioms heatF_subcaloric_identity
#print axioms heatF_grad_bound
#print axioms heatU_subcaloric
#print axioms actualHeatMax_energy
#print axioms heatPos_le_actualHeatMax
#print axioms actual_critical_lower
#print axioms actual_supercritical_lower
#print axioms actual_p2_norm
#print axioms actual_pgt2
end
end R245
