import R248.ActualSphereSpectralBounds
namespace R248.Actual
open Set Filter MeasureTheory Finset intervalIntegral
open R248.ActualSphereScalar
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 1800000

abbrev SphereMiddle (d:ℕ):Set ℝ:=Icc (1/2:ℝ) (sphereRhoEnd d)
def sphereTangentWeight (d:ℕ) (q:SphereVectorL2 d) [Fact (0<d)] (r:ℝ):ℝ:=
  (1-r)/(d:ℝ)*‖sphereKernelLp (sphereTBoundedMap d r) q‖^2
def sphereTangentTerm {d:ℕ} [Fact (0<d)] (q:SphereVectorL2 d) (j:SpherePosIndex d) (r:ℝ):ℝ:=
  (1-r)/(d:ℝ)*⟪sphereKernelLp (sphereTBoundedMap d r) q,sphereHilbertBasis d j.1⟫_ℝ^2
lemma sphereTangentTerm_cont {d:ℕ} [Fact (0<d)] (q:SphereVectorL2 d) (j:SpherePosIndex d):
    Continuous (sphereTangentTerm q j):=by
  unfold sphereTangentTerm
  exact ((continuous_const.sub continuous_id).div_const _).mul
    (((sphereKernelLp_param_cont (sphereTBoundedMap_cont d) q).inner continuous_const).pow 2)

lemma sphereTau_tangent_energy_scalar {d l:ℕ} (hd:2≤d) {r:ℝ} (hr:1/2≤r) (hr1:r<1):
    (1-r)*(sphereTau d l r/r)^2≤4*r^(2*l):=by
  have hr0:0<r:=by linarith
  have hh:0<1-r:=sub_pos.mpr hr1
  have hτ:=sphereTau_nonneg_le hd l hr0.le hr1
  let W:ℝ:=(1-r)^(-(1/2:ℝ))*r^l
  have hW:0≤W:=by unfold W;positivity
  have h:0≤sphereTau d l r/r:=div_nonneg hτ.1 hr0.le
  have hDiv:sphereTau d l r/r≤2*W:=by
    apply (div_le_iff₀ hr0).mpr
    exact hτ.2.trans (show W≤2*W*r by nlinarith [mul_nonneg hW (show 0≤2*r-1 by linarith)])
  have hB:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h hDiv 2) hh.le
  have he:((1-r)^(-(1/2:ℝ)))^2=(1-r)⁻¹:=by
    rw [←Real.rpow_mul_natCast hh.le,←Real.rpow_neg_one]
    norm_num
  calc
    _≤(1-r)*(2*W)^2:=hB
    _=4*r^(2*l):=by
      unfold W
      rw [mul_pow,mul_pow,he,←pow_mul,Nat.mul_comm l 2]
      field_simp [hh.ne']
      ring

lemma sphereTangentTerm_bound {d:ℕ} [Fact (0<d)] (hd:3≤d) (q:SphereVectorL2 d) (j:SpherePosIndex d)
    {r:ℝ} (hr:r∈SphereMiddle d):
    sphereTangentTerm q j r≤4*⟪q,sphereBasisGrad d j⟫_ℝ^2*(tangentialLambda d j.1.1/(d:ℝ))*r^(2*j.1.1):=by
  have hr0:0<r:=by linarith [hr.1]
  have hr1:r<1:=hr.2.trans_lt (sphereRhoEnd_lt_one d)
  have hl:=sphereLambda_pos (d:=d) (by omega) j.2
  have hD:0<(d:ℝ):=by positivity
  unfold sphereTangentTerm
  rw [sphereBoundedTInner_pos hd hr0 hr.2,mul_pow,mul_pow,Real.sq_sqrt hl.le]
  have h:=sphereTau_tangent_energy_scalar (d:=d) (l:=j.1.1) (by omega) hr.1 hr1
  have h':0≤tangentialLambda d j.1.1/(d:ℝ)*⟪q,sphereBasisGrad d j⟫_ℝ^2:=by positivity
  convert mul_le_mul_of_nonneg_right h h' using 1 <;> ring

lemma sphereTangentTerm_integral {d:ℕ} [Fact (0<d)] (hd:3≤d) (q:SphereVectorL2 d) (j:SpherePosIndex d):
    ∫ r in SphereMiddle d,sphereTangentTerm q j r≤4*⟪q,sphereBasisGrad d j⟫_ℝ^2:=by
  let Λ:=tangentialLambda d j.1.1
  have hΛ:0≤Λ/(d:ℝ):=div_nonneg (sphereLambda_pos (d:=d) (by omega) j.2).le (Nat.cast_nonneg d)
  have hA:1/2≤sphereRhoEnd d:=sphereRhoEnd_half (by omega)
  have hi:IntegrableOn (sphereTangentTerm q j) (SphereMiddle d):=(sphereTangentTerm_cont q j).continuousOn.integrableOn_compact isCompact_Icc
  have hB:=setIntegral_mono_on hi ((continuous_const.mul (continuous_id.pow (2*j.1.1))).continuousOn.integrableOn_compact isCompact_Icc)
    (show MeasurableSet (SphereMiddle d) from measurableSet_Icc) (fun r hr=>sphereTangentTerm_bound hd q j hr)
  rw [MeasureTheory.integral_const_mul] at hB
  have H:=tangential_coeff_bound (d:=d) (l:=j.1.1) (by omega) j.2
  change (Λ/(d:ℝ))*(∫ r in (1/2:ℝ)..sphereRhoEnd d,r^(2*j.1.1))≤1 at H
  rw [intervalIntegral.integral_of_le hA,←integral_Icc_eq_integral_Ioc] at H
  change (Λ/(d:ℝ))*(∫ r in SphereMiddle d,r^(2*j.1.1))≤1 at H
  refine hB.trans ?_
  change 4*⟪q,sphereBasisGrad d j⟫_ℝ^2*(Λ/(d:ℝ))*(∫ r in SphereMiddle d,r^(2*j.1.1))≤_
  calc
    _=(4*⟪q,sphereBasisGrad d j⟫_ℝ^2)*((Λ/(d:ℝ))*(∫ r in SphereMiddle d,r^(2*j.1.1))):=by ring
    _≤(4*⟪q,sphereBasisGrad d j⟫_ℝ^2)*1:=mul_le_mul_of_nonneg_left H (by positivity)
    _=_:=by ring

/-- Spectral square integration of the actual tangent kernel. -/
theorem sphereTangent_energy {d:ℕ} [Fact (0<d)] (hd:3≤d) (q:SphereVectorL2 d):
    ∫ r in SphereMiddle d,sphereTangentWeight d q r≤4*‖q‖^2:=by
  have h1:∀ j:SpherePosIndex d,IntegrableOn (sphereTangentTerm q j) (SphereMiddle d):=
    fun j=>(sphereTangentTerm_cont q j).continuousOn.integrableOn_compact isCompact_Icc
  have hnon:∀ j:SpherePosIndex d, ∀ᵐ r∂volume.restrict (SphereMiddle d),0≤sphereTangentTerm q j r:=by
    intro j
    filter_upwards [ae_restrict_mem (show MeasurableSet (SphereMiddle d) from measurableSet_Icc)] with r hr
    unfold sphereTangentTerm
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr (hr.2.trans (sphereRhoEnd_lt_one d).le)) (Nat.cast_nonneg d)) (sq_nonneg _)
  have hs:Summable (fun j=>4*⟪q,sphereBasisGrad d j⟫_ℝ^2):=by
    have H:=(sphereBasisGrad_ortho (d:=d) (by omega)).inner_products_summable q
    simpa only [real_inner_comm q,Real.norm_eq_abs,sq_abs] using H.mul_left 4
  have hNormEq:∀ j:SpherePosIndex d,(∫ r in SphereMiddle d,‖sphereTangentTerm q j r‖)=
    ∫ r in SphereMiddle d,sphereTangentTerm q j r:=by
    intro j
    exact integral_congr_ae ((hnon j).mono (fun _ hr=>Real.norm_of_nonneg hr))
  have hsI:Summable (fun j:SpherePosIndex d=>∫ r in SphereMiddle d,‖sphereTangentTerm q j r‖):=by
    simp_rw [hNormEq]
    exact Summable.of_nonneg_of_le (fun j=>integral_nonneg_of_ae (hnon j)) (sphereTangentTerm_integral hd q) hs
  have he :∀ r∈SphereMiddle d, sphereTangentWeight d q r=∑' j:SpherePosIndex d,sphereTangentTerm q j r:=by
    intro r hr
    let x:=sphereKernelLp (sphereTBoundedMap d r) q
    have hr0:0<r:=by linarith [hr.1]
    have h0:∀ k:SphereHarmonicIndex d,k.1=0→⟪x,sphereHilbertBasis d k⟫_ℝ=0:=by
      intro k hk
      unfold x
      rw [sphereBoundedTInner hd hr0 hr.2,sphereTangent_zero k hk,inner_zero_right,mul_zero]
    have H:=(sphereParseval_pos x h0).tsum_eq
    unfold sphereTangentWeight sphereTangentTerm
    rw [tsum_mul_left]
    change _*((‖x‖)^2)=_*(∑' j:SpherePosIndex d,⟪x,sphereHilbertBasis d j.1⟫_ℝ^2)
    rw [H]
  have hTS:=integral_tsum_of_summable_integral_norm h1 hsI
  rw [setIntegral_congr_fun measurableSet_Icc he,←hTS]
  simp_rw [hNormEq] at hsI
  have H:=Summable.tsum_le_tsum (sphereTangentTerm_integral hd q) hsI hs
  refine H.trans ?_
  rw [tsum_mul_left]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [real_inner_comm q,Real.norm_eq_abs,sq_abs] using (sphereBasisGrad_ortho (d:=d) (by omega)).tsum_inner_products_le q

#print axioms sphereTangent_energy
end
end R248.Actual
