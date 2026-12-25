import R248.ActualSphereSpectralEnergy
import Mathlib.Data.Complex.ExponentialBounds
namespace R248.Actual
open Set Filter MeasureTheory Finset
open R248.ActualSphereScalar
open scoped Topology RealInnerProductSpace InnerProductSpace ENNReal
noncomputable section
set_option maxHeartbeats 2000000

lemma sphereD0_norm {d:ℕ} [Fact (0<d)] (hd:3≤d) (q:SphereVectorL2 d):
    ‖sphereKernelLp (sphereDBoundedMap d 0) q‖≤14*Real.sqrt (d:ℝ)*‖q‖ :=by
  have hD:0<(d:ℝ):=by positivity
  have hdR:(3:ℝ)≤d:=by exact_mod_cast hd
  have hS:1≤Real.sqrt (d:ℝ):=(Real.le_sqrt (by norm_num) hD.le).mpr (by linarith)
  have hR:=sphereRhoEnd_half (d:=d) (by omega)
  have hM:∀ l:ℕ,|(if l=1 then 1-1/(d:ℝ) else 0)|≤1:=by
    intro l
    by_cases hl:l=1
    · rw [if_pos hl,abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hD).mpr (by linarith)))]
      exact sub_le_self _ (by positivity)
    · simp [hl]
  let F:=fun r:ℝ=>‖sphereKernelLp (sphereDBoundedMap d r) q‖
  have hFc:Continuous F:=(sphereKernelLp_param_cont (sphereDBoundedMap_cont d) q).norm
  let B:=14*Real.sqrt (d:ℝ)*‖q‖
  have hFB:∀ r∈Ioc (0:ℝ) (1/2),F r≤B:=by
    intro r hr
    have hRad:‖sphereKernelLp (sphereRBoundedMap d r) q‖≤9*‖q‖:=by
      apply sphereRadial_receiver _ q (by norm_num)
      intro k
      rw [sphereBoundedRInner hd hr.1 (hr.2.trans hR),abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      let A:=if k.1=1 then 1-1/(d:ℝ) else 0
      have H:=sphereTauDr_small (d:=d) (by omega) k.1 hr.1 hr.2
      have H2:=hM k.1
      calc
        _=|sphereTauDr d k.1 r-A+A|:=by congr 1;ring
        _≤|sphereTauDr d k.1 r-A|+|A|:=abs_add_le _ _
        _≤9:=by unfold A;linarith [hr.2]
    have hTan:‖sphereKernelLp (sphereTBoundedMap d r) q‖≤5*Real.sqrt (d:ℝ)*‖q‖:=by
      apply sphereTangent_receiver (by omega) _ q (by positivity)
      · intro k hk
        rw [sphereBoundedTInner hd hr.1 (hr.2.trans hR),sphereTangent_zero k hk,inner_zero_right,mul_zero]
      · intro j
        rw [sphereBoundedTInner_pos hd hr.1 (hr.2.trans hR),abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        let A:=if j.1.1=1 then 1-1/(d:ℝ) else 0
        let Λ:=Real.sqrt (tangentialLambda d j.1.1)
        have H:=sphereTau_div_small (d:=d) (by omega) j.1.1 hr.1 hr.2 j.2
        have H2:|A| * Λ≤Real.sqrt (d:ℝ):=by
          by_cases hj:j.1.1=1
          · have hΛ:Λ≤Real.sqrt (d:ℝ):=by unfold Λ tangentialLambda;rw [hj];norm_num only [Nat.cast_one,one_mul];exact Real.sqrt_le_sqrt (by linarith)
            exact (mul_le_mul_of_nonneg_right (hM j.1.1) (Real.sqrt_nonneg _)).trans (by simpa [Λ] using hΛ)
          · simp [A,hj,Real.sqrt_nonneg]
        have H3:|sphereTau d j.1.1 r/r|≤|sphereTau d j.1.1 r/r-A|+|A|:=by
          calc
            _=|(sphereTau d j.1.1 r/r-A)+A|:=by congr 1;ring
            _≤_:=abs_add_le _ _
        have H4:=mul_le_mul_of_nonneg_right H3 (Real.sqrt_nonneg (tangentialLambda d j.1.1))
        rw [add_mul] at H4
        change _*Λ≤5*Real.sqrt (d:ℝ)
        have H5:|sphereTau d j.1.1 r/r-A| * Λ≤8*Real.sqrt (d:ℝ)*r:=by unfold Λ A;rw [mul_comm];exact H
        nlinarith [mul_le_mul_of_nonneg_left hr.2 (Real.sqrt_nonneg (d:ℝ))]
    unfold F B
    rw [sphereKernel_decompose r q]
    exact (norm_add_le _ _).trans ((add_le_add hRad hTan).trans (by nlinarith [mul_le_mul_of_nonneg_right hS (norm_nonneg q)]))
  have hClosed:IsClosed {r|F r≤B}:=isClosed_le hFc continuous_const
  have hIncl:=closure_minimal hFB hClosed
  exact hIncl (by rw [closure_Ioc (by norm_num:(0:ℝ)≠1/2)];norm_num)

lemma sphereLog_sqrt_ge_one {d:ℕ} (hd:3≤d):1≤Real.sqrt (Real.log ((d:ℝ)+2)):=by
  have hdR:(3:ℝ)≤d:=by exact_mod_cast hd
  have hE:Real.exp 1≤(d:ℝ)+2:=Real.exp_one_lt_d9.le.trans (by linarith)
  have hL:=Real.log_le_log (Real.exp_pos 1) hE
  rw [Real.log_exp] at hL
  exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by simpa using hL)

lemma sphereMiddle_cont_memLp (d:ℕ) {F:ℝ→ℝ} (hF:Continuous F):
    MemLp F 2 (volume.restrict (SphereMiddle d)):=by
  letI:IsFiniteMeasure (volume.restrict (SphereMiddle d):Measure ℝ):=
    ⟨by rw [Measure.restrict_apply_univ];exact isCompact_Icc.measure_lt_top⟩
  obtain ⟨M,hM⟩:=(show IsCompact (SphereMiddle d) from isCompact_Icc).exists_bound_of_continuousOn hF.continuousOn
  exact MemLp.of_bound hF.measurable.aestronglyMeasurable M
    ((ae_restrict_mem (show MeasurableSet (SphereMiddle d) from measurableSet_Icc)).mono hM)

lemma sphereTangent_middle_L1 {d:ℕ} [Fact (0<d)] (hd:3≤d) (q:SphereVectorL2 d):
    ∫ r in SphereMiddle d,‖sphereKernelLp (sphereTBoundedMap d r) q‖ ≤
      2*Real.sqrt (d:ℝ)*Real.sqrt (Real.log ((d:ℝ)+2))*‖q‖:=by
  let H:=fun r:ℝ=>1-(sphereRhoClamp d r:ℝ)
  let T:=fun r:ℝ=>‖sphereKernelLp (sphereTBoundedMap d r) q‖
  let f:=fun r:ℝ=>Real.sqrt (H r/(d:ℝ))*T r
  let g:=fun r:ℝ=>(Real.sqrt (H r))⁻¹
  have hD:0<(d:ℝ):=by positivity
  have hH:∀ r,0<H r:=fun r=>sub_pos.mpr (sphereRhoClamp d r).2.2
  have hHc:Continuous H:=continuous_const.sub (continuous_subtype_val.comp (sphereRhoClamp_cont d))
  have hTc:Continuous T:=(sphereKernelLp_param_cont (sphereTBoundedMap_cont d) q).norm
  have hFc:Continuous f:=(hHc.div_const _).sqrt.mul hTc
  have hGc:Continuous g:=hHc.sqrt.inv₀ (fun r=>Real.sqrt_ne_zero'.mpr (hH r))
  have hf:sphereTangentWeight d q =ᵐ[volume.restrict (SphereMiddle d)] (fun r=>f r^2):=by
    filter_upwards [ae_restrict_mem (show MeasurableSet (SphereMiddle d) from measurableSet_Icc)] with r hr
    have h:=sphereRhoClamp_eq (by linarith [hr.1]) hr.2
    unfold sphereTangentWeight f H T
    rw [h,mul_pow,Real.sq_sqrt (div_nonneg (sub_nonneg.mpr (hr.2.trans (sphereRhoEnd_lt_one d).le)) hD.le)]
    -- h used under sqrt argument already
  have hHpoint:∀ r∈SphereMiddle d,H r=1-r:=by
    intro r hr;unfold H;rw [sphereRhoClamp_eq (by linarith [hr.1]) hr.2]
  have hgg:(∫ r in SphereMiddle d,g r^2)=Real.log (((d:ℝ)+1)/2):=by
    have he:∀ r∈SphereMiddle d,g r^2=(1-r)⁻¹:=by
      intro r hr
      unfold g
      rw [inv_pow,Real.sq_sqrt (hH r).le,hHpoint r hr]
    rw [setIntegral_congr_fun measurableSet_Icc he,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (sphereRhoEnd_half (d:=d) (by omega))]
    exact integral_one_sub_rho_inv (by omega)
  have hff:(∫ r in SphereMiddle d,f r^2)≤4*‖q‖^2:=by rw [←integral_congr_ae hf];exact sphereTangent_energy hd q
  have hfg:(∫ r in SphereMiddle d,f r*g r)=(∫ r in SphereMiddle d,T r)/Real.sqrt (d:ℝ):=by
    rw [←MeasureTheory.integral_div]
    apply setIntegral_congr_fun measurableSet_Icc
    intro r hr
    change Real.sqrt (H r/(d:ℝ))*T r*(Real.sqrt (H r))⁻¹=T r/Real.sqrt (d:ℝ)
    rw [Real.sqrt_div (hH r).le]
    field_simp [Real.sqrt_ne_zero'.mpr (hH r),Real.sqrt_ne_zero'.mpr hD] <;> ring
  have hc:=integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=volume.restrict (SphereMiddle d))
    Real.HolderConjugate.two_two (Eventually.of_forall (fun r=>show 0≤f r by unfold f T;positivity))
    (Eventually.of_forall (fun r=>show 0≤g r by unfold g;positivity))
    (by simpa using sphereMiddle_cont_memLp d hFc) (by simpa using sphereMiddle_cont_memLp d hGc)
  simp only [Real.rpow_two,←Real.sqrt_eq_rpow] at hc
  change (∫ r in SphereMiddle d,f r*g r)≤Real.sqrt (∫ r in SphereMiddle d,f r^2)*Real.sqrt (∫ r in SphereMiddle d,g r^2) at hc
  rw [hfg] at hc
  have hF:=Real.sqrt_le_sqrt hff
  have hG:Real.sqrt (∫ r in SphereMiddle d,g r^2)≤Real.sqrt (Real.log ((d:ℝ)+2)):=by
    rw [hgg]
    exact Real.sqrt_le_sqrt (log_half_succ_le_log_add_two d)
  have hFF:Real.sqrt (4*‖q‖^2)=2*‖q‖:=by rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq (norm_nonneg _)];norm_num
  rw [hFF] at hF
  have Hbound:=hc.trans (mul_le_mul hF hG (Real.sqrt_nonneg _) (by positivity:0≤2*‖q‖))
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hD)).mp at Hbound
  unfold T at Hbound
  convert Hbound using 1 <;> ring

lemma sphereMiddle_rpow_integral {d:ℕ} (hd:3≤d):
    ∫ r in SphereMiddle d,(1-r)^(-(3/2:ℝ))≤4*Real.sqrt (d:ℝ):=by
  have hA:1/2≤sphereRhoEnd d:=sphereRhoEnd_half (by omega)
  have hR:sphereRhoEnd d<1:=sphereRhoEnd_lt_one d
  have hPos:∀ r∈SphereMiddle d,0<1-r:=fun r hr=>sub_pos.mpr (hr.2.trans_lt hR)
  have hDeriv:∀ r∈SphereMiddle d,HasDerivAt (fun x:ℝ=>2*(1-x)^(-(1/2:ℝ))) ((1-r)^(-(3/2:ℝ))) r:=by
    intro r hr
    have h:=((hasDerivAt_const r (1:ℝ)).sub (hasDerivAt_id r)).rpow_const
      (p:=-(1/2:ℝ)) (Or.inl (hPos r hr).ne')
    have H:=h.const_mul 2
    convert H using 1 <;> simp <;> ring
  have hc:ContinuousOn (fun r:ℝ=>(1-r)^(-(3/2:ℝ))) (SphereMiddle d):=
    (continuous_const.sub continuous_id).continuousOn.rpow_const (fun r hr=>Or.inl (hPos r hr).ne')
  have he:(∫ r in SphereMiddle d,(1-r)^(-(3/2:ℝ)))=
    2*(1-sphereRhoEnd d)^(-(1/2:ℝ))-2*(1-(1/2:ℝ))^(-(1/2:ℝ)):=by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hA]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x:ℝ=>2*(1-x)^(-(1/2:ℝ)))
      (by rw [uIcc_of_le hA];exact hDeriv) (by apply ContinuousOn.intervalIntegrable;rw [uIcc_of_le hA];exact hc)
  rw [he]
  have hD:0<(d:ℝ):=by positivity
  have hEq:1-sphereRhoEnd d=((d:ℝ)+1)⁻¹:=by unfold sphereRhoEnd;field_simp <;> ring
  rw [hEq,←Real.rpow_neg_one,←Real.rpow_mul (by positivity),show (-1:ℝ)*(-(1/2:ℝ))=1/2 by ring,←Real.sqrt_eq_rpow]
  have hS:Real.sqrt ((d:ℝ)+1)≤2*Real.sqrt (d:ℝ):=by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    rw [mul_pow,Real.sq_sqrt hD.le]
    have hdR:3≤(d:ℝ):=by exact_mod_cast hd
    nlinarith
  have hp:0≤2*(1-(1/2:ℝ))^(-(1/2:ℝ)):=by positivity
  linarith

/-- Complete dimension-uniform integrated bound for the true spherical
kernel minus its zero-radius limit. -/
theorem sphereD_integral_bound {d:ℕ} [Fact (0<d)] (hd:3≤d) (q:SphereVectorL2 d):
    IntegrableOn (fun r=>‖sphereKernelLp (sphereDBoundedMap d r) q-sphereKernelLp (sphereDBoundedMap d 0) q‖/r)
      (Ioc 0 (sphereRhoEnd d)) ∧
    (∫ r in Ioc 0 (sphereRhoEnd d),‖sphereKernelLp (sphereDBoundedMap d r) q-sphereKernelLp (sphereDBoundedMap d 0) q‖/r)
      ≤100*Real.sqrt (d:ℝ)*Real.sqrt (Real.log ((d:ℝ)+2))*‖q‖:=by
  let D:=fun r:ℝ=>sphereKernelLp (sphereDBoundedMap d r) q
  let R:=fun r:ℝ=>sphereKernelLp (sphereRBoundedMap d r) q
  let T:=fun r:ℝ=>sphereKernelLp (sphereTBoundedMap d r) q
  let F:=fun r:ℝ=>‖D r-D 0‖/r
  let B:=Real.sqrt (d:ℝ)*‖q‖
  let L:=Real.sqrt (Real.log ((d:ℝ)+2))
  let U:=Ioc (0:ℝ) (1/2)
  let V:=Ioc (1/2:ℝ) (sphereRhoEnd d)
  have hB:0≤B:=by unfold B;positivity
  have hL:1≤L:=sphereLog_sqrt_ge_one hd
  have hRho:=sphereRhoEnd_half (d:=d) (by omega)
  have hFc:ContinuousOn F (SphereMiddle d):=by
    unfold F D
    exact ((sphereKernelLp_param_cont (sphereDBoundedMap_cont d) q).sub continuous_const).norm.continuousOn.div
      continuous_id.continuousOn (fun r hr=>by linarith [hr.1])
  have hFm:Measurable F:=by
    unfold F D
    exact (((sphereKernelLp_param_cont (sphereDBoundedMap_cont d) q).sub continuous_const).norm.measurable).div measurable_id
  have hSmall:∀ r∈U,0≤F r ∧ F r≤48*B:=by
    intro r hr
    refine ⟨div_nonneg (norm_nonneg _) hr.1.le,?_⟩
    apply (div_le_iff₀ hr.1).mpr
    have H:=sphereDBounded_diff_zero hd hr.1 hr.2 q
    unfold B D
    convert H using 1 <;> ring
  have hUI:IntegrableOn F U:=by
    letI:IsFiniteMeasure (volume.restrict U:Measure ℝ):=⟨by rw [Measure.restrict_apply_univ];exact (measure_mono Set.Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top⟩
    apply (integrable_const (μ:=volume.restrict U) (48*B)).mono' hFm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (show MeasurableSet U from measurableSet_Ioc)] with r hr
    rw [Real.norm_of_nonneg (hSmall r hr).1]
    exact (hSmall r hr).2
  have hUB:(∫ r in U,F r)≤24*B:=by
    have H:=setIntegral_mono_on hUI (integrable_const (48*B)) measurableSet_Ioc (fun r hr=>(hSmall r hr).2)
    rw [MeasureTheory.integral_const,measureReal_restrict_apply_univ,Measure.real,Real.volume_Ioc] at H
    norm_num [smul_eq_mul] at H
    nlinarith
  have hVI':IntegrableOn F (SphereMiddle d):=hFc.integrableOn_compact isCompact_Icc
  have hVI:IntegrableOn F V:=hVI'.mono_set Set.Ioc_subset_Icc_self
  have hD0:=sphereD0_norm hd q
  have hP:∀ r∈SphereMiddle d,F r≤4*(1-r)^(-(3/2:ℝ))*‖q‖+2*‖T r‖+28*B:=by
    intro r hr
    have hr0:0<r:=by linarith [hr.1]
    have hr1:r<1:=hr.2.trans_lt (sphereRhoEnd_lt_one d)
    have hRad:=sphereRBounded_large hd hr0 hr.2 q
    have hEq:D r=R r+T r:=sphereKernel_decompose r q
    have hN:‖D r-D 0‖≤2*(1-r)^(-(3/2:ℝ))*‖q‖+‖T r‖+14*B:=by
      rw [hEq]
      exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add_right hRad _)) (by unfold B;convert hD0 using 1 <;> ring))
    have hM:0≤2*(1-r)^(-(3/2:ℝ))*‖q‖+‖T r‖+14*B:=by
      have h:=Real.rpow_nonneg (sub_nonneg.mpr hr1.le) (-(3/2:ℝ))
      positivity
    have H:=div_le_div_of_nonneg_right hN hr0.le
    have hInv:1/r≤2:=(div_le_iff₀ hr0).mpr (by linarith [hr.1])
    calc
      F r≤_:=H
      _=(2*(1-r)^(-(3/2:ℝ))*‖q‖+‖T r‖+14*B)*(1/r):=by ring
      _≤_:=by
        have M:=mul_le_mul_of_nonneg_left hInv hM
        nlinarith
  have hRP:ContinuousOn (fun r:ℝ=>(1-r)^(-(3/2:ℝ))) (SphereMiddle d):=
    (continuous_const.sub continuous_id).continuousOn.rpow_const
      (fun r hr=>Or.inl (sub_pos.mpr (hr.2.trans_lt (sphereRhoEnd_lt_one d))).ne')
  have hRC:ContinuousOn (fun r:ℝ=>4*(1-r)^(-(3/2:ℝ))*‖q‖) (SphereMiddle d):=
    (continuous_const.continuousOn.mul hRP).mul continuous_const.continuousOn
  have hRI:IntegrableOn (fun r:ℝ=>4*(1-r)^(-(3/2:ℝ))*‖q‖) (SphereMiddle d):=hRC.integrableOn_compact isCompact_Icc
  have hTi:IntegrableOn (fun r=>2*‖T r‖) (SphereMiddle d):=
    (continuous_const.mul (sphereKernelLp_param_cont (sphereTBoundedMap_cont d) q).norm).continuousOn.integrableOn_compact isCompact_Icc
  have hEi:IntegrableOn (fun r=>4*(1-r)^(-(3/2:ℝ))*‖q‖+2*‖T r‖+28*B) (SphereMiddle d):=
    (hRI.add hTi).add (integrable_const _)
  have hVBound:(∫ r in V,F r)≤16*B+4*B*L+28*B:=by
    rw [←integral_Icc_eq_integral_Ioc]
    change (∫ r in SphereMiddle d,F r)≤_
    have H:=setIntegral_mono_on hVI' hEi measurableSet_Icc hP
    have hAdd:=MeasureTheory.integral_add (hRI.add hTi) (integrable_const (μ:=volume.restrict (SphereMiddle d)) (28*B))
    change (∫ r in SphereMiddle d,4*(1-r)^(-(3/2:ℝ))*‖q‖+2*‖T r‖+28*B)=
      (∫ r in SphereMiddle d,4*(1-r)^(-(3/2:ℝ))*‖q‖+2*‖T r‖)+(∫ _r in SphereMiddle d,28*B) at hAdd
    have hAdd' := MeasureTheory.integral_add hRI hTi
    rw [hAdd,hAdd',MeasureTheory.integral_mul_const,MeasureTheory.integral_const_mul,MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const,measureReal_restrict_apply_univ,Measure.real,Real.volume_Icc] at H
    have hRpow:=sphereMiddle_rpow_integral hd
    have hTan:=sphereTangent_middle_L1 hd q
    have hVol:((ENNReal.ofReal (sphereRhoEnd d-1/2)).toReal)≤1:=by
      rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hRho)]
      linarith [sphereRhoEnd_lt_one d]
    refine H.trans ?_
    unfold B L
    rw [smul_eq_mul]
    have A:=mul_le_mul_of_nonneg_right hRpow (norm_nonneg q)
    have C:=mul_le_mul_of_nonneg_right hVol (show 0≤28*B from mul_nonneg (by norm_num) hB)
    change (∫ r in SphereMiddle d,‖T r‖)≤_ at hTan
    unfold B at C
    nlinarith
  have hUV:U∪V=Ioc 0 (sphereRhoEnd d):=Ioc_union_Ioc_eq_Ioc (by norm_num) hRho
  have hI:IntegrableOn F (Ioc 0 (sphereRhoEnd d)):=hUV ▸ hUI.union hVI
  refine ⟨hI,?_⟩
  change (∫ r in Ioc 0 (sphereRhoEnd d),F r)≤100*Real.sqrt (d:ℝ)*L*‖q‖
  rw [←hUV,setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hUI hVI]
  have hL1:B≤B*L:=le_mul_of_one_le_right hB hL
  change (∫ r in U,F r)+(∫ r in V,F r)≤100*Real.sqrt (d:ℝ)*L*‖q‖
  have hSum:=add_le_add hUB hVBound
  have hLast:24*B+(16*B+4*B*L+28*B)≤100*B*L:=by nlinarith
  have H:=hSum.trans hLast
  unfold B at H
  convert H using 1 <;> ring

#print axioms sphereD_integral_bound
end
end R248.Actual
