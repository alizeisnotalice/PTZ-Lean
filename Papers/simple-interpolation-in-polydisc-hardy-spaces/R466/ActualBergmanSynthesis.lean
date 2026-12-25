import R466.ActualBergmanSI
import R466.ActualHardyPackingFromSI
namespace R466
open MeasureTheory Set Metric Complex Filter
open scoped ENNReal BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 2000000
universe u

def areaBergmanKernel {d:ℕ} (z w:Fin d→ℂ):ℂ:=
   (polydisc d 1).indicator (fun w=>(starRingEnd ℂ) (productBergmanConj z w)) w

theorem areaBergmanKernel_measurable {d:ℕ} (z:Fin d→ℂ) (hz:z∈polydisc d 1):
    Measurable (areaBergmanKernel z):=by
  unfold areaBergmanKernel
  apply (ContinuousOn.measurable_piecewise (f:=fun w=>(starRingEnd ℂ) (productBergmanConj z w))
    (g:=fun _=>0) ?_ continuousOn_const (polydisc_isOpen d 1).measurableSet)
  exact Complex.continuous_conj.continuousOn.comp ((productBergmanConj_continuousOn z hz).mono
    (fun w hw j=>(hw j).le)) (fun _ _=>mem_univ _)

theorem areaBergmanKernel_bound {d:ℕ} (z:Fin d→ℂ) (hz:z∈polydisc d 1):
    ∃ C:ℝ,0<C ∧ ∀ w,‖areaBergmanKernel z w‖≤C:=by
  obtain ⟨C,hC,H⟩:=productBergmanConj_bound z hz
  refine ⟨C,hC,?_⟩
  intro w
  by_cases hw:w∈polydisc d 1
  · simpa [areaBergmanKernel,hw] using H w hw
  · simp [areaBergmanKernel,hw,hC.le]

theorem areaBergmanNormalized {d:ℕ} (z w:Fin d→ℂ):
    bergmanNormalizedKernel z w=(↑(bergmanWeight z):ℂ)*areaBergmanKernel z w:=by
  by_cases hw:w∈polydisc d 1
  · rw [areaBergmanKernel,indicator_of_mem hw,productBergmanConj,map_prod]
    unfold bergmanNormalizedKernel bergmanWeight
    have hball:∀ j,w j∈ball (0:ℂ) 1:=fun j=>by simpa [dist_zero_right] using hw j
    simp only [indicator_of_mem (hball _),oneNormalizedKernel,oneBergmanConj,div_eq_mul_inv,mul_pow,
      Complex.ofReal_prod,Complex.ofReal_pow,map_pow,map_inv₀,map_sub,map_one,map_mul,Complex.conj_conj]
    rw [Finset.prod_mul_distrib]
    rfl
  · rw [areaBergmanKernel,indicator_of_notMem hw,mul_zero]
    have H:∃ j,¬‖w j‖<1:=by simpa [polydisc] using hw
    obtain ⟨j,hj⟩:=H
    unfold bergmanNormalizedKernel
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [indicator_of_notMem (by simpa [dist_zero_right] using hj)]

theorem BergmanSpace.memLp {d:ℕ} {p:ℝ} [Fact (1≤p)] (f:BergmanSpace d p):
    MemLp f.val (ENNReal.ofReal p) (bergmanDiskMeasure d):=
  ⟨f.measurable.aestronglyMeasurable,lt_top_iff_ne_top.mpr f.property.2.1⟩

theorem BergmanSpace.integrable {d:ℕ} {p:ℝ} [Fact (1≤p)] (f:BergmanSpace d p):
    Integrable f.val (bergmanDiskMeasure d):=
  f.memLp.integrable (by rw [←ENNReal.ofReal_one];exact ENNReal.ofReal_le_ofReal Fact.out)

theorem actual_areaBergman_pair {d:ℕ} {p:ℝ} [Fact (1≤p)] (f:BergmanSpace d p)
    (z:Fin d→ℂ) (hz:z∈polydisc d 1):
    (∫ w,(starRingEnd ℂ) (areaBergmanKernel z w)*f.val w ∂bergmanDiskMeasure d)=f.val z:=by
  rw [←actual_product_bergman f.val f.property.1 f.integrable z hz]
  apply setIntegral_congr_fun (polydisc_isOpen d 1).measurableSet
  intro w hw
  simp [areaBergmanKernel,hw]

def finiteBergmanSynthesis {ι:Type u} [Fintype ι] {d:ℕ} (p:ℝ) (z:ι→Fin d→ℂ)
    (c:ι→ℂ) (w:Fin d→ℂ):ℂ:=
  ∑ i,c i*(↑(bergmanWeight (z i)^(1/p)):ℂ)*areaBergmanKernel (z i) w

def finiteBergmanPair {ι:Type u} [Fintype ι] {d:ℕ} (z:ι→Fin d→ℂ) (a:ι→ℂ) (w:Fin d→ℂ):ℂ:=
  ∑ i,a i*(starRingEnd ℂ) (areaBergmanKernel (z i) w)

theorem finiteBergmanPair_bound {ι:Type u} [Fintype ι] {d:ℕ} (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (a:ι→ℂ):∃ C:ℝ,0≤C ∧ ∀ w,‖finiteBergmanPair z a w‖≤C:=by
  choose B hB HB using (fun i=>areaBergmanKernel_bound (z i) (hz i))
  refine ⟨∑ i,‖a i‖*B i,Finset.sum_nonneg (fun i _=>mul_nonneg (norm_nonneg _) (hB i).le),?_⟩
  intro w
  unfold finiteBergmanPair
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun i _=>by
    rw [norm_mul,Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (HB i w) (norm_nonneg _)))

theorem finiteBergmanPair_measurable {ι:Type u} [Fintype ι] {d:ℕ} (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (a:ι→ℂ):Measurable (finiteBergmanPair z a):=
  Finset.measurable_sum _ (fun i _=>measurable_const.mul (Complex.continuous_conj.measurable.comp (areaBergmanKernel_measurable _ (hz i))))

theorem finiteBergmanPair_exact {ι:Type u} [Fintype ι] {d:ℕ} {p:ℝ} [Fact (1≤p)]
    (f:BergmanSpace d p) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1) (a:ι→ℂ):
    (∫ w,finiteBergmanPair z a w*f.val w ∂bergmanDiskMeasure d)=∑ i,a i*f.val (z i):=by
  unfold finiteBergmanPair
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [integral_finset_sum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_const_mul,actual_areaBergman_pair f _ (hz i)]
  · intro i _
    obtain ⟨C,hC,HB⟩:=areaBergmanKernel_bound (z i) (hz i)
    apply Integrable.const_mul
    apply (f.integrable.norm.const_mul C).mono'
    · exact (Complex.continuous_conj.measurable.comp (areaBergmanKernel_measurable _ (hz i))).mul f.measurable |>.aestronglyMeasurable
    · exact ae_of_all _ (fun w=>by rw [norm_mul,Complex.norm_conj];exact mul_le_mul_of_nonneg_right (HB w) (norm_nonneg _))

theorem actual_finite_bergman_holder {ι:Type u} [Fintype ι] {d:ℕ} {p q:ℝ} [Fact (1≤p)]
    (hpq:p.HolderConjugate q) (f:BergmanSpace d p)
    (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1) (a:ι→ℂ):
    ‖∑ i,a i*f.val (z i)‖≤‖f‖*
      (∫ w,‖finiteBergmanPair z a w‖^q ∂bergmanMeasure d)^(1/q):=by
  let G:=finiteBergmanPair z a
  obtain ⟨C,hC,HB⟩:=finiteBergmanPair_bound z hz a
  have hG:=finiteBergmanPair_measurable z hz a
  have hGmem:MemLp (fun w=>‖G w‖) (ENNReal.ofReal q) (bergmanDiskMeasure d):=
    MemLp.of_bound hG.norm.aestronglyMeasurable C (ae_of_all _ (fun w=>by simpa using HB w))
  have hFmem := f.memLp.norm
  have hnorm:(∫ w,‖f.val w‖^p ∂bergmanDiskMeasure d)^(1/p)=‖f‖:=by
    rw [←eLpNorm_real_power _ _ f.measurable hpq.pos]
    rfl
  have hGpow: (fun w=>‖G w‖^q)=(polydisc d 1).indicator (fun w=>‖G w‖^q):=by
    funext w
    by_cases hw:w∈polydisc d 1
    · simp [hw]
    · have hzero:G w=0:=by unfold G finiteBergmanPair;simp [areaBergmanKernel,hw]
      simp [hzero,hw,Real.zero_rpow hpq.symm.pos.ne']
  rw [←finiteBergmanPair_exact f z hz a]
  calc
    _≤∫ w,‖G w*f.val w‖ ∂bergmanDiskMeasure d:=norm_integral_le_integral_norm _
    _=∫ w,‖f.val w‖*‖G w‖ ∂bergmanDiskMeasure d:=by simp [norm_mul,mul_comm]
    _≤(∫ w,‖f.val w‖^p ∂bergmanDiskMeasure d)^(1/p)*(∫ w,‖G w‖^q ∂bergmanDiskMeasure d)^(1/q):=
      integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all _ (fun _=>norm_nonneg _))
        (ae_of_all _ (fun _=>norm_nonneg _)) hFmem hGmem
    _=_:=by
      rw [hnorm]
      unfold bergmanDiskMeasure
      rw [←integral_indicator (polydisc_isOpen d 1).measurableSet,←hGpow]

theorem finiteBergmanPair_conj {ι:Type u} [Fintype ι] {d:ℕ} (p:ℝ) (z:ι→Fin d→ℂ)
    (c:ι→ℂ) (w:Fin d→ℂ):
    finiteBergmanPair z (fun i=>(starRingEnd ℂ) (c i)*(↑(bergmanWeight (z i)^(1/p)):ℂ)) w=
      (starRingEnd ℂ) (finiteBergmanSynthesis p z c w):=by
  rw [finiteBergmanPair,finiteBergmanSynthesis,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,map_mul,Complex.conj_ofReal]

theorem bergman_uniform_cost_synthesis_lower {ι:Type u} {d:ℕ} {p q:ℝ} [Fact (1≤p)]
    (hpq:p.HolderConjugate q) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (C:ℝ) (hC:0<C)
    (hcost:∀ b:TraceLp ι p,∃ f:BergmanSpace d p,(∀ i,b i=bergmanTraceCoordinate (z i) f) ∧ ‖f‖≤C*‖b‖)
    (J:Finset ι) (c:↥J→ℂ):
    C⁻¹*(∑ i:↥J,‖c i‖^q)^(1/q)≤
      (∫ w,‖finiteBergmanSynthesis p (fun i:↥J=>z i.val) c w‖^q ∂bergmanMeasure d)^(1/q):=by
  obtain ⟨hp,hq,hPQ,hInv⟩:=holder_exponents hpq
  let S:ℝ:=∑ i:↥J,‖c i‖^q
  have hS0:0≤S:=Finset.sum_nonneg (fun _ _=>Real.rpow_nonneg (norm_nonneg _) _)
  by_cases hS:S=0
  · rw [show (∑ i:↥J,‖c i‖^q)=0 from hS,Real.zero_rpow (by positivity),mul_zero]
    exact Real.rpow_nonneg (integral_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _)) _
  · have hSpos:0<S:=lt_of_le_of_ne hS0 (Ne.symm hS)
    let b:=finiteDualLp J hpq c
    obtain ⟨f,hf,hfNorm⟩:=hcost b
    have hfN:‖f‖≤C*S^(1/p):=hfNorm.trans_eq (by congr 1;exact finiteDualLp_norm J hpq c)
    let a:↥J→ℂ:=fun i=>(starRingEnd ℂ) (c i)*(↑(bergmanWeight (z i.val)^(1/p)):ℂ)
    have hpair:∑ i:↥J,a i*f.val (z i.val)=(↑S:ℂ):=by
      unfold a S
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc,←show bergmanTraceCoordinate (z i.val) f=(↑(bergmanWeight (z i.val)^(1/p)):ℂ)*f.val (z i.val) from rfl,
        ←hf i.val,finiteDualLp_apply,dualDatum_pair q hq]
    have Hbound:=actual_finite_bergman_holder hpq f (fun i:↥J=>z i.val) (fun i=>hz i.val) a
    rw [hpair,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hS0] at Hbound
    have Hbound':S≤C*S^(1/p)*(∫ w,‖finiteBergmanPair (fun i:↥J=>z i.val) a w‖^q ∂bergmanMeasure d)^(1/q):=
      Hbound.trans (mul_le_mul_of_nonneg_right hfN
        (Real.rpow_nonneg (integral_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _)) _))
    have he:S^(1/p)*S^(1/q)=S:=by rw [←Real.rpow_add hSpos,hInv,Real.rpow_one]
    have hfac:= (le_of_mul_le_mul_left (show S^(1/p)*S^(1/q)≤S^(1/p)*(C*(∫ w,‖finiteBergmanPair (fun i:↥J=>z i.val) a w‖^q ∂bergmanMeasure d)^(1/q)) by
      rw [he,←mul_assoc,mul_comm (S^(1/p)) C];exact Hbound') (Real.rpow_pos_of_pos hSpos _))
    rw [←div_eq_inv_mul]
    apply (div_le_iff₀ hC).mpr
    rw [mul_comm]
    convert hfac using 2
    congr 1
    apply integral_congr_ae
    filter_upwards with w
    unfold a
    rw [finiteBergmanPair_conj,Complex.norm_conj]

theorem bergman_signed_coeff_norm_power {ι:Type u} {d:ℕ} (q:ℝ) (hq:0<q) (z:ι→Fin d→ℂ)
    (hz:∀ i,z i∈polydisc d 1) (ε:SignFamily ι) (i:ι):
    ‖(↑(signValue ε i):ℂ)*(↑(bergmanWeight (z i)^(1/q)):ℂ)‖^q=bergmanWeight (z i):=by
  have hsign:‖(↑(signValue ε i):ℂ)‖=1:=by rw [Complex.norm_real,Real.norm_eq_abs];unfold signValue;split<;>norm_num
  rw [norm_mul,hsign,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (Real.rpow_nonneg (bergmanWeight_pos _ (hz i)).le _),←Real.rpow_mul (bergmanWeight_pos _ (hz i)).le,
    one_div_mul_cancel hq.ne',Real.rpow_one]

theorem bergman_signed_synthesis_from_dual {ι:Type u} [Fintype ι] {d:ℕ} {p q:ℝ}
    (hpq:p.HolderConjugate q) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1) (ε:SignFamily ι)
    (w:Fin d→ℂ):
    finiteBergmanSynthesis p z (fun i=>(↑(signValue ε i):ℂ)*(↑(bergmanWeight (z i)^(1/q)):ℂ)) w=
      signedSynthesis (fun i=>bergmanNormalizedKernel (z i) w) ε:=by
  obtain ⟨hp,hq,hPQ,hInv⟩:=holder_exponents hpq
  rw [finiteBergmanSynthesis,signedSynthesis]
  apply Finset.sum_congr rfl
  intro i _
  rw [areaBergmanNormalized]
  have H: (↑(bergmanWeight (z i)^(1/q)):ℂ)*(↑(bergmanWeight (z i)^(1/p)):ℂ)=(↑(bergmanWeight (z i)):ℂ):=by
    rw [←Complex.ofReal_mul,←Real.rpow_add (bergmanWeight_pos _ (hz i)),add_comm,hInv,Real.rpow_one]
  rw [mul_assoc (↑(signValue ε i):ℂ),H,mul_assoc]

theorem bergman_signed_lower_from_dual {ι:Type u} {d:ℕ} {p q:ℝ}
    (hpq:p.HolderConjugate q) (z:ι→Fin d→ℂ) (hz:∀ i,z i∈polydisc d 1)
    (C:ℝ) (hC:0<C)
    (hDual:∀ (J:Finset ι) (c:↥J→ℂ),
      C⁻¹*(∑ i:↥J,‖c i‖^q)^(1/q)≤
        (∫ w,‖finiteBergmanSynthesis p (fun i:↥J=>z i.val) c w‖^q ∂bergmanMeasure d)^(1/q))
    (J:Finset ι):
    C^(-q)*(∑ i:↥J,bergmanWeight (z i.val))≤signAverage
      (fun ε=>∫ w,‖signedSynthesis (fun i:↥J=>bergmanNormalizedKernel (z i.val) w) ε‖^q ∂bergmanMeasure d):=by
  have hq:0<q:=by linarith [(holder_exponents hpq).2.1]
  have hpoint:∀ ε:SignFamily ↥J,C^(-q)*(∑ i:↥J,bergmanWeight (z i.val))≤
      ∫ w,‖signedSynthesis (fun i:↥J=>bergmanNormalizedKernel (z i.val) w) ε‖^q ∂bergmanMeasure d:=by
    intro ε
    have H:=hDual J (fun i=>(↑(signValue ε i):ℂ)*(↑(bergmanWeight (z i.val)^(1/q)):ℂ))
    simp only [bergman_signed_coeff_norm_power q hq (fun i:↥J=>z i.val) (fun i=>hz i.val) ε,
      bergman_signed_synthesis_from_dual hpq (fun i:↥J=>z i.val) (fun i=>hz i.val) ε] at H
    have hA:0≤∑ i:↥J,bergmanWeight (z i.val):=Finset.sum_nonneg (fun i _=>(bergmanWeight_pos _ (hz i.val)).le)
    have H':=(Real.rpow_le_rpow (mul_nonneg (inv_nonneg.mpr hC.le) (Real.rpow_nonneg hA _)) H hq.le)
    rw [Real.mul_rpow (inv_nonneg.mpr hC.le) (Real.rpow_nonneg hA _),Real.inv_rpow hC.le,←Real.rpow_neg hC.le,
      ←Real.rpow_mul hA,one_div_mul_cancel hq.ne',Real.rpow_one,
      ←Real.rpow_mul (integral_nonneg (fun _=>Real.rpow_nonneg (norm_nonneg _) _)),one_div_mul_cancel hq.ne',Real.rpow_one] at H'
    exact H'
  exact signAverage_ge_const _ _ hpoint
end
end R466
