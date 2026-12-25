import R248.ActualCubeDissipationBudget

/-! Dimension-free true square integral and logarithmic middle-time loss.
The source norm is the actual normalized cube L2 energy. No global endpoint
conclusion is an input to these statements. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem cubeDiv_full_budget {n:ℕ}
    (q:Fin (n+1)→R245.HeatSpace (n+1)→ℝ) (hq:∀ i,Measurable (q i))
    {M:ℝ} (hM:0≤M) (hb:∀ i x,|q i x|≤M):
    ∫⁻ t in Ioc (0:ℝ) 1,∫⁻ x,cubeDivDensity t q x≤
      ((1/2:ℝ≥0∞)+intervalHardyConstant)*∑ i,cubeUniformEnergy (q i):=by
  let μ:Measure ℝ:=volume.restrict (Ioc 0 1)
  let G:=fun i j:Fin (n+1)=>fun t:ℝ=>∫⁻ x,cubeGradDensity t (q i) j x
  let K:=fun i:Fin (n+1)=>fun t:ℝ=>∫⁻ x,cubeCurvatureDensity t i (q i) x
  have hG:∀ i j:Fin (n+1),Measurable (G i j):=fun i j=>(cubeGradDensity_joint_measurable j (hq i)).lintegral_prod_right' (ν:=(volume:Measure (R245.HeatSpace (n+1))))
  have hκ0:Measurable (fun p:ℝ×ℝ=>posteriorCurvature p.1 p.2):=by
    have hM (k:ℕ):Measurable (fun p:ℝ×ℝ=>postMoment p.1 k p.2):=by
      have H:Measurable (fun z:(ℝ×ℝ)×ℝ=>z.2^k*rawGaussian z.1.1 z.1.2 z.2):=by unfold rawGaussian;fun_prop
      exact (H.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict intervalI)).measurable
    unfold posteriorCurvature postVariance postMean
    have h1:Measurable (fun p:ℝ×ℝ=>1/(2*p.1)):=by fun_prop
    have h2:Measurable (fun p:ℝ×ℝ=>4*p.1^2):=by fun_prop
    exact h1.sub ((((hM 2).div (hM 0)).sub (((hM 1).div (hM 0)).pow_const (2:ℕ))).div h2)
  have hK:∀ i:Fin (n+1),Measurable (K i):=by
    intro i
    have hκ:Measurable (fun p:ℝ×R245.HeatSpace (n+1)=>posteriorCurvature p.1 (p.2 i)):=
      hκ0.comp (show Measurable (fun p:ℝ×R245.HeatSpace (n+1)=>(p.1,p.2 i)) from measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
    have H:Measurable (fun p:ℝ×R245.HeatSpace (n+1)=>cubeCurvatureDensity p.1 i (q i) p.2):=
      (((cubeDensity_joint_measurable _).mul hκ).mul ((cubePosterior_joint_measurable (hq i)).pow_const (2:ℕ))).ennreal_ofReal
    exact H.lintegral_prod_right' (ν:=(volume:Measure (R245.HeatSpace (n+1))))
  calc
    _≤∫⁻ t,((∑ i,∑ j,G i j t)+∑ i,K i t) ∂μ:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact cubeDivergence_weighted_lintegral_le ht.1 q hq hM hb
    _=(∑ i,∑ j,∫⁻ t,G i j t ∂μ)+(∑ i,∫⁻ t,K i t ∂μ):=by
      rw [lintegral_add_right _ (Finset.measurable_sum _ (fun i _=>hK i))]
      · congr 1
        · rw [lintegral_finset_sum _ (fun i _=>Finset.measurable_sum _ (fun j _=>hG i j))]
          apply Finset.sum_congr rfl
          intro i _
          exact lintegral_finset_sum _ (fun j _=>hG i j)
        · exact lintegral_finset_sum _ (fun i _=>hK i)
    _≤(∑ i,(1/2:ℝ≥0∞)*cubeUniformEnergy (q i))+(∑ i,intervalHardyConstant*cubeUniformEnergy (q i)):=by
      exact add_le_add (Finset.sum_le_sum fun i _=>cubeGrad_full_budget (hq i) hM (hb i))
        (Finset.sum_le_sum fun i _=>cubeCurvature_budget i (hq i) hM (hb i))
    _=_:=by rw [←Finset.mul_sum,←Finset.mul_sum,add_mul]

theorem lintegral_Cauchy {α:Type*} [MeasurableSpace α] (μ:Measure α)
    {f g:α→ℝ≥0∞} (hf:AEMeasurable f μ) (hg:AEMeasurable g μ):
    ∫⁻ x,f x*g x ∂μ≤
      (∫⁻ x,(f x)^2 ∂μ)^((1:ℝ)/2)*(∫⁻ x,(g x)^2 ∂μ)^((1:ℝ)/2):=by
  simpa only [Pi.mul_apply,ENNReal.rpow_two] using ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg

theorem cubeDivergence_heat_measurable {d:ℕ} (q:Fin d→R245.HeatSpace d→ℝ) (hq:∀ i,Measurable (q i)):
    Measurable (fun p:ℝ×R245.HeatSpace d=>cubeDivergence p.1 q p.2):=by
  unfold cubeDivergence
  apply Finset.measurable_sum
  intro i _
  have H:Measurable (fun z:(ℝ×R245.HeatSpace d)×R245.HeatSpace d=>R245.heatDK z.1.1 i z.1.2 z.2):=by
    unfold R245.heatDK R245.heatKernel R245.heat1;fun_prop
  exact (H.mul ((cubeInput_measurable (hq i)).comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem cubeDivDensity_joint_measurable {d:ℕ} (q:Fin d→R245.HeatSpace d→ℝ) (hq:∀ i,Measurable (q i)):
    Measurable (fun p:ℝ×R245.HeatSpace d=>cubeDivDensity p.1 q p.2):=
  (((cubeDivergence_heat_measurable q hq).pow_const (2:ℕ)).div (cubeDensity_joint_measurable d)).ennreal_ofReal

theorem cubeDivergence_L1_Cauchy {n:ℕ} {t:ℝ} (ht:0<t)
    (q:Fin (n+1)→R245.HeatSpace (n+1)→ℝ) (hq:∀ i,Measurable (q i)):
    (∫⁻ x,ENNReal.ofReal |cubeDivergence t q x|)≤
      (∫⁻ x,cubeDivDensity t q x)^((1:ℝ)/2):=by
  let f:=fun x:R245.HeatSpace (n+1)=>ENNReal.ofReal (Real.sqrt (cubeDensity t x))
  let g:=fun x:R245.HeatSpace (n+1)=>ENNReal.ofReal (|cubeDivergence t q x|/Real.sqrt (cubeDensity t x))
  let E:R245.HeatSpace (n+1)→ℝ×R245.HeatSpace (n+1):=fun x=>(t,x)
  have hE:Measurable E:=measurable_const.prodMk measurable_id
  have hD:Measurable (cubeDivergence t q):=by simpa only [E,Function.comp_def] using (cubeDivergence_heat_measurable q hq).comp hE
  have hfm:Measurable f:=(Real.continuous_sqrt.measurable.comp (cubeDensity_fixed_measurable t)).ennreal_ofReal
  have hgm:Measurable g:=((continuous_abs.measurable.comp hD).div (Real.continuous_sqrt.measurable.comp (cubeDensity_fixed_measurable t))).ennreal_ofReal
  have hfg:∀ x:R245.HeatSpace (n+1),f x*g x=ENNReal.ofReal |cubeDivergence t q x|:=by
    intro x
    unfold f g
    rw [←ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    congr 1
    have H:0<Real.sqrt (cubeDensity t x):=Real.sqrt_pos.2 (cubeDensity_pos ht x)
    field_simp [H.ne']
  have hF:∀ x:R245.HeatSpace (n+1),f x^2=ENNReal.ofReal (cubeDensity t x):=fun x=>by
    unfold f
    rw [←ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (cubeDensity_pos ht x).le]
  have hG:∀ x:R245.HeatSpace (n+1),g x^2=cubeDivDensity t q x:=fun x=>by
    unfold g cubeDivDensity
    rw [←ENNReal.ofReal_pow (by positivity : 0≤ |cubeDivergence t q x|/Real.sqrt (cubeDensity t x)),div_pow,sq_abs,Real.sq_sqrt (cubeDensity_pos ht x).le]
  have H:=lintegral_Cauchy volume hfm.aemeasurable hgm.aemeasurable
  simp_rw [hfg,hF,hG,←ofReal_integral_eq_lintegral_ofReal (cubeDensity_integrable ht)
    (Eventually.of_forall fun x=> (cubeDensity_pos ht x).le),cubeDensity_mass ht,ENNReal.ofReal_one,ENNReal.one_rpow,one_mul] at H
  exact H

theorem cubeDivergence_middle_budget {n:ℕ} {a:ℝ} (ha:0<a) (ha1:a≤1)
    (q:Fin (n+1)→R245.HeatSpace (n+1)→ℝ) (hq:∀ i,Measurable (q i))
    {M:ℝ} (hM:0≤M) (hb:∀ i x,|q i x|≤M):
    ∫⁻ t in Ioc a 1,ENNReal.ofReal ((Real.sqrt t)⁻¹)*(∫⁻ x,ENNReal.ofReal |cubeDivergence t q x|)≤
      (ENNReal.ofReal (Real.log (1/a)))^((1:ℝ)/2)*
        (((1/2:ℝ≥0∞)+intervalHardyConstant)*∑ i,cubeUniformEnergy (q i))^((1:ℝ)/2):=by
  let μ:Measure ℝ:=volume.restrict (Ioc a 1)
  let f:=fun t:ℝ=>ENNReal.ofReal ((Real.sqrt t)⁻¹)
  let g:=fun t:ℝ=>(∫⁻ x,cubeDivDensity t q x)^((1:ℝ)/2)
  have hfm:Measurable f:=Real.continuous_sqrt.measurable.inv.ennreal_ofReal
  have hgm:Measurable g:=((cubeDivDensity_joint_measurable q hq).lintegral_prod_right' (ν:=(volume:Measure (R245.HeatSpace (n+1))))).pow_const _
  have hF:(∫⁻ t,f t^2 ∂μ)=ENNReal.ofReal (Real.log (1/a)):=by
    have hI:IntervalIntegrable (fun t:ℝ=>t⁻¹) volume a 1:=
      (continuousOn_inv₀.mono (show Set.uIcc a 1⊆{t:ℝ|t≠0} from fun t ht=>by
        rw [Set.uIcc_of_le ha1] at ht;exact (ha.trans_le ht.1).ne')).intervalIntegrable
    have he:(∫⁻ t,f t^2 ∂μ)=∫⁻ t,ENNReal.ofReal t⁻¹ ∂μ:=by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      unfold f
      rw [←ENNReal.ofReal_pow (by positivity),inv_pow,Real.sq_sqrt (ha.trans ht.1).le]
    rw [he,←ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha1).mp hI)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht;exact inv_nonneg.mpr (ha.trans ht.1).le),
      ←intervalIntegral.integral_of_le ha1,integral_inv_of_pos ha zero_lt_one]
  have hG:∀ t:ℝ,g t^2=∫⁻ x,cubeDivDensity t q x:=by
    intro t
    unfold g
    rw [←ENNReal.rpow_natCast,←ENNReal.rpow_mul]
    norm_num
  calc
    _≤∫⁻ t,f t*g t ∂μ:=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact mul_le_mul_left' (cubeDivergence_L1_Cauchy (ha.trans ht.1) q hq) _
    _≤_:=by
      have H:=lintegral_Cauchy μ hfm.aemeasurable hgm.aemeasurable
      simp_rw [hF,hG] at H
      refine H.trans (mul_le_mul_left' (ENNReal.rpow_le_rpow ?_ (by norm_num)) _)
      exact (lintegral_mono_set (show Ioc a 1⊆Ioc 0 1 from fun t ht=>⟨ha.trans ht.1,ht.2⟩)).trans
        (cubeDiv_full_budget q hq hM hb)

end
end R248.Actual
