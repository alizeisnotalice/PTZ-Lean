import R248.ActualCubeFiber

/-! True product-measure conditional Jensen receiver for the cube
posterior. It integrates away the transverse receiver using the actual
Gaussian mass, then applies the established one-dimensional curvature
budget to each actual source fiber. -/
namespace R248.Actual
open MeasureTheory Set Filter Real
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1600000

theorem transverse_heat_mass {d:ℕ} {t:ℝ} (ht:0<t) (y:R245.HeatSpace d):
    ∫⁻ x:R245.HeatSpace d,ENNReal.ofReal (R245.heatKernel d t x y)=1:=by
  calc
    _=∫⁻ x:R245.HeatSpace d,ENNReal.ofReal (R245.heatKernel d t y x):=lintegral_congr (fun x=>congrArg ENNReal.ofReal (R245.heatKernel_symm t x y))
    _=1:=by rw [←ofReal_integral_eq_lintegral_ofReal (R245.heatKernel_integrable t y ht)
    (Eventually.of_forall fun x=>R245.heatKernel_nonneg t y x),R245.heatKernel_mass t y ht,ENNReal.ofReal_one]

theorem cubeDensity_mul_law {d:ℕ} {t:ℝ} (ht:0<t) (x y:R245.HeatSpace d):
    cubeDensity t x*cubeLaw t x y=R245.heatKernel d t x y*cubeUniform y:=by
  unfold cubeLaw
  field_simp [(cubeDensity_pos ht x).ne']

theorem cubeFiber_Jensen_integral {n:ℕ} (i:Fin (n+1)) {t:ℝ} (ht:0<t) (s:ℝ)
    {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ y,|q y|≤M):
    ∫⁻ x:R245.HeatSpace n,ENNReal.ofReal (cubeDensity t x*(cubePosterior t q ((splitCoord i).symm (s,x)))^2)≤
      ∫⁻ v:R245.HeatSpace n,ENNReal.ofReal (cubeUniform v*(fiberMean i t s q v)^2):=by
  let m:=fiberMean i t s q
  let G:R245.HeatSpace n→R245.HeatSpace n→ℝ≥0∞:=fun x v=>
    ENNReal.ofReal (R245.heatKernel n t x v)*(ENNReal.ofReal (cubeUniform v)*ENNReal.ofReal (m v^2))
  have hm:=fiberMean_measurable i ht s hq
  have hmb:=fiberMean_abs_le i ht s hq hM hb
  have hG:Measurable (Function.uncurry G):=by
    unfold G Function.uncurry
    apply Measurable.mul
    · exact ((R245.heatKernel_measurable.comp (measurable_const.prodMk measurable_id))).ennreal_ofReal
    · exact (((cubeUniform_measurable n).comp measurable_snd).ennreal_ofReal).mul
        (((hm.comp measurable_snd).pow_const (2:ℕ)).ennreal_ofReal)
  calc
    _≤∫⁻ x:R245.HeatSpace n,∫⁻ v:R245.HeatSpace n,G x v:=by
      apply lintegral_mono
      intro x
      have H:=cubePosterior_fiber_Jensen i ht s x hq hM hb
      apply (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left H (cubeDensity_pos ht x).le)).trans
      have hI:Integrable (fun v=>cubeLaw t x v*m v^2):=
        cubePosterior_integrable_source ht x (hm.pow_const (2:ℕ)) (sq_nonneg M) (fun v=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hmb v) 2)
      have hF:Integrable (fun v=>R245.heatKernel n t x v*cubeUniform v*m v^2):=by
        apply (hI.const_mul (cubeDensity t x)).congr
        exact Eventually.of_forall fun v=>by dsimp only;rw [←cubeDensity_mul_law ht x v];ring
      have he:cubeDensity t x*(∫ v,cubeLaw t x v*m v^2)=∫ v,R245.heatKernel n t x v*cubeUniform v*m v^2:=by
        rw [←integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall fun v=>by dsimp only;rw [←cubeDensity_mul_law ht x v];ring
      change ENNReal.ofReal (cubeDensity t x*(∫ v,cubeLaw t x v*m v^2))≤_
      rw [he,ofReal_integral_eq_lintegral_ofReal hF
        (Eventually.of_forall fun v=>mul_nonneg (mul_nonneg (R245.heatKernel_nonneg t x v) (cubeUniform_nonneg _)) (sq_nonneg _))]
      apply le_of_eq
      apply lintegral_congr
      intro v
      unfold G
      rw [ENNReal.ofReal_mul (mul_nonneg (R245.heatKernel_nonneg t x v) (cubeUniform_nonneg _)),
        ENNReal.ofReal_mul (R245.heatKernel_nonneg t x v),mul_assoc]
    _=∫⁻ v:R245.HeatSpace n,∫⁻ x:R245.HeatSpace n,G x v:=lintegral_lintegral_swap hG.aemeasurable
    _=_:=by
      apply lintegral_congr
      intro v
      unfold G
      let E:R245.HeatSpace n→ℝ×(R245.HeatSpace n×R245.HeatSpace n):=fun x=>(t,(x,v))
      have hE:Measurable E:=measurable_const.prodMk (measurable_id.prodMk measurable_const)
      have hK:Measurable (fun x:R245.HeatSpace n=>ENNReal.ofReal (R245.heatKernel n t x v)):=by
        simpa only [E,Function.comp_def] using (R245.heatKernel_measurable.comp hE).ennreal_ofReal
      rw [lintegral_mul_const _ hK,
        transverse_heat_mass ht,one_mul,←ENNReal.ofReal_mul (cubeUniform_nonneg _)]

def cubeCurvatureDensity {d:ℕ} (t:ℝ) (i:Fin d) (q:R245.HeatSpace d→ℝ) (x:R245.HeatSpace d):ℝ≥0∞:=
  ENNReal.ofReal (cubeDensity t x*posteriorCurvature t (x i)*(cubePosterior t q x)^2)

theorem cubeCurvature_factor {n:ℕ} (i:Fin (n+1)) {t:ℝ} (ht:0<t) (s:ℝ) (x:R245.HeatSpace n) (q:R245.HeatSpace (n+1)→ℝ):
    cubeCurvatureDensity t i q ((splitCoord i).symm (s,x))=
      ENNReal.ofReal (intervalDensity t s*posteriorCurvature t s)*
      ENNReal.ofReal (cubeDensity t x*(cubePosterior t q ((splitCoord i).symm (s,x)))^2):=by
  unfold cubeCurvatureDensity
  rw [cubeDensity_split,splitCoord_symm_same,←ENNReal.ofReal_mul
    (mul_nonneg (intervalDensity_pos ht s).le (posteriorCurvature_nonneg ht s))]
  congr 1;ring

theorem intervalCurvature_positive_time_measurable:
    Measurable (fun p:ℝ×ℝ=>if 0<p.1 then posteriorCurvature p.1 p.2 else 0):=by
  have hM (k:ℕ):Measurable (fun p:ℝ×ℝ=>postMoment p.1 k p.2):=by
    have H:Measurable (fun z:(ℝ×ℝ)×ℝ=>z.2^k*rawGaussian z.1.1 z.1.2 z.2):=by
      unfold rawGaussian;fun_prop
    exact (H.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict intervalI)).measurable
  unfold posteriorCurvature postVariance postMean
  apply Measurable.ite (measurableSet_lt measurable_const measurable_fst)
  · have h1:Measurable (fun p:ℝ×ℝ=>1/(2*p.1)):=by fun_prop
    have h2:Measurable (fun p:ℝ×ℝ=>4*p.1^2):=by fun_prop
    exact h1.sub ((((hM 2).div (hM 0)).sub (((hM 1).div (hM 0)).pow_const (2:ℕ))).div h2)
  · exact measurable_const

theorem normalizedCurvatureDensity_measurable {n:ℕ} (i:Fin (n+1))
    {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q):
    Measurable (fun p:ℝ×ℝ×R245.HeatSpace n=>
      if 0<p.1 then ENNReal.ofReal (intervalDensity p.1 p.2.1*posteriorCurvature p.1 p.2.1*(fiberMean i p.1 p.2.1 q p.2.2)^2) else 0):=by
  let E:ℝ×ℝ×R245.HeatSpace n→ℝ×ℝ:=fun p=>(p.1,p.2.1)
  have hE:Measurable E:=measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hD:Measurable (fun z:ℝ×ℝ=>intervalDensity z.1 z.2):=by
    have H:(fun z:ℝ×ℝ=>intervalDensity z.1 z.2)=fun z=>intervalW z.1 z.2/2:=funext fun z=>by rw [intervalW_eq_density];ring
    rw [H];exact intervalW_joint_measurable.div_const _
  have H:=(((hD.comp hE).mul (intervalCurvature_positive_time_measurable.comp hE)).mul
    ((fiberMean_positive_time_measurable i hq).pow_const (2:ℕ))).ennreal_ofReal
  convert H using 1
  funext p
  dsimp [E,Function.comp_def]
  by_cases ht:0<p.1 <;> simp [ht]

theorem cubeCurvature_fixedTime_le {n:ℕ} (i:Fin (n+1)) {t:ℝ} (ht:0<t)
    {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ y,|q y|≤M):
    ∫⁻ x:R245.HeatSpace (n+1),cubeCurvatureDensity t i q x≤
      ∫⁻ s:ℝ,∫⁻ v:R245.HeatSpace n,ENNReal.ofReal (cubeUniform v)*
        ENNReal.ofReal (intervalDensity t s*posteriorCurvature t s*(fiberMean i t s q v)^2):=by
  let E:=splitCoord i
  have hE:MeasurePreserving E.symm ((volume:Measure ℝ).prod (volume:Measure (R245.HeatSpace n))) volume:=
    (splitCoord_preserving i).symm
  rw [←hE.lintegral_comp_emb E.symm.measurableEmbedding (cubeCurvatureDensity t i q)]
  have hM':Measurable (fun p:ℝ×R245.HeatSpace n=>cubeCurvatureDensity t i q (E.symm p)):=by
    let F:R245.HeatSpace (n+1)→ℝ×R245.HeatSpace (n+1):=fun x=>(t,x)
    have hF:Measurable F:=measurable_const.prodMk measurable_id
    have hκ:Measurable (fun x:R245.HeatSpace (n+1)=>posteriorCurvature t (x i)):=by
      have H:=intervalCurvature_positive_time_measurable.comp
        (show Measurable (fun x:R245.HeatSpace (n+1)=>(t,x i)) from measurable_const.prodMk (measurable_pi_apply i))
      simpa [Function.comp_def,ht] using H
    have hK:Measurable (cubeDensity t : R245.HeatSpace (n+1)→ℝ):=by
      simpa only [F,Function.comp_def] using (cubeDensity_joint_measurable (n+1)).comp hF
    have hm:Measurable (cubePosterior t q):=by simpa only [F,Function.comp_def] using (cubePosterior_joint_measurable hq).comp hF
    have hC:Measurable (cubeCurvatureDensity t i q):=((hK.mul hκ).mul (hm.pow_const (2:ℕ))).ennreal_ofReal
    exact hC.comp E.symm.measurable
  rw [lintegral_prod _ hM'.aemeasurable]
  apply lintegral_mono
  intro s
  simp_rw [show ∀ x:R245.HeatSpace n,cubeCurvatureDensity t i q (E.symm (s,x))=_
    from fun x=>cubeCurvature_factor i ht s x q]
  -- Factor the nonnegative pinned weight.
  have hm:Measurable (fun x:R245.HeatSpace n=>ENNReal.ofReal (cubeDensity t x*(cubePosterior t q (E.symm (s,x)))^2)):=by
    let A:R245.HeatSpace n→ℝ×R245.HeatSpace (n+1):=fun x=>(t,E.symm (s,x))
    have hA:Measurable A:=measurable_const.prodMk (E.symm.measurable.comp (measurable_const.prodMk measurable_id))
    have hP:Measurable (fun x=>cubePosterior t q (E.symm (s,x))):=by
      simpa only [Function.comp_def,A] using (cubePosterior_joint_measurable hq).comp hA
    have hD:Measurable (cubeDensity t : R245.HeatSpace n→ℝ):=by
      simpa only [Function.comp_def] using (cubeDensity_joint_measurable n).comp
        (show Measurable (fun x:R245.HeatSpace n=>(t,x)) from measurable_const.prodMk measurable_id)
    exact (hD.mul (hP.pow_const (2:ℕ))).ennreal_ofReal
  rw [lintegral_const_mul _ hm]
  have H:=cubeFiber_Jensen_integral i ht s hq hM hb
  apply (mul_le_mul_left' H _).trans
  have hm2:Measurable (fun v=>ENNReal.ofReal (cubeUniform v*(fiberMean i t s q v)^2)):=
    ((cubeUniform_measurable n).mul ((fiberMean_measurable i ht s hq).pow_const (2:ℕ))).ennreal_ofReal
  rw [←lintegral_const_mul _ hm2]
  apply le_of_eq
  apply lintegral_congr
  intro v
  rw [ENNReal.ofReal_mul (cubeUniform_nonneg _),ENNReal.ofReal_mul
    (mul_nonneg (intervalDensity_pos ht s).le (posteriorCurvature_nonneg ht s))]
  ring

end
end R248.Actual
