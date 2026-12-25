import R248.ActualCubePoincare
import R248.ActualGaussianBessel
import R248.ActualFiniteProbabilityCS
import R248.ActualCubeMiddle

/-! The large-time vector L1 cancellation receiver for mean-zero cube
atoms. Tested against the actual normalized vector direction, then true
Poincare plus Gaussian score Bessel (no d-dependent scalar summation). -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 2000000

def vectorMagnitude {α:Type*} {k:ℕ} (f:Fin k→α→ℝ) (x:α):ℝ:=
    Real.sqrt (∑ i,(f i x)^2)

def vectorDirection {α:Type*} {k:ℕ} (f:Fin k→α→ℝ) (i:Fin k) (x:α):ℝ:=
    f i x/vectorMagnitude f x

theorem vectorMagnitude_measurable {α:Type*} [MeasurableSpace α] {k:ℕ}
    (f:Fin k→α→ℝ) (hf:∀ i,Measurable (f i)):Measurable (vectorMagnitude f):=
  Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ (fun i _=>(hf i).pow_const (2:ℕ)))

theorem vectorDirection_measurable {α:Type*} [MeasurableSpace α] {k:ℕ}
    (f:Fin k→α→ℝ) (hf:∀ i,Measurable (f i)) (i:Fin k):Measurable (vectorDirection f i):=
  (hf i).div (vectorMagnitude_measurable f hf)

theorem vectorMagnitude_nonneg {α:Type*} {k:ℕ} (f:Fin k→α→ℝ) (x:α):0≤vectorMagnitude f x:=Real.sqrt_nonneg _

theorem vectorMagnitude_sq {α:Type*} {k:ℕ} (f:Fin k→α→ℝ) (x:α):
    (vectorMagnitude f x)^2=∑ i,(f i x)^2:=Real.sq_sqrt (Finset.sum_nonneg fun i _=>sq_nonneg _)

theorem vectorDirection_energy {α:Type*} {k:ℕ} (f:Fin k→α→ℝ) (x:α):
    ∑ i:Fin k,(vectorDirection f i x)^2≤1:=by
  by_cases h:vectorMagnitude f x=0
  · simp [vectorDirection,h]
  · unfold vectorDirection
    simp_rw [div_pow]
    rw [←Finset.sum_div,←vectorMagnitude_sq f x,div_self (pow_ne_zero _ h)]
    
theorem vectorDirection_abs_le {α:Type*} {k:ℕ} (f:Fin k→α→ℝ) (i:Fin k) (x:α):|vectorDirection f i x|≤1:=by
  have H:vectorDirection f i x^2≤1:=
    (Finset.single_le_sum (fun j _=>sq_nonneg (vectorDirection f j x)) (Finset.mem_univ i)).trans (vectorDirection_energy f x)
  nlinarith [sq_abs (vectorDirection f i x),abs_nonneg (vectorDirection f i x)]

theorem vectorDirection_pair {α:Type*} {k:ℕ} (f:Fin k→α→ℝ) (x:α):
    ∑ i:Fin k,vectorDirection f i x*f i x=vectorMagnitude f x:=by
  by_cases h:vectorMagnitude f x=0
  · simp [vectorDirection,h]
  · unfold vectorDirection
    have H:∀ i:Fin k,f i x/vectorMagnitude f x*f i x=(f i x)^2/vectorMagnitude f x:=fun i=>by ring
    simp_rw [H]
    rw [←Finset.sum_div,←vectorMagnitude_sq f x,pow_two,mul_div_cancel_right₀ _ h]

theorem vectorMagnitude_le_sum {α:Type*} {k:ℕ} (f:Fin k→α→ℝ) (x:α):
    vectorMagnitude f x≤∑ i:Fin k,|f i x|:=by
  have H:∑ i:Fin k,(|f i x|)^2≤(∑ i:Fin k,|f i x|)^2:=by
    rw [pow_two,Finset.sum_mul_sum]
    apply Finset.sum_le_sum
    intro i _
    simpa only [pow_two] using (Finset.single_le_sum (f:=fun j:Fin k=>|f i x| * |f j x|) (fun j _=>mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i))
  apply le_of_sq_le_sq _ (Finset.sum_nonneg fun i _=>abs_nonneg _)
  simpa only [vectorMagnitude_sq,sq_abs] using H

theorem real_heat_measurable {d:ℕ} (t:ℝ) {g:R245.HeatSpace d→ℝ} (hg:Measurable g):
    Measurable (R245.heatR t g):=by
  by_cases ht:t=0
  · subst t
    have H:R245.heatR 0 g=g:=funext fun x=>by simp [R245.heatR]
    rw [H];exact hg
  · have hm:Measurable (fun p:R245.HeatSpace d×R245.HeatSpace d=>R245.heatKernel d t p.1 p.2):=by
      unfold R245.heatKernel R245.heat1;fun_prop
    have H:R245.heatR t g=fun x=>∫ y,R245.heatKernel d t x y*g y:=funext fun x=>by simp [R245.heatR,ht]
    rw [H]
    exact (hm.mul (hg.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem real_heat_DK_measurable {d:ℕ} (t:ℝ) (i:Fin d) {g:R245.HeatSpace d→ℝ} (hg:Measurable g):
    Measurable (R245.heatR_DK t g i):=
  (((R245.heatDK_measurable i).comp (show Measurable (fun p:R245.HeatSpace d×R245.HeatSpace d=>(t,p)) from measurable_const.prodMk measurable_id)).mul
    (hg.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem cubeInput_integrable {d:ℕ} {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ y,|q y|≤M):
    Integrable (cubeInput q):=by
  apply ((cubeUniform_integrable d).const_mul M).mono' (cubeInput_measurable hq).aestronglyMeasurable
  exact Eventually.of_forall fun y=>by
    unfold cubeInput
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (cubeUniform_nonneg _),mul_comm M]
    exact mul_le_mul_of_nonneg_left (hb y) (cubeUniform_nonneg _)

theorem cubeNumerator_integrable {d:ℕ} {t:ℝ} (ht:0<t)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ y,|q y|≤M):
    Integrable (R245.heatR t (cubeInput q)):=by
  rw [cubeNumerator_heat ht]
  exact (cubePosterior_growth ht hq hM hb).integrable (by decide) ht

theorem cubeHeat_vectorMagnitude_integrable {d k:ℕ} {t:ℝ} (ht:0<t)
    (q:Fin k→R245.HeatSpace d→ℝ) (hq:∀ i,Measurable (q i)) {M:ℝ} (hM:0≤M) (hb:∀ i y,|q i y|≤M):
    Integrable (vectorMagnitude (fun i=>R245.heatR t (cubeInput (q i)))):=by
  let b:=fun i=>R245.heatR t (cubeInput (q i))
  have hm:=vectorMagnitude_measurable b (fun i=>cubeInput_heat_measurable (hq i) t)
  have hI:∀ i:Fin k,Integrable (fun x=>|b i x|):=fun i=>(cubeNumerator_integrable ht (hq i) hM (hb i)).abs
  apply (integrable_finset_sum _ (fun i _=>hI i)).mono' hm.aestronglyMeasurable
  exact Eventually.of_forall fun x=>by rw [Real.norm_of_nonneg (vectorMagnitude_nonneg _ _)];exact vectorMagnitude_le_sum b x

theorem actual_cube_heat_vector_L1 {d k:ℕ} {t:ℝ} (ht:0<t)
    (q:Fin k→R245.HeatSpace d→ℝ) (hq:∀ i,Measurable (q i)) {M:ℝ} (hM:0≤M) (hb:∀ i y,|q i y|≤M)
    (hzero:∀ i:Fin k,∫ y,q i y ∂cubeProb d=0):
    ∫ x,vectorMagnitude (fun i=>R245.heatR t (cubeInput (q i))) x≤
      Real.sqrt (∑ i:Fin k,∫ y,(q i y)^2 ∂cubeProb d)*Real.sqrt (2/t):=by
  let b:=fun i:Fin k=>R245.heatR t (cubeInput (q i))
  let g:=vectorDirection b
  let G:=fun i:Fin k=>R245.heatR t (g i)
  let G1:=fun i:Fin k=>R245.heatR_DK t (g i)
  let m:=fun i:Fin k=>∫ y,G i y ∂cubeProb d
  let H:=fun i y=>G i y-m i
  have hbm:∀ i:Fin k,Measurable (b i):=fun i=>cubeInput_heat_measurable (hq i) t
  have hgm:∀ i:Fin k,Measurable (g i):=vectorDirection_measurable b hbm
  have hgb:∀ i x,|g i x|≤1:=vectorDirection_abs_le b
  have hGm:∀ i:Fin k,Measurable (G i):=fun i=>real_heat_measurable t (hgm i)
  have hGb:∀ i x,|G i x|≤1:=fun i x=>R245.heatR_bounded t ht (hgm i) 1 zero_le_one (hgb i) x
  have hG1m:∀ i j,Measurable (G1 i j):=fun i j=>real_heat_DK_measurable t j (hgm i)
  have hG1b:∀ i j x,|G1 i j x|≤Real.sqrt (1/(2*t)):=by
    intro i j x
    have H: (G1 i j x)^2≤1/(2*t):=
      (Finset.single_le_sum (fun l _=>sq_nonneg (G1 i l x)) (Finset.mem_univ j)).trans (by
        simpa only [G1,one_pow] using actual_heat_score_bessel_bound ht x (hgm i) zero_le_one (hgb i))
    apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
    rwa [sq_abs]
  have hGder:∀ i j,CoordDeriv j (G i) (G1 i j):=fun i j x=>R245.heatR_coord_kernel_deriv t ht (hgm i) 1 zero_le_one (hgb i) x j
  have hP:∀ i:Fin k,realVariance (cubeProb d) (G i)≤4*∑ j,∫ x,(G1 i j x)^2 ∂cubeProb d:=fun i=>
    cube_poincare d (G i) (G1 i) (hGm i) (hG1m i) 1 _ zero_le_one (Real.sqrt_nonneg _) (hGb i) (hG1b i) (hGder i)
  have hMm:∀ i,|m i|≤1:=fun i=>bounded_prob_mean_abs_le (hGm i) zero_le_one (hGb i)
  have hHm:∀ i:Fin k,Measurable (H i):=fun i=>(hGm i).sub_const _
  have hHb:∀ i x,|H i x|≤2:=fun i x=>(abs_sub _ _).trans (by linarith [hGb i x,hMm i])
  have hH2:∀ i:Fin k,(∫ y,(H i y)^2 ∂cubeProb d)=realVariance (cubeProb d) (G i):=fun i=>(realVariance_centered (hGm i) zero_le_one (hGb i)).symm
  have hE:∑ i:Fin k,∫ y,(H i y)^2 ∂cubeProb d≤2/t:=by
    simp_rw [hH2]
    have hI:∀ i j,Integrable (fun x=>(G1 i j x)^2) (cubeProb d):=fun i j=>
      bounded_prob_integrable ((hG1m i j).pow_const (2:ℕ)) (sq_nonneg _)
        (fun x=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hG1b i j x) 2)
    calc
      _≤∑ i:Fin k,4*∑ j,∫ y,(G1 i j y)^2 ∂cubeProb d:=Finset.sum_le_sum fun i _=>hP i
      _=4*(∫ y,∑ i:Fin k,∑ j:Fin d,(G1 i j y)^2 ∂cubeProb d):=by
        rw [←Finset.mul_sum,integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hI i j))]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        exact (integral_finset_sum _ (fun j _=>hI i j)).symm
      _≤4*(∫ _y:R245.HeatSpace d,1/(2*t) ∂cubeProb d):=by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply integral_mono (integrable_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hI i j))) (integrable_const _)
        intro y
        have H:=actual_heat_score_vector_bessel ht y g hgm zero_le_one (fun x=>by simpa only [one_pow] using vectorDirection_energy b x)
        simpa only [G1,one_pow] using H
      _=_:=by simp;ring
  have hI (i:Fin k):Integrable (fun x=>g i x*b i x):=by
    apply (cubeNumerator_integrable ht (hq i) hM (hb i)).norm.mono' ((hgm i).mul (hbm i)).aestronglyMeasurable
    exact Eventually.of_forall fun x=>by rw [norm_mul,Real.norm_eq_abs (g i x)];exact mul_le_of_le_one_left (norm_nonneg _) (hgb i x)
  have hPair:(∫ x,vectorMagnitude b x)=∑ i:Fin k,∫ y,q i y*H i y ∂cubeProb d:=by
    simp_rw [←vectorDirection_pair b]
    rw [integral_finset_sum _ (fun i _=>hI i)]
    apply Finset.sum_congr rfl
    intro i _
    change (∫ x,g i x*R245.heatR t (cubeInput (q i)) x)=(∫ y,q i y*H i y ∂cubeProb d)
    rw [real_heat_reversible_pair ht (cubeInput_integrable (hq i) hM (hb i)) (cubeInput_measurable (hq i)) (hgm i) zero_le_one (hgb i)]
    have hE:(∫ y,cubeInput (q i) y*R245.heatR t (g i) y)=∫ y,q i y*G i y ∂cubeProb d:=by
      rw [cubeProb_integral_eq]
      apply integral_congr_ae
      exact Eventually.of_forall fun y=>by dsimp [cubeInput,G];ring
    rw [hE]
    have hQ:=bounded_prob_integrable (μ:=cubeProb d) ((hq i).mul (hGm i)) (mul_nonneg hM zero_le_one)
      (fun x=>by rw [abs_mul];exact mul_le_mul (hb i x) (hGb i x) (abs_nonneg _) hM)
    have hqi:=bounded_prob_integrable (μ:=cubeProb d) (hq i) hM (hb i)
    unfold H
    simp_rw [mul_sub]
    rw [integral_sub hQ (hqi.mul_const _),integral_mul_const,hzero i,zero_mul,sub_zero]
  rw [hPair]
  apply (le_abs_self _).trans
  refine (finite_probability_CS q H hq hHm hM (by norm_num) hb hHb).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE) (Real.sqrt_nonneg _)


theorem heatDK_receiver_integrable {d:ℕ} {t:ℝ} (ht:0<t) (y:R245.HeatSpace d) (v:Fin d→ℝ):
    Integrable (fun x=>∑ i:Fin d,R245.heatDK t i x y*v i):=by
  apply integrable_finset_sum
  intro i _
  have h0:∀ x:R245.HeatSpace d,R245.heatDK t i x y= -R245.heatDK t i y x:=by
    intro x;unfold R245.heatDK
    rw [R245.heatKernel_symm t x y]
    ring
  simp_rw [h0]
  exact ((real_heat_DK_integrable ht i y).neg).mul_const _

theorem cubeDivergence_halfTime_slice {d:ℕ} {t:ℝ} (ht:0<t)
    (q:Fin d→R245.HeatSpace d→ℝ) (hq:∀ j,Measurable (q j)) {M:ℝ} (hM:0≤M) (hb:∀ j y,|q j y|≤M)
    (hzero:∀ i:Fin d,∫ y,q i y ∂cubeProb d=0):
    ∫⁻ x,ENNReal.ofReal |cubeDivergence (2*t) q x|≤
      ENNReal.ofReal (Real.sqrt (∑ i:Fin d,∫ y,(q i y)^2 ∂cubeProb d)/t):=by
  let b:=fun i:Fin d=>R245.heatR t (cubeInput (q i))
  let F:=fun x y:R245.HeatSpace d=>∑ i:Fin d,R245.heatDK t i x y*b i y
  let E:=∑ i:Fin d,∫ y,(q i y)^2 ∂cubeProb d
  have hE:0≤E:=Finset.sum_nonneg fun i _=>integral_nonneg fun _=>sq_nonneg _
  have hB:∀ i:Fin d,Measurable (b i):=fun i=>cubeInput_heat_measurable (hq i) t
  have hb' (i:Fin d):∀ y,|b i y|≤M:=fun y=>
    R245.heatR_bounded t ht (cubeInput_measurable (hq i)) M hM (cubeInput_abs_le hM (hb i)) y
  have hF:Measurable (Function.uncurry F):=by
    unfold F Function.uncurry
    apply Finset.measurable_sum
    intro i _
    exact ((R245.heatDK_measurable i).comp (show Measurable (fun p:R245.HeatSpace d×R245.HeatSpace d=>(t,p)) from measurable_const.prodMk measurable_id)).mul
      ((hB i).comp measurable_snd)
  have hI (i:Fin d) (x:R245.HeatSpace d):Integrable (fun y=>R245.heatDK t i x y*b i y):=by
    have hm:Measurable (R245.heatDK t i x):=by unfold R245.heatDK R245.heatKernel R245.heat1;fun_prop
    apply ((real_heat_DK_integrable ht i x).norm.const_mul M).mono' (hm.mul (hB i)).aestronglyMeasurable
    exact Eventually.of_forall fun y=>by
      rw [norm_mul,Real.norm_eq_abs (b i y)]
      exact (mul_le_mul_of_nonneg_left (hb' i y) (norm_nonneg _)).trans_eq (by ring)
  have hEq:∀ x:R245.HeatSpace d,cubeDivergence (2*t) q x=∫ y,F x y:=by
    intro x
    unfold cubeDivergence F
    rw [integral_finset_sum _ (fun i _=>hI i x)]
    apply Finset.sum_congr rfl
    intro i _
    exact (real_heat_grad_semigroup ht i (cubeInput_integrable (hq i) hM (hb i)) (cubeInput_measurable (hq i)) x).symm
  have h1:∀ x:R245.HeatSpace d,ENNReal.ofReal |cubeDivergence (2*t) q x|≤∫⁻ y,ENNReal.ofReal |F x y|:=fun x=>by
    rw [hEq,←Real.norm_eq_abs]
    refine (ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)).trans ?_
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_finset_sum _ (fun i _=>hI i x)).norm
        (Eventually.of_forall fun _=>norm_nonneg _)]
    simp only [Real.norm_eq_abs];exact le_rfl
  have h2:∀ y:R245.HeatSpace d,(∫⁻ x,ENNReal.ofReal |F x y|)≤ENNReal.ofReal (vectorMagnitude b y/Real.sqrt (2*t)):=by
    intro y
    rw [←ofReal_integral_eq_lintegral_ofReal (heatDK_receiver_integrable ht y (fun i=>b i y)).abs
      (Eventually.of_forall fun _=>abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have H:=actual_heat_directional_L1 ht y (fun i=>b i y)
    refine H.trans_eq ?_
    unfold vectorMagnitude
    rw [←Finset.sum_div,Real.sqrt_div (Finset.sum_nonneg fun i _=>sq_nonneg _)]
  have hBint:=cubeHeat_vectorMagnitude_integrable ht q hq hM hb
  calc
    _≤∫⁻ x,∫⁻ y,ENNReal.ofReal |F x y|:=lintegral_mono h1
    _=∫⁻ y,∫⁻ x,ENNReal.ofReal |F x y|:=lintegral_lintegral_swap ((continuous_abs.measurable.comp hF).ennreal_ofReal).aemeasurable
    _≤∫⁻ y,ENNReal.ofReal (vectorMagnitude b y/Real.sqrt (2*t)):=lintegral_mono h2
    _=ENNReal.ofReal ((∫ y,vectorMagnitude b y)/Real.sqrt (2*t)):=by
      rw [←ofReal_integral_eq_lintegral_ofReal (hBint.div_const _) (Eventually.of_forall fun y=>div_nonneg (vectorMagnitude_nonneg _ _) (Real.sqrt_nonneg _)),integral_div]
    _≤ENNReal.ofReal ((Real.sqrt E*Real.sqrt (2/t))/Real.sqrt (2*t)):=ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (actual_cube_heat_vector_L1 ht q hq hM hb hzero) (Real.sqrt_nonneg _))
    _=_:=by
      congr 1
      have hS:Real.sqrt (2/t)=Real.sqrt (2*t)/t:=by
        rw [Real.sqrt_div (by norm_num : (0:ℝ)≤2),Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
        field_simp [(Real.sqrt_pos.2 ht).ne',ht.ne']
        rw [mul_assoc,←pow_two,Real.sq_sqrt ht.le]
      rw [hS]
      field_simp [(Real.sqrt_pos.2 (by positivity : 0<2*t)).ne',ht.ne']
      unfold E;ring

theorem cubeDivergence_large_slice {d:ℕ} {t:ℝ} (ht:0<t)
    (q:Fin d→R245.HeatSpace d→ℝ) (hq:∀ j,Measurable (q j)) {M:ℝ} (hM:0≤M) (hb:∀ j y,|q j y|≤M)
    (hzero:∀ i:Fin d,∫ y,q i y ∂cubeProb d=0):
    ∫⁻ x,ENNReal.ofReal |cubeDivergence t q x|≤ENNReal.ofReal (2*Real.sqrt (∑ i:Fin d,∫ y,(q i y)^2 ∂cubeProb d)/t):=by
  have H:=cubeDivergence_halfTime_slice (by positivity : 0<t/2) q hq hM hb hzero
  rw [show 2*(t/2)=t by ring] at H
  refine H.trans_eq ?_
  congr 1;field_simp [ht.ne'];ring

theorem cubeDivergence_large_budget {d:ℕ}
    (q:Fin d→R245.HeatSpace d→ℝ) (hq:∀ j,Measurable (q j)) {M:ℝ} (hM:0≤M) (hb:∀ j y,|q j y|≤M)
    (hzero:∀ i:Fin d,∫ y,q i y ∂cubeProb d=0):
    ∫⁻ t in Ioi (1:ℝ),ENNReal.ofReal ((Real.sqrt t)⁻¹)*(∫⁻ x,ENNReal.ofReal |cubeDivergence t q x|)≤
      ENNReal.ofReal (4*Real.sqrt (∑ i:Fin d,∫ y,(q i y)^2 ∂cubeProb d)):=by
  let E:=∑ i:Fin d,∫ y,(q i y)^2 ∂cubeProb d
  let C:=2*Real.sqrt E
  have hC:0≤C:=by dsimp [C];positivity
  have h1:∀ t:ℝ,1<t→ ENNReal.ofReal ((Real.sqrt t)⁻¹)*ENNReal.ofReal (C/t)=ENNReal.ofReal (C*t^(-(3:ℝ)/2)):=by
    intro t ht
    have hp:0<t:=zero_lt_one.trans ht
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [show -(3:ℝ)/2= -(1/2:ℝ)+(-1) by ring,Real.rpow_add hp,Real.rpow_neg hp.le,←Real.sqrt_eq_rpow,Real.rpow_neg_one]
    ring
  have hI:IntegrableOn (fun t:ℝ=>t^(-(3:ℝ)/2)) (Ioi 1):=integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  calc
    _≤∫⁻ t in Ioi (1:ℝ),ENNReal.ofReal (C*t^(-(3:ℝ)/2)):=by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (mul_le_mul_left' (cubeDivergence_large_slice (zero_lt_one.trans ht) q hq hM hb hzero) _).trans_eq (h1 t ht)
    _=ENNReal.ofReal (C*∫ t in Ioi (1:ℝ),t^(-(3:ℝ)/2)):=by
      rw [←ofReal_integral_eq_lintegral_ofReal (hI.const_mul C)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht;exact mul_nonneg hC (Real.rpow_nonneg (le_of_lt (zero_lt_one.trans ht)) _)),integral_const_mul]
    _=_:=by
      rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num)]
      congr 1
      unfold C E
      norm_num;ring

end
end R248.Actual
