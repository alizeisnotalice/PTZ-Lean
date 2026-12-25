import R248.ActualCubeEnergyIBP
import R248.ActualCubeEnergyMass

/-! Differentiation of the actual cube energy under the integral sign on
every positive compact time neighborhood. The derivative is dominated by
a single wider genuine Gaussian convolution of the cube. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

theorem cubeEnergy_pointwise_time_deriv {d:ℕ} {t:ℝ} (ht:0<t)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ x,|q x|≤M) (x:R245.HeatSpace d):
    HasDerivAt (fun u=>cubeDensity u x*(cubePosterior u q x)^2) (cubeEnergyTimeDerivative t q x) t:=by
  have hU:∀ y:R245.HeatSpace d,|cubeUniform y|≤1:=fun y=>by rw [abs_of_nonneg (cubeUniform_nonneg y)];exact cubeUniform_le_one y
  have hG:=R245.heatR_time_kernel_deriv t ht (cubeInput_measurable hq) M hM (cubeInput_abs_le hM hb) x
  have hW:=R245.heatR_time_kernel_deriv t ht (cubeUniform_measurable d) 1 zero_le_one hU x
  have hpos:R245.heatR t (cubeUniform (d:=d)) x≠0:=by rw [cubeDensity_heatR t ht x];exact (cubeDensity_pos ht x).ne'
  have H:HasDerivAt (fun u=>(R245.heatR u (cubeInput q) x)^2/R245.heatR u cubeUniform x)
      ((2*R245.heatR t (cubeInput q) x*R245.heatR_Dt t (cubeInput q) x*R245.heatR t cubeUniform x-
        (R245.heatR t (cubeInput q) x)^2*R245.heatR_Dt t cubeUniform x)/(R245.heatR t cubeUniform x)^2) t:=by
    convert (hG.pow 2).div hW hpos using 1
    norm_num
  have he:∀ᶠ u in 𝓝 t,(R245.heatR u (cubeInput q) x)^2/R245.heatR u cubeUniform x=cubeDensity u x*(cubePosterior u q x)^2:=by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    have hp:0<u:=hu
    rw [cubeNumerator_heat hp,cubeDensity_heatR u hp x]
    dsimp only
    field_simp [(cubeDensity_pos hp x).ne']; ring
  have he':(fun u=>cubeDensity u x*(cubePosterior u q x)^2)=ᶠ[𝓝 t](fun u=>(R245.heatR u (cubeInput q) x)^2/R245.heatR u cubeUniform x):=he.mono (fun _ h=>h.symm)
  have H':=H.congr_of_eventuallyEq he'
  convert H' using 1
  unfold cubeEnergyTimeDerivative
  rw [cubeNumerator_heat ht,cubeDensity_heatR t ht x]
  dsimp only
  field_simp [(cubeDensity_pos ht x).ne']; ring

theorem cubeHeatDt_uniform_dom {d:ℕ} {a b:ℝ} (ha:0<a) (hab:a≤b):
    ∃ C:ℝ,0<C∧∀ t∈Icc a b,∀ x:R245.HeatSpace d,∀ q:R245.HeatSpace d→ℝ,
      ∀ M:ℝ,0≤M→(∀ y,|q y|≤M)→Measurable q→
      |R245.heatR_Dt t (cubeInput q) x|≤C*M*cubeDensity (2*b) x:=by
  obtain ⟨C,hC,hD⟩:=R245.heatKernel_all_envelopes (d:=d) ha hab
  refine ⟨C,hC,?_⟩
  intro t ht x q M hM hb hq
  have htp:0<t:=ha.trans_le ht.1
  have hb':0<2*b:=by linarith
  have hm:Measurable (fun y=>R245.heatDtK t x y*cubeInput q y):=by
    have H:Measurable (R245.heatDtK t x):=by unfold R245.heatDtK R245.heatKernel R245.heat1 R245.radiusSq;fun_prop
    exact H.mul (cubeInput_measurable hq)
  have hM0:∀ y:R245.HeatSpace d,|R245.heatDtK t x y*cubeInput q y|≤
      C*M*(R245.heatKernel d (2*b) x y*cubeUniform y):=by
    intro y
    rw [abs_mul,cubeInput,abs_mul,abs_of_nonneg (cubeUniform_nonneg _)]
    calc
      _≤(C*R245.heatKernel d (2*b) x y)*(cubeUniform y*M):=
        mul_le_mul (hD t ht x y).2.1 (mul_le_mul_of_nonneg_left (hb y) (cubeUniform_nonneg _))
          (mul_nonneg (cubeUniform_nonneg _) (abs_nonneg _)) (mul_nonneg hC.le (R245.heatKernel_nonneg _ _ _))
      _=_:=by ring
  have hI:=R245.heatR_bounded_integrable (2*b) hb' (cubeUniform_measurable d) 1 zero_le_one
    (fun y=>by rw [abs_of_nonneg (cubeUniform_nonneg _)];exact cubeUniform_le_one _) x
  have hJ:Integrable (fun y=>R245.heatDtK t x y*cubeInput q y):=
    (hI.const_mul (C*M)).mono' hm.aestronglyMeasurable (Eventually.of_forall fun y=>by simpa only [Real.norm_eq_abs] using hM0 y)
  unfold R245.heatR_Dt
  rw [←Real.norm_eq_abs]
  calc
    _≤∫ y,‖R245.heatDtK t x y*cubeInput q y‖:=norm_integral_le_integral_norm _
    _≤∫ y,C*M*(R245.heatKernel d (2*b) x y*cubeUniform y):=
      integral_mono hJ.norm (hI.const_mul _) (fun y=>by rw [Real.norm_eq_abs];exact hM0 y)
    _=_:=by
      rw [integral_const_mul,←cubeDensity_heatR (2*b) hb' x,R245.heatR,if_neg hb'.ne']

theorem cubeEnergyTimeDerivative_dom {d:ℕ} {a b:ℝ} (ha:0<a) (hab:a≤b):
    ∃ C:ℝ,0<C∧∀ t∈Icc a b,∀ x:R245.HeatSpace d,∀ q:R245.HeatSpace d→ℝ,
      ∀ M:ℝ,0≤M→(∀ y,|q y|≤M)→Measurable q→
        |cubeEnergyTimeDerivative t q x|≤C*M^2*cubeDensity (2*b) x:=by
  obtain ⟨C,hC,hD⟩:=cubeHeatDt_uniform_dom (d:=d) ha hab
  refine ⟨3*C,by positivity,?_⟩
  intro t ht x q M hM hb hq
  have hp:=ha.trans_le ht.1
  have hP:=cubePosterior_abs_le hp x hq hM hb
  have hqD:=hD t ht x q M hM hb hq
  have hWD:=hD t ht x (fun _=>1) 1 zero_le_one (fun _=>by norm_num) measurable_const
  have hI:cubeInput (d:=d) (fun _=>1)=cubeUniform:=funext fun y=>by simp [cubeInput]
  rw [hI,mul_one] at hWD
  unfold cubeEnergyTimeDerivative
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num:(0:ℝ)≤2),abs_mul,abs_pow]
  calc
    _≤2*M*(C*M*cubeDensity (2*b) x)+M^2*(C*cubeDensity (2*b) x):=by
      exact add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left hP (by norm_num)) hqD (abs_nonneg _) (by positivity))
        (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hP 2) hWD (abs_nonneg _) (sq_nonneg _))
    _=_:=by ring

theorem cubeHeatDt_measurable {d:ℕ} (t:ℝ) {f:R245.HeatSpace d→ℝ} (hf:Measurable f):
    Measurable (R245.heatR_Dt t f):=by
  have hK:Measurable (fun z:R245.HeatSpace d×R245.HeatSpace d=>R245.heatDtK t z.1 z.2):=by
    unfold R245.heatDtK R245.heatKernel R245.heat1 R245.radiusSq;fun_prop
  exact (hK.mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable

theorem cubeEnergyTimeDerivative_measurable {d:ℕ} (t:ℝ) {q:R245.HeatSpace d→ℝ} (hq:Measurable q):
    Measurable (cubeEnergyTimeDerivative t q):=by
  have hm:=cubePosterior_fixed_measurable t hq
  exact ((measurable_const.mul hm).mul (cubeHeatDt_measurable t (cubeInput_measurable hq))).sub
    ((hm.pow_const (2:ℕ)).mul (cubeHeatDt_measurable t (cubeUniform_measurable d)))

theorem cubeEnergy_hasDerivAt {d:ℕ} {t:ℝ} (ht:0<t)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ x,|q x|≤M):
    HasDerivAt (fun u=>cubeEnergy u q) (∫ x,cubeEnergyTimeDerivative t q x) t:=by
  obtain ⟨C,hC,hD⟩:=cubeEnergyTimeDerivative_dom (d:=d) (a:=t/2) (b:=3*t/2) (by positivity) (by linarith)
  have hball:∀ u∈Metric.ball t (t/2),u∈Icc (t/2) (3*t/2):=by
    intro u hu
    rw [Metric.mem_ball,Real.dist_eq,abs_lt] at hu
    exact ⟨by linarith [hu.1],by linarith [hu.2]⟩
  obtain ⟨_,H⟩:=hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun u (x:R245.HeatSpace d)=>cubeDensity u x*(cubePosterior u q x)^2)
    (F':=fun u x=>cubeEnergyTimeDerivative u q x)
    (x₀:=t) (bound:=fun x=>C*M^2*cubeDensity (2*(3*t/2)) x)
    (by positivity : 0<t/2)
    (Eventually.of_forall fun u=>((cubeDensity_fixed_measurable u).mul ((cubePosterior_fixed_measurable u hq).pow_const (2:ℕ))).aestronglyMeasurable)
    (cubeEnergy_integrable ht hq hM hb)
    (cubeEnergyTimeDerivative_measurable t hq).aestronglyMeasurable
    (Eventually.of_forall fun x u hu=>by rw [Real.norm_eq_abs];exact hD u (hball u hu) x q M hM hb hq)
    ((cubeDensity_integrable (d:=d) (by positivity : 0<2*(3*t/2))).const_mul (C*M^2))
    (Eventually.of_forall fun x u hu=>cubeEnergy_pointwise_time_deriv (show 0<u from lt_of_lt_of_le (by positivity) (hball u hu).1) hq hM hb x)
  exact H

theorem cubeEnergy_dissipation_hasDerivAt {n:ℕ} {t:ℝ} (ht:0<t)
    {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ x,|q x|≤M):
    HasDerivAt (fun u=>cubeEnergy u q)
      (-2*∑ i:Fin (n+1),∫ x,cubeDensity t x*(cubePostD t q i x)^2) t:=by
  rw [←cubeEnergy_derivative_integral ht hq hM hb]
  exact cubeEnergy_hasDerivAt ht hq hM hb

end
end R248.Actual
