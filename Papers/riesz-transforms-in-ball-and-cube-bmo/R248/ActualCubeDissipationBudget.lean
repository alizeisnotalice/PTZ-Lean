import R248.ActualCubeEnergyTime
import R248.ActualCubeDivBudget

/-! Integrate the actual dissipation equality over finite positive time
intervals and exhaust (0,1]. The finite total source energy is never
replaced by d separate L∞ bounds. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

theorem cubePostD_joint_measurable {d:ℕ} (i:Fin d) {q:R245.HeatSpace d→ℝ} (hq:Measurable q):
    Measurable (fun p:ℝ×R245.HeatSpace d=>cubePostD p.1 q i p.2):=by
  unfold cubePostD
  exact ((cubePosterior_joint_measurable ((clippedCoord_measurable i).mul hq)).sub
    ((cubePosterior_joint_measurable (clippedCoord_measurable i)).mul (cubePosterior_joint_measurable hq))).div
      (measurable_const.mul measurable_fst)

theorem cubeGradDensity_joint_measurable {d:ℕ} (i:Fin d) {q:R245.HeatSpace d→ℝ} (hq:Measurable q):
    Measurable (fun p:ℝ×R245.HeatSpace d=>cubeGradDensity p.1 q i p.2):=
  ((cubeDensity_joint_measurable d).mul ((cubePostD_joint_measurable i hq).pow_const (2:ℕ))).ennreal_ofReal

theorem cubeGrad_real_measurable {d:ℕ} (i:Fin d) {q:R245.HeatSpace d→ℝ} (hq:Measurable q):
    Measurable (fun t=>∫ x,cubeDensity t x*(cubePostD t q i x)^2):=
  ((cubeDensity_joint_measurable d).mul ((cubePostD_joint_measurable i hq).pow_const (2:ℕ))).stronglyMeasurable.integral_prod_right'.measurable

theorem cubeGrad_real_integrable {d:ℕ} {t:ℝ} (ht:0<t) (i:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ x,|q x|≤M):
    Integrable (fun x=>cubeDensity t x*(cubePostD t q i x)^2):=by
  have H:=cubePostD_growth ht i hq hM hb
  simpa only [pow_two] using (H.mul H).integrable (by decide) ht

theorem cubeGrad_real_le {d:ℕ} {t:ℝ} (ht:0<t) (i:Fin d)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ x,|q x|≤M):
    0≤ ∫ x,cubeDensity t x*(cubePostD t q i x)^2 ∧
      (∫ x,cubeDensity t x*(cubePostD t q i x)^2)≤(M/t)^2:=by
  constructor
  · exact integral_nonneg fun x=>mul_nonneg (cubeDensity_pos ht x).le (sq_nonneg _)
  · calc
      _≤∫ x:R245.HeatSpace d,cubeDensity t x*(M/t)^2:=by
        apply integral_mono (cubeGrad_real_integrable ht i hq hM hb)
          ((cubeDensity_integrable ht).mul_const _)
        intro x
        apply mul_le_mul_of_nonneg_left _ (cubeDensity_pos ht x).le
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (cubePostD_abs_le ht i hq hM hb x) 2
      _=_:=by rw [integral_mul_const,cubeDensity_mass ht,one_mul]

def cubeGradTime {d:ℕ} (q:R245.HeatSpace d→ℝ) (t:ℝ):ℝ:=
    ∑ i:Fin d,∫ x,cubeDensity t x*(cubePostD t q i x)^2

theorem cubeGradTime_measurable {d:ℕ} {q:R245.HeatSpace d→ℝ} (hq:Measurable q):
    Measurable (cubeGradTime q):=Finset.measurable_sum _ (fun i _=>cubeGrad_real_measurable i hq)

theorem cubeGradTime_nonneg {d:ℕ} {t:ℝ} (ht:0<t)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ x,|q x|≤M):
    0≤cubeGradTime q t:=Finset.sum_nonneg fun i _=>(cubeGrad_real_le ht i hq hM hb).1

theorem cubeGradTime_Ioc_integrable {d:ℕ} {a b:ℝ} (ha:0<a) (hab:a≤b)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ x,|q x|≤M):
    IntegrableOn (cubeGradTime q) (Ioc a b):=by
  let C:ℝ:=d*(M/a)^2
  have hI:IntegrableOn (fun _=>C) (Ioc a b):=integrableOn_const (by simp [Real.volume_Ioc])
  apply hI.mono' (cubeGradTime_measurable hq).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hp:0<t:=ha.trans ht.1
  rw [Real.norm_eq_abs,abs_of_nonneg (cubeGradTime_nonneg hp hq hM hb)]
  unfold cubeGradTime C
  have hB:(M/t)^2≤(M/a)^2:=pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left hM ha ht.1.le) 2
  calc
    _≤∑ i:Fin d,(M/a)^2:=Finset.sum_le_sum fun i _=>((cubeGrad_real_le hp i hq hM hb).2.trans hB)
    _=_:=by simp

theorem cubeGradTime_finite_budget {n:ℕ} {a b:ℝ} (ha:0<a) (hab:a≤b)
    {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ x,|q x|≤M):
    ∫⁻ t in Ioc a b,ENNReal.ofReal (cubeGradTime q t)≤ (1/2:ℝ≥0∞)*cubeUniformEnergy q:=by
  have hI:=cubeGradTime_Ioc_integrable ha hab hq hM hb
  have hII:IntervalIntegrable (cubeGradTime q) volume a b:=(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hI
  have hDeriv:∀ t∈Set.uIcc a b,HasDerivAt (fun u=>cubeEnergy u q) (-2*cubeGradTime q t) t:=by
    intro t ht
    rw [uIcc_of_le hab] at ht
    exact cubeEnergy_dissipation_hasDerivAt (ha.trans_le ht.1) hq hM hb
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt hDeriv (hII.const_mul (-2))
  rw [intervalIntegral.integral_const_mul] at H
  have he:(∫ t in a..b,cubeGradTime q t)≤cubeEnergy a q/2:=by
    linarith [cubeEnergy_nonneg (ha.trans_le hab) q]
  rw [←ofReal_integral_eq_lintegral_ofReal hI (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact cubeGradTime_nonneg (ha.trans ht.1) hq hM hb),
    ←intervalIntegral.integral_of_le hab]
  calc
    _≤ENNReal.ofReal (cubeEnergy a q/2):=ENNReal.ofReal_le_ofReal he
    _=(1/2:ℝ≥0∞)*ENNReal.ofReal (cubeEnergy a q):=by
      rw [div_eq_mul_inv,ENNReal.ofReal_mul (cubeEnergy_nonneg ha q),mul_comm]
      congr 1
      rw [show (2:ℝ)⁻¹=1/2 by norm_num,ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
    _≤_:=mul_le_mul_left' (cubeEnergy_contract_lintegral ha hq hM hb) _

theorem cubeGradTime_full_budget {n:ℕ}
    {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ x,|q x|≤M):
    ∫⁻ t in Ioc (0:ℝ) 1,ENNReal.ofReal (cubeGradTime q t)≤ (1/2:ℝ≥0∞)*cubeUniformEnergy q:=by
  let s:ℕ→Set ℝ:=fun j=>Ioc (1/((j:ℝ)+1)) 1
  have hs:Monotone s:=by
    intro a b hab x hx
    exact ⟨lt_of_le_of_lt (div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.succ_le_succ hab)) hx.1,hx.2⟩
  have he:(⋃ j,s j)=Set.Ioc (0:ℝ) 1:=by
    ext x
    simp only [s,Set.mem_iUnion,Set.mem_Ioc]
    constructor
    · intro ⟨j,h⟩
      exact ⟨lt_trans (by positivity : (0:ℝ)<1/((j:ℝ)+1)) h.1,h.2⟩
    · intro h
      obtain ⟨j,hj⟩:=exists_nat_one_div_lt h.1
      exact ⟨j,hj,h.2⟩
  rw [←he,setLIntegral_iUnion_of_directed _ hs.directed_le]
  apply iSup_le
  intro j
  exact cubeGradTime_finite_budget (by positivity : (0:ℝ)<1/((j:ℝ)+1)) (by
    exact div_le_one_of_le₀ (by linarith [(show (0:ℝ)≤(j:ℝ) from Nat.cast_nonneg j)]) (by positivity)) hq hM hb

theorem cubeGrad_full_budget {n:ℕ}
    {q:R245.HeatSpace (n+1)→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ x,|q x|≤M):
    ∑ i:Fin (n+1),∫⁻ t in Ioc (0:ℝ) 1,∫⁻ x,cubeGradDensity t q i x≤ (1/2:ℝ≥0∞)*cubeUniformEnergy q:=by
  rw [←lintegral_finset_sum]
  · apply le_trans _ (cubeGradTime_full_budget hq hM hb)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have H:∀ i:Fin (n+1),(∫⁻ x,cubeGradDensity t q i x)=
        ENNReal.ofReal (∫ x,cubeDensity t x*(cubePostD t q i x)^2):=fun i=>
      (ofReal_integral_eq_lintegral_ofReal (cubeGrad_real_integrable ht.1 i hq hM hb)
        (Eventually.of_forall fun x=>mul_nonneg (cubeDensity_pos ht.1 x).le (sq_nonneg _))).symm
    simp_rw [H,←ENNReal.ofReal_sum_of_nonneg (fun i _=>(cubeGrad_real_le ht.1 i hq hM hb).1)]
    exact le_rfl
  · intro i _
    exact (cubeGradDensity_joint_measurable i hq).lintegral_prod_right' (ν:=(volume:Measure (R245.HeatSpace (n+1))))

end
end R248.Actual
