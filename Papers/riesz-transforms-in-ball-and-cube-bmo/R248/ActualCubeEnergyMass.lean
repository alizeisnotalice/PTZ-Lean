import R248.ActualCubeGrowth
import R248.ActualCubeCurvatureBudget

/-! Actual conditional expectation energy contraction with the exact source
norm, valid without a separate bound per coordinate. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

def cubeEnergy {d:ℕ} (t:ℝ) (q:R245.HeatSpace d→ℝ):ℝ:=
    ∫ x,cubeDensity t x*(cubePosterior t q x)^2

theorem cubeEnergy_integrable {d:ℕ} {t:ℝ} (ht:0<t)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ x,|q x|≤M):
    Integrable (fun x=>cubeDensity t x*(cubePosterior t q x)^2):=by
  have hm:=cubePosterior_growth ht hq hM hb
  simpa only [pow_two] using (hm.mul hm).integrable (by decide) ht

theorem cubeEnergy_nonneg {d:ℕ} {t:ℝ} (ht:0<t) (q:R245.HeatSpace d→ℝ):0≤cubeEnergy t q:=
    integral_nonneg fun x=>mul_nonneg (cubeDensity_pos ht x).le (sq_nonneg _)

theorem cubeEnergy_contract_lintegral {d:ℕ} {t:ℝ} (ht:0<t)
    {q:R245.HeatSpace d→ℝ} (hq:Measurable q) {M:ℝ} (hM:0≤M) (hb:∀ x,|q x|≤M):
    ENNReal.ofReal (cubeEnergy t q)≤cubeUniformEnergy q:=by
  let K:R245.HeatSpace d→R245.HeatSpace d→ℝ≥0∞:=fun x y=>
    ENNReal.ofReal (R245.heatKernel d t x y)*(ENNReal.ofReal (cubeUniform y)*ENNReal.ofReal (q y^2))
  have hK:Measurable (Function.uncurry K):=by
    unfold K Function.uncurry
    exact ((R245.heatKernel_measurable.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal).mul
      (((cubeUniform_measurable d).comp measurable_snd).ennreal_ofReal.mul
        (((hq.comp measurable_snd).pow_const (2:ℕ)).ennreal_ofReal))
  unfold cubeEnergy
  rw [ofReal_integral_eq_lintegral_ofReal (cubeEnergy_integrable ht hq hM hb)
    (Eventually.of_forall fun x=>mul_nonneg (cubeDensity_pos ht x).le (sq_nonneg _))]
  calc
    _≤∫⁻ x:R245.HeatSpace d,∫⁻ y:R245.HeatSpace d,K x y:=by
      apply lintegral_mono
      intro x
      have hI:=cubePosterior_integrable_source ht x hq hM hb
      have hI2:=cubePosterior_integrable_source ht x (hq.pow_const (2:ℕ)) (sq_nonneg M)
        (fun y=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hb y) 2)
      have H:=weightedJensen_square (cubeLaw_nonneg ht x) (cubeLaw_mass ht x) (cubeLaw_integrable ht x) hI hI2
      apply (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left H (cubeDensity_pos ht x).le)).trans
      have hF:Integrable (fun y=>R245.heatKernel d t x y*cubeUniform y*q y^2):=by
        apply (hI2.const_mul (cubeDensity t x)).congr
        exact Eventually.of_forall fun y=>by dsimp only;rw [←cubeDensity_mul_law ht x y];ring
      have he:cubeDensity t x*(∫ y,cubeLaw t x y*q y^2)=
          ∫ y,R245.heatKernel d t x y*cubeUniform y*q y^2:=by
        rw [←integral_const_mul]
        apply integral_congr_ae
        exact Eventually.of_forall fun y=>by dsimp only;rw [←cubeDensity_mul_law ht x y];ring
      rw [he,ofReal_integral_eq_lintegral_ofReal hF
        (Eventually.of_forall fun y=>mul_nonneg (mul_nonneg (R245.heatKernel_nonneg _ _ _) (cubeUniform_nonneg _)) (sq_nonneg _))]
      apply le_of_eq
      apply lintegral_congr
      intro y
      unfold K
      rw [ENNReal.ofReal_mul (mul_nonneg (R245.heatKernel_nonneg t x y) (cubeUniform_nonneg _)),
        ENNReal.ofReal_mul (R245.heatKernel_nonneg t x y),mul_assoc]
    _=∫⁻ y:R245.HeatSpace d,∫⁻ x:R245.HeatSpace d,K x y:=lintegral_lintegral_swap hK.aemeasurable
    _=_:=by
      unfold cubeUniformEnergy
      apply lintegral_congr
      intro y
      unfold K
      let E:R245.HeatSpace d→ℝ×(R245.HeatSpace d×R245.HeatSpace d):=fun x=>(t,(x,y))
      have hE:Measurable E:=measurable_const.prodMk (measurable_id.prodMk measurable_const)
      have hM':Measurable (fun x:R245.HeatSpace d=>ENNReal.ofReal (R245.heatKernel d t x y)):=by
        simpa only [E,Function.comp_def] using (R245.heatKernel_measurable.comp hE).ennreal_ofReal
      rw [lintegral_mul_const _ hM',transverse_heat_mass ht,one_mul]

end
end R248.Actual
