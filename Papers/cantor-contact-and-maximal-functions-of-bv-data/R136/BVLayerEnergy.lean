import R136.BVLayerRamp
import R136.BVMollificationEnergy
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1600000

def layerScale (n:ℕ):ℝ:=1/((n:ℝ)+1)
lemma layerScale_pos (n:ℕ):0<layerScale n:=by unfold layerScale;positivity
lemma layerScale_tends: Tendsto layerScale atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat

def layerApprox {d:ℕ} (u:BVSpace d→ℝ) (n:ℕ) (t:ℝ) (x:BVSpace d):ℝ:=
  layerRamp ((mollification u n x-t)/layerScale n)
def layerEnergyIntegrand {d:ℕ} (u:BVSpace d→ℝ) (n:ℕ) (t:ℝ) (x:BVSpace d):ℝ≥0∞:=
  ENNReal.ofReal (layerTent ((mollification u n x-t)/layerScale n)/layerScale n) *
    ENNReal.ofReal ‖fderiv ℝ (mollification u n) x‖
def layerEnergy {d:ℕ} (u:BVSpace d→ℝ) (n:ℕ) (t:ℝ):ℝ≥0∞:=
  ∫⁻ x,layerEnergyIntegrand u n t x

lemma layerApprox_smooth {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (n:ℕ) (t:ℝ):
    ContDiff ℝ 1 (layerApprox u n t):=by
  unfold layerApprox
  exact layerRamp_contDiff.comp (((mollification_contDiff hu n).of_le (by norm_num)).sub contDiff_const |>.div_const _)

lemma layerApprox_deriv_energy {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (n:ℕ) (t:ℝ) (x:BVSpace d):
    ENNReal.ofReal ‖fderiv ℝ (layerApprox u n t) x‖=layerEnergyIntegrand u n t x:=by
  let s:=layerScale n
  let f:=fun x:BVSpace d=>(mollification u n x-t)/s
  have hf:HasFDerivAt f (s⁻¹ • fderiv ℝ (mollification u n) x) x:=by
    change HasFDerivAt (fun x=>(mollification u n x-t)/s) _ x
    have H:=(((mollification_contDiff hu n).differentiable (by norm_num) x).hasFDerivAt.sub_const t).const_smul s⁻¹
    simpa only [smul_eq_mul,div_eq_inv_mul] using H
  have H:HasFDerivAt (layerRamp ∘ f) (layerTent (f x) • (s⁻¹ • fderiv ℝ (mollification u n) x)) x:=
    (layerRamp_hasDerivAt (f x)).comp_hasFDerivAt x hf
  change ENNReal.ofReal ‖fderiv ℝ (layerRamp ∘ f) x‖=_
  rw [H.fderiv,smul_smul,norm_smul,Real.norm_of_nonneg (mul_nonneg (layerTent_nonneg _) (inv_nonneg.mpr (layerScale_pos n).le)),
    ENNReal.ofReal_mul (mul_nonneg (layerTent_nonneg _) (inv_nonneg.mpr (layerScale_pos n).le))]
  rfl

lemma layerEnergyIntegrand_measurable {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (n:ℕ):
    Measurable (fun z:ℝ×BVSpace d=>layerEnergyIntegrand u n z.1 z.2):=by
  unfold layerEnergyIntegrand
  exact (((layerTent_continuous.measurable.comp ((((mollification_contDiff hu n).continuous.measurable.comp measurable_snd).sub measurable_fst).div_const _)).div_const _).ennreal_ofReal).mul
    ((((mollification_contDiff hu n).continuous_fderiv (by norm_num)).norm.measurable.comp measurable_snd).ennreal_ofReal)

lemma layerEnergy_measurable {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (n:ℕ):Measurable (layerEnergy u n):=
  (layerEnergyIntegrand_measurable hu n).lintegral_prod_right

lemma layerTent_scaled_bound (a:ℝ) {s:ℝ} (hs:0<s):
    (∫⁻ t:ℝ,ENNReal.ofReal (layerTent ((a-t)/s)/s)) ≤ 2:=by
  have H(t:ℝ):ENNReal.ofReal (layerTent ((a-t)/s)/s) ≤
      (Icc (a-2*s) a).indicator (fun _=>ENNReal.ofReal (1/s)) t:=by
    by_cases ht:t∈Icc (a-2*s) a
    · rw [indicator_of_mem ht]
      exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (layerTent_le_one _) hs.le)
    · rw [indicator_of_notMem ht]
      have hz:layerTent ((a-t)/s)=0:=by
        rcases lt_or_ge a t with h|h
        · exact layerTent_zero_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le)
        · have hh:t<a-2*s:=lt_of_not_ge (fun hh=>ht ⟨hh,h⟩)
          exact layerTent_zero_right ((le_div_iff₀ hs).mpr (by linarith))
      rw [hz,zero_div,ENNReal.ofReal_zero]
  refine (lintegral_mono H).trans ?_
  rw [lintegral_indicator measurableSet_Icc,lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc]
  rw [show a-(a-2*s)=2*s by ring,←ENNReal.ofReal_mul (div_nonneg zero_le_one hs.le)]
  rw [show (1/s)*(2*s)=2 by field_simp [hs.ne']]
  norm_num

lemma layerEnergy_integral_bound {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ):
    (∫⁻ t:ℝ,layerEnergy u n t) ≤ 2*G.mass univ:=by
  unfold layerEnergy
  rw [lintegral_lintegral_swap (layerEnergyIntegrand_measurable hu n).aemeasurable]
  calc
    _ ≤ ∫⁻ x,2*ENNReal.ofReal ‖fderiv ℝ (mollification u n) x‖:=by
      apply lintegral_mono
      intro x
      change (∫⁻ t:ℝ,ENNReal.ofReal (layerTent ((mollification u n x-t)/layerScale n)/layerScale n)*
        ENNReal.ofReal ‖fderiv ℝ (mollification u n) x‖)≤_
      rw [lintegral_mul_const _ (by unfold layerTent;fun_prop)]
      exact mul_le_mul_right' (layerTent_scaled_bound (mollification u n x) (layerScale_pos n)) _
    _ = 2*(∫⁻ x,ENNReal.ofReal ‖fderiv ℝ (mollification u n) x‖):=by
      rw [lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ _:=mul_le_mul_left' (mollification_total_energy hu G n) _

lemma layerEnergy_finite {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (n:ℕ) (t:ℝ):layerEnergy u n t<⊤:=by
  unfold layerEnergy
  have H:∀ x,layerEnergyIntegrand u n t x≤ENNReal.ofReal (1/layerScale n)*
      ENNReal.ofReal ‖fderiv ℝ (mollification u n) x‖:=by
    intro x
    exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (layerTent_le_one _) (layerScale_pos n).le)) _
  refine (lintegral_mono H).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((mollification_total_energy hu G n).trans_lt G.finite)

end
end R136
