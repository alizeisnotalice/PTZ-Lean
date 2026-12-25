import R248.ActualCubeProbability

/-! Elementary sharp-order interval Poincare, with true uniform
probability measure. Uses actual one-variable FTC, no abstract assumed
Poincare constant. The harmless constant 4 suffices for the manuscript. -/
namespace R248.Actual
open MeasureTheory Set Filter Real Finset
open scoped ENNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000

theorem intervalProb_ae_mem:∀ᵐ x ∂intervalProb,x∈intervalI:=by
  rw [intervalProb_eq]
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

theorem intervalProb_integral_eq (g:ℝ→ℝ):
    ∫ x,g x ∂intervalProb=(1/2:ℝ)*∫ x in intervalI,g x:=by
  rw [intervalProb_eq,integral_smul_measure]
  norm_num [smul_eq_mul,ENNReal.toReal_div]

def realVariance {α:Type*} [MeasurableSpace α] (μ:Measure α) (f:α→ℝ):ℝ:=
    (∫ x,(f x)^2 ∂μ)-(∫ x,f x ∂μ)^2

theorem realVariance_centered {α:Type*} [MeasurableSpace α] {μ:Measure α} [IsProbabilityMeasure μ]
    {f:α→ℝ} (hf:Measurable f) {M:ℝ} (hM:0≤M) (hb:∀ x,|f x|≤M):
    realVariance μ f=∫ x,(f x-∫ y,f y ∂μ)^2 ∂μ:=by
  let m:=∫ x,f x ∂μ
  have hI:=bounded_prob_integrable hf hM hb (μ:=μ)
  have hI2:=bounded_prob_integrable (μ:=μ) (hf.pow_const (2:ℕ)) (sq_nonneg M)
      (fun x=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hb x) 2)
  have he:(fun x=>(f x-m)^2)=(fun x=>f x^2-2*m*f x+m^2):=funext fun x=>by ring
  unfold realVariance
  change _=∫ x,(f x-m)^2 ∂μ
  rw [he]
  have hQ:Integrable (fun x=>f x^2-2*m*f x) μ:=hI2.sub (hI.const_mul (2*m))
  rw [integral_add hQ (integrable_const (m^2)),integral_sub hI2 (hI.const_mul (2*m)),
    integral_const_mul,integral_const]
  simp only [measureReal_univ_eq_one,smul_eq_mul,one_mul]
  change (∫ x,f x^2 ∂μ)-m^2=(∫ x,f x^2 ∂μ)-2*m*m+m^2
  ring

theorem interval_pair_diff {f D:ℝ→ℝ} (hD:Measurable D) {B:ℝ} (hB:0≤B) (hDb:∀ x,|D x|≤B)
    (hder:∀ x,HasDerivAt f (D x) x) {s u:ℝ} (hs:s∈intervalI) (hu:u∈intervalI):
    (f s-f u)^2≤4*(∫ v,D v^2 ∂intervalProb):=by
  let I:=intervalI
  have hA:IntegrableOn D I:=by
    apply (integrableOn_const (C:=B) (by simp [I,intervalI,Real.volume_Icc] : volume I≠∞)).mono'
      hD.aestronglyMeasurable
    exact Eventually.of_forall fun x=>by simpa only [Real.norm_eq_abs] using hDb x
  have hI:IntervalIntegrable D volume s u:=by
    apply (intervalIntegrable_iff).mpr (hA.mono_set _)
    intro x hx
    have H:=uIoc_subset_uIcc hx
    have hi:uIcc s u⊆I:=Set.uIcc_subset_Icc hs hu
    exact hi H
  have H:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>hder x) hI
  have h1:|f s-f u|≤∫ v in I,|D v|:=by
    rw [abs_sub_comm,←H,←Real.norm_eq_abs]
    have h0:=intervalIntegral.norm_integral_le_integral_norm_uIoc (f:=D) (a:=s) (b:=u) (μ:=volume)
    apply h0.trans
    simp only [Real.norm_eq_abs]
    apply setIntegral_mono_set hA.abs (Eventually.of_forall fun x=>abs_nonneg _) ?_
    exact Eventually.of_forall fun x hx=>Set.uIcc_subset_Icc hs hu (uIoc_subset_uIcc hx)
  have h2:∫ v in I,|D v|=2*∫ v,|D v| ∂intervalProb:=by
    rw [intervalProb_integral_eq]
    ring
  have hJ:=probability_Jensen_square (μ:=intervalProb) (continuous_abs.measurable.comp hD) hB (fun x=>by simpa using hDb x)
  change (∫ v,|D v| ∂intervalProb)^2≤∫ v,|D v|^2 ∂intervalProb at hJ
  simp_rw [sq_abs] at hJ
  have hP:0≤∫ v,|D v| ∂intervalProb:=integral_nonneg fun _=>abs_nonneg _
  have h3:=pow_le_pow_left₀ (abs_nonneg _) (h1.trans_eq h2) 2
  rw [sq_abs] at h3
  nlinarith

theorem interval_poincare {f D:ℝ→ℝ} (hf:Measurable f) (hD:Measurable D)
    {M B:ℝ} (hM:0≤M) (hB:0≤B) (hb:∀ x,|f x|≤M) (hDb:∀ x,|D x|≤B)
    (hder:∀ x,HasDerivAt f (D x) x):
    realVariance intervalProb f≤4*(∫ v,D v^2 ∂intervalProb):=by
  rw [realVariance_centered hf hM hb]
  let E:=4*(∫ v,D v^2 ∂intervalProb)
  let m:=∫ y,f y ∂intervalProb
  have hm:=bounded_prob_mean_abs_le (μ:=intervalProb) hf hM hb
  have hA:Integrable (fun x=>(f x-m)^2) intervalProb:=by
    apply bounded_prob_integrable ((hf.sub_const m).pow_const (2:ℕ)) (sq_nonneg (2*M))
    intro x
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by unfold m;linarith [hb x,hm])) 2
  calc
    _≤∫ _x,E ∂intervalProb:=by
      apply integral_mono_ae hA (integrable_const E)
      filter_upwards [intervalProb_ae_mem] with x hx
      have hF:Measurable (fun y=>f x-f y):=measurable_const.sub hf
      have hFb:∀ y,|f x-f y|≤2*M:=fun y=>(abs_sub _ _).trans (by linarith [hb x,hb y])
      have hJ:=probability_Jensen_square (μ:=intervalProb) hF (by positivity) hFb
      rw [integral_sub (integrable_const _) (bounded_prob_integrable hf hM hb),integral_const] at hJ
      simp only [measureReal_univ_eq_one,smul_eq_mul,one_mul] at hJ
      apply hJ.trans
      have hI:=bounded_prob_integrable (μ:=intervalProb) (hF.pow_const (2:ℕ)) (sq_nonneg (2*M))
        (fun y=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hFb y) 2)
      calc
        _≤∫ _y,E ∂intervalProb:=by
          apply integral_mono_ae hI (integrable_const E)
          filter_upwards [intervalProb_ae_mem] with y hy
          exact interval_pair_diff hD hB hDb hder hx hy
        _=_:=by simp
    _=_:=by simp [E]

end
end R248.Actual
