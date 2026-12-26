import R193.ActualThetaAffine
import R193.ActualTheorem11

/-! Exact additional numbered statements in the publicly released v3,
and the identification of its continuous affine-law family with the two
actual model measures used by the geometry theorem. -/
namespace R193
open MeasureTheory Set Real
open scoped ENNReal
noncomputable section

theorem modelMeasure_zero_eq : modelMeasure 0=Actual.exponentialLaw:=by
  rw [modelMeasure_eq_density (θ:=0) le_rfl zero_le_one]
  simp only [thetaSupport,if_true,Actual.exponentialLaw]
  congr 1
  funext w
  simp [thetaPdf,expPdf]

theorem modelMeasure_inv_nat_eq {n:ℕ} (hn:1≤n):
    modelMeasure (1/(n:ℝ))=Actual.simplexLaw n:=by
  letI := Actual.simplexLaw_probability hn
  have hn0:0<(n:ℝ):=by exact_mod_cast hn
  have hθ:0<1/(n:ℝ):=one_div_pos.mpr hn0
  apply Measure.ext_of_Iic
  intro t
  apply (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (modelMeasure (1/(n:ℝ))).real (Iic t)=(Actual.simplexLaw n).real (Iic t)
  rw [Actual.measureReal_Iic_of_survival,Actual.measureReal_Iic_of_survival,
    modelMeasure_survival _ hθ.le,Actual.simplexLaw_survival hn]
  unfold thetaSurv simplexSurv
  by_cases ht:t≤0
  · simp [ht]
  · rw [if_neg ht,if_neg ht,if_neg hθ.ne']
    rw [one_div_one_div, Real.rpow_natCast]
    congr 2
    ring

theorem modelMeasure_affine_actualMoment {θ r t:ℝ} (hθ:0≤θ) (ht:thetaInterior θ t) (hr:0<r):
    affineModelMoment θ r t=
      ∫ w,((1-thetaSurv θ t)*(if w≤t then 1 else 2*w/t-1))^r ∂modelMeasure θ:=by
  have hp:0≤1-thetaSurv θ t:=by
    rw [←modelMeasure_survival θ hθ,←Actual.measureReal_Iic_of_survival]
    exact measureReal_nonneg
  unfold affineModelMoment
  rw [Actual.measureReal_Iic_of_survival,modelMeasure_survival θ hθ t]
  rw [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with w
  have he:envelope 1 t w=(if w≤t then 1 else 2*w/t-1):=by
    unfold envelope
    split_ifs <;> simp [chebT_one]
  rw [←he,Real.mul_rpow hp ((envelope_ge_one (k:=1) (w:=w) ht.1).trans' zero_le_one)]

/-- Exact Proposition 4.1, with the affine formula written directly, using
the genuine survival law and its actual Bochner integral. -/
theorem actual_public_proposition_4_1 {θ r:ℝ} (hθ:0≤θ) (hθ1:θ≤1) (hr:0<r):
    (⨆ t:{t:ℝ // thetaInterior θ t},
      ∫ w,((1-thetaSurv θ t.1)*(if w≤t.1 then 1 else 2*w/t.1-1))^r ∂modelMeasure θ)=
      max 1 ((2:ℝ)^r*(∫ w,w^r ∂modelMeasure θ)):=by
  have he : (fun t:{t:ℝ // thetaInterior θ t} => ∫ w,((1-thetaSurv θ t.1)*(if w≤t.1 then 1 else 2*w/t.1-1))^r ∂modelMeasure θ) =
      fun t => affineModelMoment θ r t.1 := by
    funext t
    exact (modelMeasure_affine_actualMoment hθ t.2 hr).symm
  rw [he]
  exact actual_proposition_4_1 hθ hθ1 hr

end
end R193

namespace R193.Actual
open MeasureTheory Set
open scoped ENNReal
noncomputable section

lemma actual_envelope_tail_all {α:Type*} [MeasurableSpace α]
    (μ:Measure α) [IsProbabilityMeasure μ] (ν:Measure ℝ) [IsProbabilityMeasure ν]
    {Z:α→ℝ} {k:ℕ} (hk:1≤k) {u t:ℝ} (hu:0<u) (ht:0<t)
    (hF:∀ a≥1, μ {x|u*(chebT k).eval a < Z x}≤ν (Ioi ((1+a)*t/2))):
    ∀ b:ℝ, μ {x|b<Z x/u}≤ν {w|b<envelope k t w}:=by
  intro b
  by_cases hb:0<b
  · exact actual_envelope_tail μ ν hk hu ht hF _ hb
  · have he:{w:ℝ|b<envelope k t w}=univ:=by
      ext w
      simp only [mem_setOf_eq,mem_univ,iff_true]
      exact (show b<1 by linarith).trans_le (envelope_ge_one ht)
    rw [he,measure_univ]
    exact (measure_mono (subset_univ _)).trans_eq measure_univ

/-- Lemma 2.1 for any actual log-concave probability and any quantile
satisfying the stated equation, with all real tail thresholds. -/
theorem actual_lemma_2_1_logConcave_at {n:ℕ} (μ:Measure (RealCoords n))
    [IsProbabilityMeasure μ] (hμ:LogConcaveMeasure μ)
    {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (P:VectorPolynomial n V) {k:ℕ} (hk:1≤k) (hP:vpDegreeLE P k)
    {u t:ℝ} (hu:0<u) (ht:0<t)
    (hp:μ.real {x|vpSize P x≤u}=exponentialLaw.real (Iic t)):
    ∀ b:ℝ, μ {x|b<vpSize P x/u}≤exponentialLaw {w|b<envelope k t w}:=
  actual_envelope_tail_all μ exponentialLaw hk hu ht
    (actual_logConcave_polynomial_bridge hμ P hk hP hu t ht hp)

/-- Lemma 2.1 in the normalized convex-body class, at any stated quantile. -/
theorem actual_lemma_2_1_body_at {n:ℕ} (hn:1≤n)
    {K:Set (RealCoords n)} (hK:IsConvexBody K)
    {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (P:VectorPolynomial n V) {k:ℕ} (hk:1≤k) (hP:vpDegreeLE P k)
    {u t:ℝ} (hu:0<u) (ht:0<t)
    (hp:(normalizedVolume K).real {x|vpSize P x≤u}=(simplexLaw n).real (Iic t)):
    ∀ b:ℝ, (normalizedVolume K) {x|b<vpSize P x/u}≤(simplexLaw n) {w|b<envelope k t w}:=by
  letI:=normalizedVolume_probability hK
  letI:=simplexLaw_probability hn
  exact actual_envelope_tail_all (normalizedVolume K) (simplexLaw n) hk hu ht
    (actual_FradeliziBodyBridge n V hn K hK P k hk hP u hu t ht hp)

theorem actual_lemma_2_1_logConcave {n:ℕ} (μ:Measure (RealCoords n))
    [IsProbabilityMeasure μ] (hμ:LogConcaveMeasure μ)
    {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (P:VectorPolynomial n V) {k:ℕ} (hk:1≤k) (hP:vpDegreeLE P k)
    {u:ℝ} (hu:0<u) (hp:μ.real {x|vpSize P x≤u}∈Ioo (0:ℝ) 1):
    ∃ t>0, μ.real {x|vpSize P x≤u}=exponentialLaw.real (Iic t) ∧
      ∀ b:ℝ, μ {x|b<vpSize P x/u}≤exponentialLaw {w|b<envelope k t w}:=by
  obtain ⟨t,ht,hq⟩:=exponentialLaw_quantile hp.1 hp.2
  exact ⟨t,ht,hq.symm,actual_lemma_2_1_logConcave_at μ hμ P hk hP hu ht hq.symm⟩

theorem actual_lemma_2_1_body {n:ℕ} (hn:1≤n)
    {K:Set (RealCoords n)} (hK:IsConvexBody K)
    {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (P:VectorPolynomial n V) {k:ℕ} (hk:1≤k) (hP:vpDegreeLE P k)
    {u:ℝ} (hu:0<u) (hp:(normalizedVolume K).real {x|vpSize P x≤u}∈Ioo (0:ℝ) 1):
    ∃ t>0, (normalizedVolume K).real {x|vpSize P x≤u}=(simplexLaw n).real (Iic t) ∧
      ∀ b:ℝ, (normalizedVolume K) {x|b<vpSize P x/u}≤(simplexLaw n) {w|b<envelope k t w}:=by
  obtain ⟨t,ht,hq⟩:=simplexLaw_quantile hn hp.1 hp.2
  exact ⟨t,ht,hq.symm,actual_lemma_2_1_body_at hn hK P hk hP hu ht hq.symm⟩

end
end R193.Actual
