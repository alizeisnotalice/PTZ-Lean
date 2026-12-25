import R356.ActualGaussianTail
import R356.ActualScalarUpper
namespace R356.Actual
open R248.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal InnerProductSpace RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2200000

def goodGaussian {d k n:ℕ} [Fact (0 < d)] (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k)):Set (Space n):=
  {g|gaussianAbsMean/2 ≤ randomL1 b g}

lemma goodGaussian_measurable {d k n:ℕ} [Fact (0 < d)] (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k)):
    MeasurableSet (goodGaussian b):=measurableSet_le measurable_const (randomL1_measurable b)

lemma goodGaussian_lower {d k n:ℕ} [Fact (0 < d)] (hd:2 ≤ d)
    (b:OrthonormalBasis (Fin n) ℝ (sphereHarmonicImage d k)):
    gaussianAbsMean^2/16≤(gaussCoeff n).real (goodGaussian b):=by
  letI:=gaussCoeff_probability n
  letI : IsProbabilityMeasure (sphereProb d) := sphereProb_probability (d:=d) Fact.out
  letI : IsFiniteMeasure (sphereProb d) := ⟨by rw [sphereProb_univ (d:=d) Fact.out];exact ENNReal.one_lt_top⟩
  letI : SigmaFinite (sphereProb d) := IsFiniteMeasure.toSigmaFinite _
  letI : SFinite (sphereProb d) := by infer_instance
  let X:=randomL1 b
  let m:=gaussianAbsMean
  let B:=4/m
  have hm:0 < m :=gaussianAbsMean_pos
  have hB:0 < B :=by unfold B;positivity
  have hXn (g:Space n):0 ≤ X g:=randomL1_nonneg b g
  have hI:Integrable X (gaussCoeff n):=(randomL1_prod_integrable hd b).integral_prod_left
  have hEY:Integrable (randomL2sq b) (gaussCoeff n):=(randomL2_prod_integrable hd b).integral_prod_left
  have hSq (g:Space n):X g^2 ≤ randomL2sq b g:=sphere_l1_sq_le_l2 Fact.out
    ((randomHarmonic_harmonic b g).1.smooth.continuous.comp continuous_subtype_val)
  have hX2:Integrable (fun g=> X g^2) (gaussCoeff n):=
    hEY.mono' ((randomL1_measurable b).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall (fun g=> by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact hSq g))
  have hEX2:(∫ g,X g^2 ∂gaussCoeff n) ≤ 1:=
    (integral_mono hX2 hEY hSq).trans_eq (randomL2_expectation hd b)
  let S:=goodGaussian b
  have hPoint (g:Space n):X g ≤ m/2+B*S.indicator (fun _=> 1) g+X g^2/B:=by
    by_cases hS:g∈S
    · rw [indicator_of_mem hS,mul_one]
      have h:=sq_nonneg (X g-B/2)
      have h':0 ≤ X g^2-B*X g+B^2:=by nlinarith [sq_nonneg B]
      have h'' : X g-B ≤ X g^2/B:=(le_div_iff₀ hB).mpr (by nlinarith)
      linarith
    · rw [indicator_of_notMem hS,mul_zero,add_zero]
      have hn:X g < m/2:=lt_of_not_ge hS
      exact hn.le.trans (le_add_of_nonneg_right (by positivity))
  let J0:=fun _:Space n=>m/2
  let J1:=fun g:Space n=>B*S.indicator (fun _=>1) g
  let J2:=fun g:Space n=>X g^2/B
  have hJ0:Integrable J0 (gaussCoeff n):=integrable_const _
  have hJ1:Integrable J1 (gaussCoeff n):=((integrable_const (1:ℝ)).indicator (goodGaussian_measurable b)).const_mul B
  have hJ2:Integrable J2 (gaussCoeff n):=hX2.div_const B
  have H:=integral_mono hI ((hJ0.add hJ1).add hJ2) (show ∀ g,X g≤(J0+J1+J2) g from hPoint)
  change (∫ x,X x ∂gaussCoeff n)≤∫ x,(J0+J1) x+J2 x ∂gaussCoeff n at H
  rw [integral_add (hJ0.add hJ1) hJ2] at H
  change (∫ x,X x ∂gaussCoeff n)≤(∫ x,J0 x+J1 x ∂gaussCoeff n)+(∫ x,J2 x ∂gaussCoeff n) at H
  rw [integral_add hJ0 hJ1] at H
  unfold J0 J1 J2 at H
  rw [integral_const,integral_const_mul,integral_indicator (goodGaussian_measurable b),setIntegral_const] at H
  have hDiv:(∫ x,X x^2/B ∂gaussCoeff n)=(∫ x,X x^2 ∂gaussCoeff n)/B:=by
    simp_rw [div_eq_mul_inv,integral_mul_const]
  rw [hDiv] at H
  have hMean:(∫ g,X g ∂gaussCoeff n)=m:=randomL1_expectation hd b
  rw [hMean] at H
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul,smul_eq_mul,mul_one,one_mul] at H
  have H':m ≤ m/2+B*(gaussCoeff n).real S+1/B:=H.trans (by
    apply add_le_add_left
    exact div_le_div_of_nonneg_right hEX2 hB.le)
  have hInv:1/B=m/4:=by unfold B;field_simp [hm.ne']
  rw [hInv] at H'
  have hL:m/4 ≤ B*(gaussCoeff n).real S:=by linarith
  -- finish using B=4/m
  have hEq:m^2/16*B=m/4:=by unfold B;field_simp [hm.ne'];ring
  apply (mul_le_mul_right hB).mp
  rw [hEq]
  simpa [mul_comm] using hL

end
end R356.Actual
