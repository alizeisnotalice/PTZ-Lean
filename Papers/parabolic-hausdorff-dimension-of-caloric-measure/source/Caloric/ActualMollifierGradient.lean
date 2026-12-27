import Caloric.ActualContactCutoff

/-! Actual spatial derivative L¹ scaling of the normalized
parabolic mollifier and genuine gradient band near the contact set.
Draft. -/
noncomputable section
open scoped Topology InnerProductSpace BigOperators MeasureTheory ENNReal NNReal
namespace Caloric.Actual
open Set Filter Real MeasureTheory Metric

def actualParaUnscaleLinear (n : ℕ) (ε : ℝ) : OrdinaryST n→L[ℝ] OrdinaryST n :=
  (ε⁻¹ • ContinuousLinearMap.fst ℝ (Spatial n) ℝ).prod
    ((ε^2)⁻¹ • ContinuousLinearMap.snd ℝ (Spatial n) ℝ)

theorem actualParaUnscaleLinear_apply {n : ℕ} (ε : ℝ) (z : OrdinaryST n) :
    actualParaUnscaleLinear n ε z=actualParaUnscale ε z := rfl

theorem actualParaUnscaleLinear_spatial {n : ℕ} (ε : ℝ) (e : Spatial n) :
    actualParaUnscaleLinear n ε (e,0)=ε⁻¹ • ((e,0):OrdinaryST n) := by
  ext
  · rfl
  · simp [actualParaUnscaleLinear]

theorem actualMollifier_spatial_partial {n : ℕ} (ε : ℝ) (e : Spatial n) (z : OrdinaryST n) :
    ordinaryPartial (e,0) (actualMollifier n ε) z=
      (ε^(n+2))⁻¹*ε⁻¹*ordinaryPartial (e,0) (actualBaseMollifier n) (actualParaUnscale ε z) := by
  have hb := ((actualBaseMollifier_contDiff n).differentiable (by norm_num)
    (actualParaUnscale ε z)).hasFDerivAt
  have hu : HasFDerivAt (@actualParaUnscale n ε) (actualParaUnscaleLinear n ε) z :=
    (actualParaUnscaleLinear n ε).hasFDerivAt
  have h := (hb.comp z hu).const_mul ((ε^(n+2))⁻¹)
  unfold ordinaryPartial
  rw [show fderiv ℝ (actualMollifier n ε) z=_ from h.fderiv,
    ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    actualParaUnscaleLinear_spatial,map_smul,smul_eq_mul]
  ring

def baseDerivativeL1 (n : ℕ) (e : Spatial n) :=
  ∫ z,|ordinaryPartial (e,0) (actualBaseMollifier n) z|

theorem baseDerivativeL1_nonneg (n : ℕ) (e : Spatial n) :
    0≤baseDerivativeL1 n e := integral_nonneg (fun _=>abs_nonneg _)

theorem mollifier_spatial_derivative_L1 {n : ℕ} {ε : ℝ} (hε : 0<ε) (e : Spatial n) :
    (∫ z,|ordinaryPartial (e,0) (actualMollifier n ε) z|)=
      ε⁻¹*baseDerivativeL1 n e := by
  let q (z : OrdinaryST n) := |ordinaryPartial (e,0) (actualBaseMollifier n) z|
  have hq : Continuous q := (ordinaryPartial_continuous _
    ((actualBaseMollifier_contDiff n).of_le (by norm_num))).abs
  have hu : Measurable (@actualParaUnscale n ε) := by unfold actualParaUnscale;fun_prop
  have he : (fun z=>|ordinaryPartial (e,0) (actualMollifier n ε) z|)=
    (fun z=>((ε^(n+2))⁻¹*ε⁻¹)*q (actualParaUnscale ε z)) := by
      funext z
      rw [actualMollifier_spatial_partial,abs_mul,abs_of_nonneg (by positivity)]
  rw [he,integral_const_mul,←integral_map hu.aemeasurable hq.measurable.aestronglyMeasurable,
    actualParaUnscale_map_volume hε,integral_smul_measure,ENNReal.toReal_ofReal (pow_nonneg hε.le _),smul_eq_mul]
  unfold baseDerivativeL1 q
  field_simp [hε.ne']

theorem actualMollifier_derivative_integrable {n : ℕ} {ε : ℝ} (hε : 0<ε) (e : Spatial n) :
    Integrable (ordinaryPartial (e,0) (actualMollifier n ε)) :=
  (ordinaryPartial_continuous _ ((actualMollifier_contDiff n ε).of_le (by norm_num))).integrable_of_hasCompactSupport (ordinaryPartial_compact (actualMollifier_compact hε) _)

theorem actualMollifier_derivative_support {n : ℕ} {ε : ℝ} (hε : 0<ε)
    (e : Spatial n) {z : OrdinaryST n} (hz : ordinaryPartial (e,0) (actualMollifier n ε) z≠0) :
    parabolicRadius z.1 z.2≤ε := by
  have hs : tsupport (actualMollifier n ε)⊆{z : OrdinaryST n | parabolicRadius z.1 z.2≤ε} := by
    have hc : IsClosed {z : OrdinaryST n | parabolicRadius z.1 z.2≤ε} :=
      isClosed_le (by unfold parabolicRadius;fun_prop) continuous_const
    refine closure_minimal ?_ hc
    intro z hz
    have h := actualMollifier_support_radius hε hz
    exact max_le h.1.le ((sqrt_le_sqrt h.2.le).trans_eq (sqrt_sq hε.le))
  exact hs (by by_contra hn;exact hz (ordinaryPartial_zero_off_tsupport hn _))

theorem ordinary_integral_reflect_shift {n : ℕ} (q : OrdinaryST n→ℝ) (z : OrdinaryST n) :
    (∫ y,q (z-y))=∫ y,q y := by
  letI : (volume : Measure (OrdinaryST n)).IsAddHaarMeasure := by
    change ((volume : Measure (Spatial n)).prod (volume : Measure ℝ)).IsAddHaarMeasure
    infer_instance
  letI : (volume : Measure (OrdinaryST n)).IsNegInvariant := ⟨by
    rw [Measure.neg_def]
    simpa [neg_one_smul,abs_inv,abs_neg_one_pow] using Measure.map_addHaar_smul
      (volume : Measure (OrdinaryST n)) (r:=(-1:ℝ)) (by norm_num)⟩
  exact integral_sub_left_eq_self q volume z

theorem actualSmoothV_spatial_partial_band {n : ℕ} (μ : Measure (SpaceTime n))
    {ε α C : ℝ} (hε : 0<ε) (hC : 0≤C)
    (hG : LocallyIntegrable (ordinaryGreen μ) volume)
    (hGpos : ∀ z,0≤ordinaryGreen μ z)
    (z₀ : SpaceTime n) (z : OrdinaryST n) (hd : dist (paraMake z) z₀<ε)
    (hGreen : ∀ w∈ball z₀ (2*ε),ordinaryGreen μ (paraValue w)≤C*(2*ε)^α)
    (e : Spatial n) :
    |ordinaryPartial (e,0) (actualSmoothV μ ε) z|≤
      (C*(2:ℝ)^α*baseDerivativeL1 n e)*ε^(α-1) := by
  let φ := actualMollifier n ε
  let dφ := ordinaryPartial (e,0) φ
  let g := ordinaryGreen μ
  let v := scalarPhysicalConvolution g φ
  have hφ : ContDiff ℝ 1 φ := (actualMollifier_contDiff n ε).of_le (by norm_num)
  have hφc := actualMollifier_compact (n:=n) hε
  have hv : ContDiff ℝ 1 v := hφc.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hG hφ
  have hEq : ordinaryPartial (e,0) (actualSmoothV μ ε) z=
      scalarPhysicalConvolution g dφ z := by
    change ordinaryPartial (e,0) (fun w=>v w+ε^4) z=_
    rw [ordinaryPartial_add_const (hv.differentiable (by norm_num) z),
      ordinaryPartial_convolution hG hφ hφc]
  have hdψ : Continuous dφ := ordinaryPartial_continuous _ hφ
  have hdψc : HasCompactSupport dφ := ordinaryPartial_compact hφc _
  have hi : Integrable (fun y=>g y*dφ (z-y)) :=
    scalarPhysicalConvolution_integrable hG hdψ hdψc z
  have hj : Integrable (fun y=>dφ (z-y)) := by
    have hc : Continuous (fun y : OrdinaryST n=>dφ (z-y)) :=
      hdψ.comp (continuous_const.sub continuous_id)
    exact hc.integrable_of_hasCompactSupport (hdψc.comp_homeomorph (Homeomorph.subLeft z))
  have hpoint (y : OrdinaryST n) :
      ‖g y*dφ (z-y)‖≤(C*(2*ε)^α)*|dφ (z-y)| := by
    by_cases hy:dφ (z-y)=0
    · simp [hy]
    · have hR := actualMollifier_derivative_support hε e hy
      have hdist : dist (paraMake z) (paraMake y)≤ε := by
        rw [parabolic_dist]
        exact hR
      have h := dist_triangle (paraMake y) (paraMake z) z₀
      rw [dist_comm (paraMake y) (paraMake z)] at h
      have H := hGreen (paraMake y) (by change dist (paraMake y) z₀<2*ε;linarith)
      have hg' : g y≤C*(2*ε)^α := by simpa [g] using H
      rw [norm_mul,Real.norm_of_nonneg (hGpos _),Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hg' (abs_nonneg _)
  rw [hEq]
  unfold scalarPhysicalConvolution
  calc
    _=‖∫ y,g y*dφ (z-y)‖ := (Real.norm_eq_abs _).symm
    _≤∫ y,‖g y*dφ (z-y)‖ := norm_integral_le_integral_norm _
    _≤∫ y,(C*(2*ε)^α)*|dφ (z-y)| :=
      integral_mono hi.norm (hj.abs.const_mul _) hpoint
    _=(C*(2*ε)^α)*(∫ y,|dφ y|) := by
      rw [integral_const_mul,ordinary_integral_reflect_shift (fun y=>|dφ y|) z]
    _=(C*(2*ε)^α)*(ε⁻¹*baseDerivativeL1 n e) := by rw [mollifier_spatial_derivative_L1 hε e]
    _=_ := by
      rw [Real.mul_rpow (by norm_num) hε.le]
      have he : ε⁻¹=ε^(-1:ℝ) := by rw [Real.rpow_neg hε.le,Real.rpow_one]
      rw [he]
      calc
        _=(C*(2:ℝ)^α*baseDerivativeL1 n e)*(ε^α*ε^(-1:ℝ)) := by ring
        _=_ := by rw [←Real.rpow_add hε,sub_eq_add_neg]

theorem actualSmoothV_gradientSq_band {n : ℕ} (μ : Measure (SpaceTime n))
    {ε α C : ℝ} (hε : 0<ε) (hC : 0≤C)
    (hG : LocallyIntegrable (ordinaryGreen μ) volume)
    (hGpos : ∀ z,0≤ordinaryGreen μ z)
    (z₀ : SpaceTime n) (z : OrdinaryST n) (hd : dist (paraMake z) z₀<ε)
    (hGreen : ∀ w∈ball z₀ (2*ε),ordinaryGreen μ (paraValue w)≤C*(2*ε)^α) :
    physGradientSq (actualSmoothV μ ε) z≤
      (∑ i : Fin n,(C*(2:ℝ)^α*baseDerivativeL1 n ((EuclideanSpace.basisFun (Fin n) ℝ) i))^2)*
        (ε^(α-1))^2 := by
  unfold physGradientSq physSpaceDir
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have h := actualSmoothV_spatial_partial_band μ hε hC hG hGpos z₀ z hd hGreen
    ((EuclideanSpace.basisFun (Fin n) ℝ) i)
  have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow] at hs
  exact hs

end Caloric.Actual
