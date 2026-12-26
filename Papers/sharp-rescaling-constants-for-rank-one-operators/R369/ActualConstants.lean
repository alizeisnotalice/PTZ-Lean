import R369.ActualSharpness
namespace R369.Actual
open R248.Actual R356.Actual MeasureTheory Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2300000

lemma gaussNorm_ratio_tendsto:
    Tendsto (fun d:ℕ=>gaussExpectedNorm d/Real.sqrt (d:ℝ)) atTop (𝓝 1):=by
  have hD:Tendsto (fun d:ℕ=>(d:ℝ)/2) atTop atTop:=tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  apply ((R356.gammaRatio_tendsto 1).comp hD).congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with d hd
  have hd0:0<d:=by omega
  change R356.gammaRatio 1 ((d:ℝ)/2)=gaussExpectedNorm d/Real.sqrt (d:ℝ)
  unfold R356.gammaRatio
  rw [gaussExpectedNorm_gamma hd0,Nat.cast_one,←Real.sqrt_eq_rpow,Real.sqrt_div (by positivity:(0:ℝ)≤d)]
  have he:(d:ℝ)/2+1/2=((d:ℝ)+1)/2:=by ring
  rw [he]
  field_simp [(Real.sqrt_pos.mpr (by positivity:0<(d:ℝ))).ne',(Real.sqrt_pos.mpr (by norm_num:0<(2:ℝ))).ne',
    (Real.Gamma_pos_of_pos (by positivity:0<(d:ℝ)/2)).ne']
  ring

lemma realDimensionConstant {p q:ℕ} (hp:0<p) (hq:0<q):
    sharpConstant (realLaw p hp) (realLaw q hq)=
      (gaussExpectedNorm p/Real.sqrt (p:ℝ))*(gaussExpectedNorm q/Real.sqrt (q:ℝ))*R369.KReal:=by
  unfold sharpConstant
  rw [realLaw_mu_formula,realLaw_mu_formula,R369.KReal_eq_inv_cReal_sq]
  field_simp [(gaussExpectedNorm_pos hp).ne',(gaussExpectedNorm_pos hq).ne',R369.cReal_pos.ne',
    (Real.sqrt_pos.mpr (by positivity:0<(p:ℝ))).ne',(Real.sqrt_pos.mpr (by positivity:0<(q:ℝ))).ne']
  ring

lemma complexDimensionConstant {p q:ℕ} (hp:0<p) (hq:0<q):
    sharpConstant (complexLaw p hp) (complexLaw q hq)=
      (gaussExpectedNorm (2*p)/Real.sqrt ((2*p:ℕ):ℝ))*
      (gaussExpectedNorm (2*q)/Real.sqrt ((2*q:ℕ):ℝ))*R369.KComplex:=by
  unfold sharpConstant
  rw [complexLaw_mu_formula,complexLaw_mu_formula,R369.KComplex_eq_inv_cComplex_sq]
  push_cast
  rw [Real.sqrt_mul (by norm_num:0≤(2:ℝ)),Real.sqrt_mul (by norm_num:0≤(2:ℝ))]
  field_simp [(gaussExpectedNorm_pos (by omega:0<2*p)).ne',(gaussExpectedNorm_pos (by omega:0<2*q)).ne',
    R369.cComplex_pos.ne',(Real.sqrt_pos.mpr (by positivity:0<(p:ℝ))).ne',
    (Real.sqrt_pos.mpr (by positivity:0<(q:ℝ))).ne',(Real.sqrt_pos.mpr (by norm_num:0<(2:ℝ))).ne']
  ring

lemma ratio_nonneg_le_one {d:ℕ} (hd:0<d):
    0≤gaussExpectedNorm d/Real.sqrt (d:ℝ) ∧ gaussExpectedNorm d/Real.sqrt (d:ℝ)≤1:=by
  refine ⟨div_nonneg (gaussExpectedNorm_pos hd).le (Real.sqrt_nonneg _),?_⟩
  exact (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr (gaussExpectedNorm_le_sqrt d)

theorem realDimension_le_universal {p q:ℕ} (hp:0<p) (hq:0<q):
    sharpConstant (realLaw p hp) (realLaw q hq)≤R369.KReal:=by
  rw [realDimensionConstant hp hq]
  exact mul_le_of_le_one_left R369.KReal_pos.le
    (mul_le_one₀ (ratio_nonneg_le_one hp).2 (ratio_nonneg_le_one hq).1 (ratio_nonneg_le_one hq).2)

theorem complexDimension_le_universal {p q:ℕ} (hp:0<p) (hq:0<q):
    sharpConstant (complexLaw p hp) (complexLaw q hq)≤R369.KComplex:=by
  rw [complexDimensionConstant hp hq]
  exact mul_le_of_le_one_left R369.KComplex_pos.le
    (mul_le_one₀ (ratio_nonneg_le_one (d:=2*p) (by omega)).2
      (ratio_nonneg_le_one (d:=2*q) (by omega)).1 (ratio_nonneg_le_one (d:=2*q) (by omega)).2)

theorem realSquare_sharp_limit:
    Tendsto (fun n:ℕ=>sharpConstant (realLaw (n+1) (by omega)) (realLaw (n+1) (by omega))) atTop (𝓝 R369.KReal):=by
  have H:=gaussNorm_ratio_tendsto.comp (tendsto_add_atTop_nat 1)
  have hT: Tendsto (fun n:ℕ=>(gaussExpectedNorm (n+1)/Real.sqrt ((n+1:ℕ):ℝ))*(gaussExpectedNorm (n+1)/Real.sqrt ((n+1:ℕ):ℝ))*R369.KReal) atTop (𝓝 R369.KReal):=by simpa only [one_mul] using (H.mul H).mul_const R369.KReal
  exact hT.congr (fun n=>(realDimensionConstant (p:=n+1) (q:=n+1) (by omega) (by omega)).symm)

theorem complexSquare_sharp_limit:
    Tendsto (fun n:ℕ=>sharpConstant (complexLaw (n+1) (by omega)) (complexLaw (n+1) (by omega))) atTop (𝓝 R369.KComplex):=by
  have hD:Tendsto (fun n:ℕ=>2*(n+1)) atTop atTop:=by
    exact tendsto_atTop_mono (show ∀ n:ℕ,id n≤2*(n+1) from fun n=>by change n≤2*(n+1);omega) tendsto_id
  have H:=gaussNorm_ratio_tendsto.comp hD
  have hT: Tendsto (fun n:ℕ=>(gaussExpectedNorm (2*(n+1))/Real.sqrt ((2*(n+1):ℕ):ℝ))*(gaussExpectedNorm (2*(n+1))/Real.sqrt ((2*(n+1):ℕ):ℝ))*R369.KComplex) atTop (𝓝 R369.KComplex):=by simpa only [one_mul] using (H.mul H).mul_const R369.KComplex
  exact hT.congr (fun n=>(complexDimensionConstant (p:=n+1) (q:=n+1) (by omega) (by omega)).symm)

theorem finite_real_universal_sharp {K:ℝ} (hK:0≤K)
    (h:∀ d:ℕ,∀ n l:ℕ,∀ (m:Fin l×Fin n→ℝ) (ψ:Fin l×Fin n→Euc ℝ d) (φ:Fin l×Fin n→Euc ℝ d),
      rescalingCost m ψ φ≤K*uncondNorm m ψ φ):
    R369.KReal≤K:=by
  exact le_of_tendsto' realSquare_sharp_limit (fun n=>sharpConstant_le (by omega) (by omega) _ _ hK (h (n+1)))

theorem finite_complex_universal_sharp {K:ℝ} (hK:0≤K)
    (h:∀ d:ℕ,∀ n l:ℕ,∀ (m:Fin l×Fin n→ℂ) (ψ:Fin l×Fin n→Euc ℂ d) (φ:Fin l×Fin n→Euc ℂ d),
      rescalingCost m ψ φ≤K*uncondNorm m ψ φ):
    R369.KComplex≤K:=by
  exact le_of_tendsto' complexSquare_sharp_limit (fun n=>sharpConstant_le (by omega) (by omega) _ _ hK (h (n+1)))

end
end R369.Actual
