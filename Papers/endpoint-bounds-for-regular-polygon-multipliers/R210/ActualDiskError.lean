import R210.ActualDiskDifference
import R248.ActualFourierCompat
namespace R210.Actual
open MeasureTheory Set Filter Metric Complex
open scoped ENNReal Classical FourierTransform RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2000000

/-- The actual disc–polygon Fourier operator error on any L¹∩L² input,
uniformly at every physical point and every rotation. -/
theorem actual_disk_polygon_error {N:ℕ} (hN:3≤N) (α:ℝ)
    (f:Plane→ℂ) (hf1:Integrable f) (hf2:MemLp f 2 volume) (x:Plane):
    ‖pointwiseT diskSymbol (hf2.toLp f) x-pointwiseT (polygonSymbol N α) (hf2.toLp f) x‖≤
      (Real.pi^3/(N:ℝ)^2)*(∫ y,‖f y‖):=by
  let D:=closedBall (0:Plane) 1\polygon N α
  have hDm:MeasurableSet D:=measurableSet_closedBall.diff (polygon_closed N α).measurableSet
  have hDfinite:volume D≠⊤:=ne_top_of_le_ne_top (isCompact_closedBall (0:Plane) 1).measure_ne_top (measure_mono diff_subset)
  let g:=hf2.toLp f
  have hF:𝓕 f=ᵐ[volume] F g:=R248.Actual.actualFourier_forward_ae hf1 hf2
  have hBound:∀ ξ,‖𝓕 f ξ‖≤∫ y,‖f y‖:=by
    intro ξ
    rw [Real.fourierIntegral_eq']
    apply norm_integral_le_of_norm_le hf1.norm
    filter_upwards with y
    simp [norm_smul,Complex.norm_exp]
  have hK:Integrable (D.indicator (fun _=>(∫ y,‖f y‖))):=
    (integrableOn_const hDfinite).integrable_indicator hDm
  have hP:CompactFrequency diskSymbol:=⟨1,fun ξ hξ=>by change (closedBall (0:Plane) 1).indicator (fun _=>(1:ℂ)) ξ=0;exact indicator_of_notMem hξ _⟩
  let E:Plane→ℂ:=fun ξ=>Complex.exp (↑(2*Real.pi*inner ℝ ξ x)*Complex.I)
  have hE:Measurable E:=by unfold E;fun_prop
  have hEn:∀ ξ,‖E ξ‖≤1:=by intro ξ;unfold E;rw [Complex.norm_exp];simp
  have hI (m:Symbol) (hm:CompactFrequency m):Integrable (fun ξ=>E ξ*(m ξ*F g ξ)):=
    (compact_frequency_integrable m hm g).bdd_mul hE.aestronglyMeasurable ⟨1,hEn⟩
  unfold pointwiseT
  simp_rw [Real.fourierIntegralInv_eq',smul_eq_mul]
  change ‖(∫ ξ,E ξ*(diskSymbol ξ*F g ξ))-(∫ ξ,E ξ*(polygonSymbol N α ξ*F g ξ))‖≤_
  rw [←integral_sub (hI diskSymbol hP) (hI (polygonSymbol N α) (polygonSymbol_compact hN α))]
  have H:‖∫ ξ,E ξ*(diskSymbol ξ*F g ξ)-E ξ*(polygonSymbol N α ξ*F g ξ)‖≤
      ∫ ξ,D.indicator (fun _=>∫ y,‖f y‖) ξ:=by
    apply norm_integral_le_of_norm_le hK
    filter_upwards [hF] with ξ hξ
    rw [show E ξ*(diskSymbol ξ*F g ξ)-E ξ*(polygonSymbol N α ξ*F g ξ)=E ξ*((diskSymbol ξ-polygonSymbol N α ξ)*F g ξ) by ring,
      disk_polygon_difference_fn hN α]
    change ‖E ξ*(D.indicator (fun _=>(1:ℂ)) ξ*F g ξ)‖≤_
    by_cases h:ξ∈D
    · rw [indicator_of_mem h,indicator_of_mem h,one_mul,norm_mul,←hξ]
      exact (mul_le_mul_of_nonneg_right (hEn ξ) (norm_nonneg _)).trans (by simpa using hBound ξ)
    · simp [h]
  refine H.trans ?_
  rw [integral_indicator hDm,integral_const,Measure.real,Measure.restrict_apply_univ,smul_eq_mul]
  have hV:=ENNReal.toReal_mono (ENNReal.ofReal_ne_top) (disk_polygon_diff_volume hN α)
  rw [ENNReal.toReal_ofReal (by positivity)] at hV
  exact mul_le_mul_of_nonneg_right hV (integral_nonneg (fun _=>norm_nonneg _))

end
end R210.Actual
