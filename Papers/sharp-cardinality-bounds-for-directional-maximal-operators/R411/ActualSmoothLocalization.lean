import R411.PositiveBandlimitedKernel
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace FourierTransform SchwartzMap Classical
noncomputable section
set_option maxHeartbeats 1600000

def actualTailCoords {d : ℕ} (ξ : DVec (d+1)) : DVec d :=
  (EuclideanSpace.equiv (Fin d) ℝ).symm (fun j=>ξ j.succ)

lemma actualChartFrequency_tail {d : ℕ} (ξ : DVec (d+1)) :
    actualChartFrequency (ξ 0) (actualTailCoords ξ)=ξ := by
  apply (EuclideanSpace.equiv (Fin (d+1)) ℝ).injective
  funext i
  refine Fin.cases ?_ (fun j=>?_) i
  · rfl
  · rfl

lemma actualChartVec_coord {d : ℕ} (y : DVec d) :
    chartVec (fun j=>y j)=(fun i=>actualChartDirection y i) := rfl

lemma actual_dotP_eq_inner {n : ℕ} (ξ v : DVec n) :
    dotP (fun i=>ξ i) (fun i=>v i)=inner ℝ ξ v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotP,dotProduct,mul_comm]

lemma actualCrossMask_pos_smul {d : ℕ} (C : Set (DVec d)) (c : ℝ) (hc : 0<c)
    (ξ : DVec (d+1)) : c•ξ∈actualCrossMask C↔ξ∈actualCrossMask C := by
  constructor
  · rintro ⟨y,hy,z,hz,hyneg,hzpos⟩
    rw [actualChartEval_eq_inner,real_inner_smul_left] at hyneg hzpos
    exact ⟨y,hy,z,hz,by rw [actualChartEval_eq_inner]; exact neg_of_mul_neg_right hyneg hc.le,
      by rw [actualChartEval_eq_inner]; exact pos_of_mul_pos_right hzpos hc.le⟩
  · rintro ⟨y,hy,z,hz,hyneg,hzpos⟩
    rw [actualChartEval_eq_inner] at hyneg hzpos
    exact ⟨y,hy,z,hz,by rw [actualChartEval_eq_inner,real_inner_smul_left]; exact mul_neg_of_pos_of_neg hc hyneg,
      by rw [actualChartEval_eq_inner,real_inner_smul_left]; exact mul_pos hc hzpos⟩

/-- The actual paper high cone lies in the actual interior-crossing mask
at every nonzero Fourier frequency, not only unit frequencies. -/
theorem actualHighCone_cross_all {d : ℕ} {C : Set (DVec d)} {y : DVec d}
    {s δ : ℝ} (hy : ∀ j,|y j|≤2) (hδ0 : 0<δ) (hδ1 : δ≤1)
    (hδs : δ≤s) (hball : Metric.ball y s⊆interior C)
    (ξ : DVec (d+1)) (hξ : ξ≠0)
    (h : |inner ℝ ξ (actualChartDirection y)|≤coneEps d*δ*‖actualChartDirection y‖*‖ξ‖) :
    ξ∈actualCrossMask C := by
  let c := ‖ξ‖⁻¹
  have hc : 0<c := inv_pos.mpr (norm_pos_iff.mpr hξ)
  let η := c•ξ
  have hη : ‖η‖=1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)
  have hH : |inner ℝ η (actualChartDirection y)|≤coneEps d*δ*‖actualChartDirection y‖*‖η‖ := by
    rw [hη,mul_one]
    change |inner ℝ (c•ξ) (actualChartDirection y)|≤_
    rw [real_inner_smul_left,abs_mul,abs_of_pos hc]
    calc
      _ ≤ c*(coneEps d*δ*‖actualChartDirection y‖*‖ξ‖) := mul_le_mul_of_nonneg_left h hc.le
      _ = _ := by
        have H : c*‖ξ‖=1 := inv_mul_cancel₀ (norm_ne_zero_iff.mpr hξ)
        calc
          _ = (c*‖ξ‖)*(coneEps d*δ*‖actualChartDirection y‖) := by ring
          _ = _ := by rw [H,one_mul]
  let a := η 0
  let ζ := actualTailCoords η
  have hunit : a^2+normSq (fun i=>ζ i)=1 := by
    have H := eucNorm_sq (fun i=>η i)
    rw [eucNorm_eq_actual η,hη,one_pow] at H
    calc
      _ = normSq (fun i=>η i) := by
        unfold normSq dotP a ζ actualTailCoords
        rw [Fin.sum_univ_succ]
        simp [pow_two]
      _ = 1 := H.symm
  have hηcoords : Fin.cons a (fun j=>ζ j)=(fun i=>η i) := by
    funext i
    refine Fin.cases rfl (fun j=>rfl) i
  have hcone : inHighCone (fun j=>y j) δ (Fin.cons a (fun j=>ζ j)) := by
    unfold inHighCone
    rw [hηcoords,actualChartVec_coord,actual_dotP_eq_inner,eucNorm_eq_actual,eucNorm_eq_actual]
    exact hH
  have H := actual_highCone_cross hy hδ0 hδ1 hδs hball hunit hcone
  rw [show actualChartFrequency a ζ=η from actualChartFrequency_tail η] at H
  exact (actualCrossMask_pos_smul C c hc ξ).mp H

/-- Actual smooth multiplier, with genuine bandlimited Schwartz Fourier
transform from the paper's chosen positive kernel. -/
def actualSmoothSymbol {n : ℕ} (P : ActualPositiveBandlimitedKernel) (v : DVec n) (r : ℝ) : ActualSymbol n where
  m ξ := 𝓕 (P.ψ:ℝ→ℂ) (r*inner ℝ ξ v)
  C := SchwartzMap.seminorm ℝ 0 0 (SchwartzMap.fourierTransformCLM ℂ P.ψ)
  measurable := (SchwartzMap.fourierTransformCLM ℂ P.ψ).continuous.measurable.comp (by fun_prop)
  bound ξ := SchwartzMap.norm_le_seminorm ℝ (SchwartzMap.fourierTransformCLM ℂ P.ψ) _

/-- True radial low cutoff: value one on the closed unit ball and bounded
measurable smooth scalar profile. Its actual existence is elementary. -/
structure ActualLowCutoff where
  χ : ℝ→ℂ
  measurable : Measurable χ
  bound : ∀ t,‖χ t‖≤1
  one : ∀ t≤1,0≤t→χ t=1

def actualSmoothLowSymbol {d : ℕ} (P : ActualPositiveBandlimitedKernel) (χ : ActualLowCutoff)
    (y : DVec d) (r δ : ℝ) : ActualSymbol (d+1) where
  m ξ := (actualSmoothSymbol P (actualChartDirection y) r).m ξ *
    χ.χ (r*(coneEps d*δ*‖actualChartDirection y‖*‖ξ‖))
  C := (actualSmoothSymbol P (actualChartDirection y) r).C
  measurable := (actualSmoothSymbol P (actualChartDirection y) r).measurable.mul (χ.measurable.comp (by fun_prop))
  bound ξ := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right ((actualSmoothSymbol P (actualChartDirection y) r).bound ξ) (norm_nonneg _)).trans
      (mul_le_of_le_one_right (actualSmoothSymbol P (actualChartDirection y) r).C_nonneg (χ.bound _))

/-- Exact genuine smooth-average multiplier identity off the real cell
crossing mask. Zero frequency is handled separately, not falsely claimed
to cross an interior. -/
theorem actualSmoothLow_off_cross {d : ℕ} (P : ActualPositiveBandlimitedKernel) (χ : ActualLowCutoff)
    {C : Set (DVec d)} {y : DVec d} {r δ s : ℝ} (hr : 0<r)
    (hy : ∀ j,|y j|≤2) (hδ0 : 0<δ) (hδ1 : δ≤1) (hδs : δ≤s)
    (hball : Metric.ball y s⊆interior C) (ξ : DVec (d+1))
    (hξ : ξ∉actualCrossMask C) :
    (actualSmoothSymbol P (actualChartDirection y) r).m ξ=(actualSmoothLowSymbol P χ y r δ).m ξ := by
  let v := actualChartDirection y
  have harg : 0≤r*(coneEps d*δ*‖v‖*‖ξ‖) := by
    exact mul_nonneg hr.le (mul_nonneg (mul_nonneg (mul_nonneg (coneEps_pos d).le hδ0.le) (norm_nonneg _)) (norm_nonneg _))
  by_cases H : r*(coneEps d*δ*‖v‖*‖ξ‖)≤1
  · change _=_*χ.χ (r*(coneEps d*δ*‖v‖*‖ξ‖))
    rw [χ.one _ H harg,mul_one]
  have hne : ξ≠0 := by intro he; apply H; simp [he]
  have hLarge : 1 < |r*inner ℝ ξ v| := by
    by_contra HH
    push_neg at HH
    apply hξ
    apply actualHighCone_cross_all hy hδ0 hδ1 hδs hball ξ hne
    rw [abs_mul,abs_of_pos hr] at HH
    exact le_of_mul_le_mul_left (HH.trans (le_of_lt (lt_of_not_ge H))) hr
  change 𝓕 (P.ψ:ℝ→ℂ) (r*inner ℝ ξ v)=
    𝓕 (P.ψ:ℝ→ℂ) (r*inner ℝ ξ v)*χ.χ (r*(coneEps d*δ*‖v‖*‖ξ‖))
  rw [P.bandlimit _ hLarge,zero_mul]

end
end R411
