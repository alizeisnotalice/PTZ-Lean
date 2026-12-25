import R411.HilbertAbelLimit
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

def abelApproxSymbol {n : ℕ} (v : DVec n) (j : ℕ) : ActualSymbol n :=
  lineConvSymbol v (abelKernel (abelDelta j) (abelDelta j))
    (abelKernel_integrable _ _ (abelDelta_pos j) (abelDelta_pos j))

lemma abelApproxSymbol_limit {n : ℕ} (v ξ : DVec n) :
    Tendsto (fun j => (abelApproxSymbol v j).m ξ) atTop
      (nhds ((actualHilbertSymbol v).m ξ)) := by
  change Tendsto (fun j=>𝓕 (abelKernel (abelDelta j) (abelDelta j)) (inner ℝ v ξ)) atTop
    (nhds (-Complex.I*(if inner ℝ ξ v < 0 then -1 else if 0 < inner ℝ ξ v then 1 else 0)))
  rw [real_inner_comm v ξ]
  exact abelKernel_fourier_tendsto (inner ℝ v ξ)

lemma abelApproxSymbol_bound {n : ℕ} (v ξ : DVec n) (j : ℕ) :
    ‖(abelApproxSymbol v j).m ξ‖≤1+4*‖v‖*‖ξ‖ := by
  have H := abelKernel_fourier_bound (inner ℝ v ξ) j
  exact H.trans (by nlinarith [abs_real_inner_le_norm v ξ])

def actualAbelLp {n : ℕ} (v : DVec n) (f : 𝓢(DVec n,ℂ)) (j : ℕ) : ActualL2 n :=
  (actualLineConv_memLp v
    (abelKernel_integrable _ _ (abelDelta_pos j) (abelDelta_pos j))
    (abelKernel_measurable _ _) f).toLp
    (actualLineConv v (abelKernel (abelDelta j) (abelDelta j)) f)

lemma actualAbelLp_eq_multiplier {n : ℕ} (v : DVec n) (f : 𝓢(DVec n,ℂ)) (j : ℕ) :
    actualAbelLp v f j=actualFourierMultiplier (abelApproxSymbol v j) (schwartzEmbed n f) :=
  actualLineConv_eq_multiplier v (abelKernel_integrable _ _ (abelDelta_pos j) (abelDelta_pos j)) (abelKernel_measurable _ _) f

lemma actualAbelLp_ae {n : ℕ} (v : DVec n) (f : 𝓢(DVec n,ℂ)) (j : ℕ) :
    (actualAbelLp v f j : DVec n→ℂ)=ᵐ[volume] actualLineConv v (abelKernel (abelDelta j) (abelDelta j)) f :=
  (actualLineConv_memLp v (abelKernel_integrable _ _ (abelDelta_pos j) (abelDelta_pos j))
    (abelKernel_measurable _ _) f).coeFn_toLp

lemma actualL2_norm_sq_integral {n : ℕ} (u : ActualL2 n) :
    ‖u‖^2=∫ x, ‖u x‖^2 := by
  have H := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) u
  rw [L2.inner_def] at H
  simp only [inner_self_eq_norm_sq_to_K] at H
  change (∫ x, ((‖u x‖:ℝ):ℂ)^2) = ((‖u‖:ℝ):ℂ)^2 at H
  simp_rw [← Complex.ofReal_pow, integral_complex_ofReal] at H
  exact_mod_cast H.symm

lemma abel_symbol_difference_limit {n : ℕ} (v : DVec n) (F : 𝓢(DVec n,ℂ)) :
    Tendsto (fun j : ℕ=> ∫ ξ, ‖((abelApproxSymbol v j).m ξ-(actualHilbertSymbol v).m ξ)*F ξ‖^2)
      atTop (nhds 0) := by
  let S := SchwartzMap.seminorm ℝ 0 0 F
  let g : DVec n→ℝ := fun ξ=>(8+32*‖v‖^2*‖ξ‖^2)*S*‖F ξ‖
  have hg : Integrable g := by
    have H := (F.integrable.norm.const_mul (8*S)).add
      ((F.integrable_pow_mul volume 2).const_mul (32*‖v‖^2*S))
    convert H using 1
    funext ξ
    simp [g]
    ring
  have hD : Tendsto (fun j : ℕ=> ∫ ξ, ‖((abelApproxSymbol v j).m ξ-(actualHilbertSymbol v).m ξ)*F ξ‖^2)
      atTop (nhds (∫ _ : DVec n, (0:ℝ))) := by
    apply tendsto_integral_of_dominated_convergence g
    · intro j
      exact (((abelApproxSymbol v j).measurable.sub (actualHilbertSymbol v).measurable).mul
        F.continuous.measurable).norm.pow_const 2 |>.aestronglyMeasurable
    · exact hg
    · intro j
      filter_upwards with ξ
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),norm_mul,mul_pow]
      have H : ‖(abelApproxSymbol v j).m ξ-(actualHilbertSymbol v).m ξ‖≤2+4*‖v‖*‖ξ‖ := by
        exact (norm_sub_le _ _).trans (by
          have h1 := abelApproxSymbol_bound v ξ j
          have h2 := (actualHilbertSymbol v).bound ξ
          change ‖(actualHilbertSymbol v).m ξ‖≤1 at h2
          linarith)
      have H2 : ‖(abelApproxSymbol v j).m ξ-(actualHilbertSymbol v).m ξ‖^2≤
          8+32*‖v‖^2*‖ξ‖^2 := by
        calc _ ≤ (2+4*‖v‖*‖ξ‖)^2 := by gcongr
             _ ≤ _ := by nlinarith [sq_nonneg (2-4*‖v‖*‖ξ‖)]
      have HF := SchwartzMap.norm_le_seminorm ℝ F ξ
      change ‖F ξ‖≤S at HF
      have HF2 : ‖F ξ‖^2≤S*‖F ξ‖ := by rw [pow_two]; exact mul_le_mul_of_nonneg_right HF (norm_nonneg _)
      calc
        _ ≤ (8+32*‖v‖^2*‖ξ‖^2)*(S*‖F ξ‖) := mul_le_mul H2 HF2 (sq_nonneg _) (by positivity)
        _ = g ξ := by unfold g; ring
    · filter_upwards with ξ
      have H := (((abelApproxSymbol_limit v ξ).sub (tendsto_const_nhds (x:=(actualHilbertSymbol v).m ξ))).mul (tendsto_const_nhds (x:=F ξ))).norm.pow 2
      simpa using H
  simpa using hD

lemma actualAbelLp_norm_sq_error {n : ℕ} (v : DVec n) (f : 𝓢(DVec n,ℂ)) (j : ℕ) :
    ‖actualAbelLp v f j-actualFourierMultiplier (actualHilbertSymbol v) (schwartzEmbed n f)‖^2 =
      ∫ ξ, ‖((abelApproxSymbol v j).m ξ-(actualHilbertSymbol v).m ξ)*
        (SchwartzMap.fourierTransformCLM ℂ f) ξ‖^2 := by
  rw [actualAbelLp_eq_multiplier,← (actualFourierL2 n).norm_map, map_sub,actualL2_norm_sq_integral]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub
    (actualFourierL2 n (actualFourierMultiplier (abelApproxSymbol v j) (schwartzEmbed n f)))
    (actualFourierL2 n (actualFourierMultiplier (actualHilbertSymbol v) (schwartzEmbed n f))),
    actualFourierMultiplier_freq_ae (abelApproxSymbol v j) (schwartzEmbed n f),
    actualFourierMultiplier_freq_ae (actualHilbertSymbol v) (schwartzEmbed n f),
    show (actualFourierL2 n (schwartzEmbed n f) : DVec n→ℂ)=ᵐ[volume]
      (SchwartzMap.fourierTransformCLM ℂ f) by
        rw [actualFourierL2_on_schwartz]; exact (SchwartzMap.fourierTransformCLM ℂ f).coeFn_toLp 2 volume]
    with ξ h1 h2 h3 h4
  rw [h1,Pi.sub_apply,h2,h3,h4,sub_mul]

lemma actualAbelLp_tendsto {n : ℕ} (v : DVec n) (f : 𝓢(DVec n,ℂ)) :
    Tendsto (actualAbelLp v f) atTop
      (nhds (actualFourierMultiplier (actualHilbertSymbol v) (schwartzEmbed n f))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have H := abel_symbol_difference_limit v (SchwartzMap.fourierTransformCLM ℂ f)
  simp_rw [← actualAbelLp_norm_sq_error v f] at H
  have HS := (Real.continuous_sqrt.tendsto (0:ℝ)).comp H
  simpa [Function.comp_def,Real.sqrt_sq (norm_nonneg _)] using HS

/-- The actual all-positive-radius principal-value line Hilbert transform on
Schwartz functions agrees a.e. with the genuine L² sign Fourier multiplier. -/
theorem actualHilbertPV_eq_sign_multiplier_schwartz {n : ℕ} (v : DVec n) (hv : v≠0)
    (f : 𝓢(DVec n,ℂ)) :
    actualHilbertPV v f =ᵐ[volume]
      (actualFourierMultiplier (actualHilbertSymbol v) (schwartzEmbed n f) : DVec n→ℂ) := by
  let H := actualFourierMultiplier (actualHilbertSymbol v) (schwartzEmbed n f)
  obtain ⟨ns,hns,hconv⟩ := (tendstoInMeasure_of_tendsto_Lp (actualAbelLp_tendsto v f)).exists_seq_tendsto_ae
  have he : ∀ᵐ x : DVec n ∂volume, ∀ j : ℕ, actualAbelLp v f j x=
      actualLineConv v (abelKernel (abelDelta j) (abelDelta j)) f x :=
    ae_all_iff.mpr (actualAbelLp_ae v f)
  filter_upwards [hconv,he] with x hx ha
  have HT := (actualLineConv_abel_tendsto v hv f x).comp hns.tendsto_atTop
  have hx' : Tendsto (fun j=>actualLineConv v (abelKernel (abelDelta (ns j)) (abelDelta (ns j))) f x)
      atTop (nhds (H x)) := hx.congr (fun j=>ha (ns j))
  rw [schwartz_actualHilbertPV_eq v hv f x]
  exact tendsto_nhds_unique HT hx'

/-- Genuine one-direction L² bound, now transferred to the physical PV on
the Schwartz core, rather than just a stipulated sign multiplier. -/
theorem actualHilbertPV_schwartz_L2_bound {n : ℕ} (v : DVec n) (hv : v≠0)
    (f : 𝓢(DVec n,ℂ)) :
    ∃ hf : MemLp (actualHilbertPV v f) 2 volume,
      ‖hf.toLp (actualHilbertPV v f)‖≤ ‖schwartzEmbed n f‖ := by
  let H := actualFourierMultiplier (actualHilbertSymbol v) (schwartzEmbed n f)
  have he := actualHilbertPV_eq_sign_multiplier_schwartz v hv f
  let hf : MemLp (actualHilbertPV v f) 2 volume := (Lp.memLp H).ae_eq he.symm
  refine ⟨hf,?_⟩
  have HE : hf.toLp (actualHilbertPV v f)=H := by
    apply Lp.ext
    exact hf.coeFn_toLp.trans he
  rw [HE]
  exact (actualFourierMultiplier_norm_le (actualHilbertSymbol v) (schwartzEmbed n f)).trans_eq (one_mul _)

end
end R411
