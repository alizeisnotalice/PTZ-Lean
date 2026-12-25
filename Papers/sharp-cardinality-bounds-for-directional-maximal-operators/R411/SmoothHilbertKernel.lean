import R411.ActualSmoothRadius
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace FourierTransform SchwartzMap Classical
noncomputable section
set_option maxHeartbeats 2400000

def actualSmoothPhi (P : ActualPositiveBandlimitedKernel) : 𝓢(ℝ,ℂ) :=
  SchwartzMap.fourierTransformCLM ℂ P.ψ

def actualSmoothPhiReal (P : ActualPositiveBandlimitedKernel) (s : ℝ) : ℝ := (actualSmoothPhi P s).re

lemma actualSmoothPhi_even (P : ActualPositiveBandlimitedKernel) (s : ℝ) :
    actualSmoothPhi P (-s)=actualSmoothPhi P s := by
  change 𝓕 (P.ψ:ℝ→ℂ) (-s)=𝓕 (P.ψ:ℝ→ℂ) s
  rw [Real.fourierIntegral_real_eq_integral_exp_smul,Real.fourierIntegral_real_eq_integral_exp_smul]
  let f (t : ℝ) := Complex.exp (↑(-2*Real.pi*t*s)*Complex.I) • P.ψ t
  change (∫ t,Complex.exp (↑(-2*Real.pi*t*(-s))*Complex.I) • P.ψ t)=∫ t,f t
  have H : (∫ t,f (-t))=∫ t,f t := by
    exact (LinearIsometryEquiv.neg ℝ (E:=ℝ)).measurePreserving.integral_comp (LinearIsometryEquiv.neg ℝ (E:=ℝ)).toHomeomorph.measurableEmbedding f
  rw [← H]
  congr 1
  funext t
  unfold f
  rw [P.even]
  congr 2
  ring

lemma actualSmoothPhi_real (P : ActualPositiveBandlimitedKernel) (s : ℝ) :
    actualSmoothPhi P s=Complex.ofReal (actualSmoothPhiReal P s) := by
  have hg (t : ℝ) : star (P.ψ t)=P.ψ t := by
    nth_rw 1 [(P.realNonneg t).1]
    change (starRingEnd ℂ) (Complex.ofReal (P.ψ t).re)=P.ψ t
    rw [Complex.conj_ofReal,← (P.realNonneg t).1]
  have H := real_fourier_realinput_conj hg s
  change actualSmoothPhi P (-s)=star (actualSmoothPhi P s) at H
  rw [actualSmoothPhi_even] at H
  apply Complex.ext
  · rfl
  · have hi := congrArg Complex.im H
    change (actualSmoothPhi P s).im=-(actualSmoothPhi P s).im at hi
    change (actualSmoothPhi P s).im=0
    linarith

lemma actualSmoothPhi_zero (P : ActualPositiveBandlimitedKernel) : actualSmoothPhi P 0=1 := by
  change 𝓕 (P.ψ:ℝ→ℂ) 0=1
  rw [Real.fourierIntegral_real_eq_integral_exp_smul]
  simpa using P.mass

lemma actualSmoothPhi_one (P : ActualPositiveBandlimitedKernel) : actualSmoothPhi P 1=0 := by
  have hclosed : IsClosed {s : ℝ|actualSmoothPhi P s=0} := isClosed_eq (actualSmoothPhi P).continuous continuous_const
  have hsub : Ioi (1:ℝ)⊆{s : ℝ|actualSmoothPhi P s=0} := by
    intro s hs
    apply P.bandlimit
    change 1<s at hs
    rw [abs_of_pos (by linarith)]
    exact hs
  have H := hclosed.closure_subset_iff.mpr hsub
  exact H (show (1:ℝ)∈closure (Ioi (1:ℝ)) by rw [closure_Ioi]; exact Set.mem_Ici.mpr (le_refl (1:ℝ)))

def actualSmoothHilbertFreq (P : ActualPositiveBandlimitedKernel) (s : ℝ) : ℂ :=
  actualSign1D s*actualSmoothPhi P s

lemma actualSmoothHilbertFreq_integrable (P : ActualPositiveBandlimitedKernel) :
    Integrable (actualSmoothHilbertFreq P) := by
  apply (actualSmoothPhi P).integrable.norm.mono'
    ((actualSign1D_mikhlin 0).1.mul (actualSmoothPhi P).continuous.measurable).aestronglyMeasurable
  filter_upwards [] with t
  rw [norm_mul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  unfold actualSign1D
  split_ifs <;> simp [Complex.norm_I]

def actualSmoothHilbertUnit (P : ActualPositiveBandlimitedKernel) (t : ℝ) : ℂ :=
  (2*(∫ s in (0:ℝ)..1,actualSmoothPhiReal P s*Real.sin (2*Real.pi*t*s)):ℝ)

lemma actualSmoothHilbertUnit_inverse (P : ActualPositiveBandlimitedKernel) :
    𝓕⁻ (actualSmoothHilbertFreq P)=actualSmoothHilbertUnit P := by
  funext t
  let E (s : ℝ) := Complex.exp (↑(2*Real.pi*t*s)*Complex.I)
  let f (s : ℝ) := E s*actualSmoothPhi P s
  let Gpos := (Ioc (0:ℝ) 1).indicator (fun s=>-Complex.I*f s)
  let Gneg := (Ioc (-1:ℝ) 0).indicator (fun s=>Complex.I*f s)
  have hf : Integrable f := (actualSmoothPhi P).integrable.bdd_mul (by unfold E; fun_prop)
    ⟨1,fun s=>by unfold E; rw [Complex.norm_exp]; simp⟩
  have hp : Integrable Gpos := (hf.const_mul _).indicator measurableSet_Ioc
  have hn : Integrable Gneg := (hf.const_mul _).indicator measurableSet_Ioc
  rw [Real.fourierIntegralInv_eq']
  have H : (∫ s : ℝ,Complex.exp (↑(2*Real.pi*⟪s,t⟫)*Complex.I) • actualSmoothHilbertFreq P s)=∫ s,Gpos s+Gneg s := by
    apply integral_congr_ae
    have h0 : ∀ᵐ s : ℝ ∂volume,s≠0 := by rw [ae_iff]; simp
    filter_upwards [h0] with s hs
    have he : Complex.exp (↑(2*Real.pi*⟪s,t⟫)*Complex.I)=E s := by
      unfold E
      rw [RCLike.inner_apply']
      change Complex.exp (↑(2*Real.pi*(s*t))*Complex.I)=Complex.exp (↑(2*Real.pi*t*s)*Complex.I)
      congr 2
      ring
    rw [he,smul_eq_mul]
    rcases lt_or_gt_of_ne hs with hs|hs
    · rw [actualSmoothHilbertFreq,actualSign1D_neg hs,show Gpos s=0 by exact indicator_of_notMem (by intro h; exact (not_lt_of_ge hs.le) h.1) _]
      by_cases Hn : s∈Ioc (-1:ℝ) 0
      · unfold Gneg
        rw [indicator_of_mem Hn,zero_add]
        unfold f
        ring
      · unfold Gneg
        rw [indicator_of_notMem Hn,add_zero]
        have hs' : s≤ -1 := by by_contra! hh; exact Hn ⟨hh,hs.le⟩
        have Hzero : actualSmoothPhi P s=0 := by
          rcases lt_or_eq_of_le hs' with h|h
          · apply P.bandlimit
            rw [abs_of_neg hs]
            linarith
          · rw [h,actualSmoothPhi_even,actualSmoothPhi_one]
        rw [Hzero,mul_zero,mul_zero]
    · rw [actualSmoothHilbertFreq,actualSign1D_pos hs,show Gneg s=0 by exact indicator_of_notMem (by simp [hs.not_le]) _]
      by_cases Hp : s∈Ioc (0:ℝ) 1
      · unfold Gpos
        rw [indicator_of_mem Hp,add_zero]
        unfold f
        ring
      · unfold Gpos
        rw [indicator_of_notMem Hp,add_zero]
        have hs' : 1 < |s| := by rw [abs_of_pos hs]; by_contra! hh; exact Hp ⟨hs,hh⟩
        simp [actualSmoothPhi,P.bandlimit s hs']
  rw [H,integral_add hp hn]
  have Hp : (∫ s,Gpos s)=∫ s in (0:ℝ)..1,-Complex.I*f s := by
    unfold Gpos
    rw [integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le (by norm_num)]
  have Hn : (∫ s,Gneg s)=∫ s in (-1:ℝ)..0,Complex.I*f s := by
    unfold Gneg
    rw [integral_indicator measurableSet_Ioc,intervalIntegral.integral_of_le (by norm_num)]
  rw [Hp,Hn]
  have Hneg := intervalIntegral.integral_comp_neg (fun s : ℝ=>Complex.I*f s) (a:=0) (b:=1)
  simp only [neg_zero] at Hneg
  rw [← Hneg,← intervalIntegral.integral_add]
  · unfold actualSmoothHilbertUnit
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),Complex.ofReal_mul,← integral_complex_ofReal,← integral_const_mul]
    congr 1
    funext s
    unfold f E
    rw [actualSmoothPhi_even,actualSmoothPhi_real]
    simp only [show 2*Real.pi*t*(-s)=-(2*Real.pi*t*s) by ring,Complex.ofReal_neg,
      Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,← Complex.ofReal_cos,← Complex.ofReal_sin,Complex.ofReal_mul]
    ring_nf
    simp [Complex.I_sq]
    ring
  · exact (continuous_const.mul (show Continuous f by unfold f E; fun_prop)).intervalIntegrable _ _
  · exact (continuous_const.mul ((show Continuous f by unfold f E; fun_prop).comp continuous_neg)).intervalIntegrable _ _

end
end R411
