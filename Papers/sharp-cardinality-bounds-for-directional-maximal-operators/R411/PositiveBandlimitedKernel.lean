import R411.MikhlinGeometryStatement
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace FourierTransform SchwartzMap Classical
noncomputable section
set_option maxHeartbeats 3800000

def realSchwartzOfCompact (f : ℝ→ℂ) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hcs : HasCompactSupport f) : 𝓢(ℝ,ℂ) where
  toFun := f
  smooth' := hf
  decay' k j := by
    let g : ℝ→ℝ := fun x=>‖x‖^k*‖iteratedFDeriv ℝ j f x‖
    have hg : Continuous g := (continuous_norm.pow k).mul ((hf.continuous_iteratedFDeriv (m:=j) (by exact_mod_cast (le_top:(j:ℕ∞)≤⊤))).norm)
    have hcs' : HasCompactSupport (iteratedFDeriv ℝ j f) := hcs.iteratedFDeriv j
    obtain ⟨C,hC⟩ := hcs'.isCompact.bddAbove_image hg.continuousOn
    refine ⟨max C 0,fun x=>?_⟩
    by_cases hx : x∈tsupport (iteratedFDeriv ℝ j f)
    · exact (hC ⟨x,hx,rfl⟩).trans (le_max_left _ _)
    · have hzero : iteratedFDeriv ℝ j f x=0 := Function.notMem_support.mp (fun hh=>hx (subset_tsupport _ hh))
      simp [hzero]

lemma schwartzReal_hasTemperateGrowth (f : 𝓢(ℝ,ℂ)) : (f:ℝ→ℂ).HasTemperateGrowth := by
  refine ⟨f.smooth',fun n=>⟨0,SchwartzMap.seminorm ℝ 0 n f,fun x=>?_⟩⟩
  simpa using SchwartzMap.le_seminorm ℝ 0 n f x

def schwartzRealMul (f g : 𝓢(ℝ,ℂ)) : 𝓢(ℝ,ℂ) :=
  SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℂ ℂ) (schwartzReal_hasTemperateGrowth g) f

lemma schwartzRealMul_apply (f g : 𝓢(ℝ,ℂ)) (x : ℝ) :
    schwartzRealMul f g x=f x*g x := rfl

lemma real_fourier_bilinear {f g : ℝ→ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ ξ,𝓕 f ξ*g ξ)=∫ x,f x*𝓕 g x := by
  have he : (innerₗ ℝ).flip=innerₗ ℝ := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    exact real_inner_comm x y
  have H := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L:=innerₗ ℝ) Real.continuous_fourierChar continuous_inner hf hg
  simpa [Real.fourierIntegral,he,smul_eq_mul] using H

lemma real_fourier_realinput_conj {g : ℝ→ℂ} (hg : ∀ x,star (g x)=g x) (t : ℝ) :
    𝓕 g (-t)=star (𝓕 g t) := by
  rw [Real.fourierIntegral_real_eq_integral_exp_smul,Real.fourierIntegral_real_eq_integral_exp_smul]
  change _= (starRingEnd ℂ) (∫ v : ℝ, Complex.exp (↑(-2*Real.pi*v*t)*Complex.I) • g v)
  rw [← integral_conj]
  congr 1
  funext x
  simp only [smul_eq_mul,map_mul,← Complex.exp_conj,Complex.conj_I,Complex.conj_ofReal]
  change Complex.exp (↑(-2*Real.pi*x*(-t))*Complex.I)*g x=
    Complex.exp (↑(-2*Real.pi*x*t)*(-Complex.I))*star (g x)
  rw [hg]
  congr 2
  push_cast
  ring

/-- The Fourier transform of the product of a real-line Fourier transform
with its reflection is the translate autocorrelation; proof is genuine
Fubini and Fourier inversion on Schwartz functions. -/
lemma real_fourier_autocorrelation (g : 𝓢(ℝ,ℂ)) (w : ℝ) :
    𝓕 (fun t=>𝓕 (g:ℝ→ℂ) t*𝓕 (g:ℝ→ℂ) (-t)) w=
      ∫ s, g s*g (s+w) := by
  let G : 𝓢(ℝ,ℂ) := SchwartzMap.fourierTransformCLM ℂ g
  let e (t : ℝ) := Complex.exp (↑(-2*Real.pi*t*w)*Complex.I)
  let h (t : ℝ) := e t*G (-t)
  have hG : Integrable (fun t=>G (-t)) := G.integrable.comp_neg
  have he (t : ℝ) : ‖e t‖=1 := by
    unfold e
    rw [Complex.norm_exp]
    simp
  have hI : Integrable h := by
    apply hG.norm.mono' (by unfold h e; fun_prop)
    filter_upwards [] with t
    simp [h,norm_mul,he]
  have H := real_fourier_bilinear g.integrable hI
  rw [Real.fourierIntegral_real_eq_integral_exp_smul]
  have hEq : (fun t : ℝ=>Complex.exp (↑(-2*Real.pi*t*w)*Complex.I) •
      (𝓕 (g:ℝ→ℂ) t*𝓕 (g:ℝ→ℂ) (-t)))=(fun t=>𝓕 (g:ℝ→ℂ) t*h t) := by
    funext t
    change e t*(G t*G (-t))=G t*(e t*G (-t))
    ring
  rw [hEq,H]
  congr 1
  funext s
  congr 1
  have Hshift : 𝓕 h s=𝓕 (fun t=>G (-t)) (s+w) := by
    rw [Real.fourierIntegral_real_eq_integral_exp_smul,Real.fourierIntegral_real_eq_integral_exp_smul]
    congr 1
    funext t
    simp only [h,e,smul_eq_mul,← mul_assoc,← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [Hshift]
  change _=g (s+w)
  -- Actual inverse transform of G is g, with reflection on physical t.
  rw [show (fun t : ℝ=>G (-t))=𝓕⁻ (g:ℝ→ℂ) by
    funext t; exact (Real.fourierIntegralInv_eq_fourierIntegral_neg (g:ℝ→ℂ) t).symm]
  rw [Continuous.fourier_inversion_inv g.continuous g.integrable G.integrable]

/-- A true nonnegative smooth bandlimited averaging kernel. -/
structure ActualPositiveBandlimitedKernel where
  ψ : 𝓢(ℝ,ℂ)
  realNonneg : ∀ t,ψ t=Complex.ofReal (ψ t).re ∧ 0≤(ψ t).re
  even : ∀ t,ψ (-t)=ψ t
  mass : (∫ t,ψ t)=1
  positiveNearZero : ∃ δ η : ℝ,0<δ ∧ 0<η ∧ ∀ t,|t|≤δ→η≤(ψ t).re
  bandlimit : ∀ ξ : ℝ,1 < |ξ|→𝓕 (ψ:ℝ→ℂ) ξ=0


lemma actualPositiveBandlimitedKernel_of_raw (P : 𝓢(ℝ,ℂ))
    (hP : ∀ t,P t=Complex.ofReal (P t).re)
    (hPnon : ∀ t,0≤(P t).re) (hPeven : ∀ t,P (-t)=P t)
    (hP0 : 0<(P 0).re) (hband : ∀ ξ : ℝ,1 < |ξ|→𝓕 (P:ℝ→ℂ) ξ=0) :
    Nonempty ActualPositiveBandlimitedKernel := by
  let I : ℝ := ∫ t : ℝ,(P t).re
  have hI : 0<I := integral_pos_of_integrable_nonneg_nonzero
    (Complex.continuous_re.comp P.continuous) (Complex.reCLM.integrable_comp P.integrable)
    (fun t=>hPnon t) hP0.ne'
  let ψ : 𝓢(ℝ,ℂ) := ((I:ℂ)⁻¹)•P
  have hψ (t : ℝ) : ψ t=Complex.ofReal (I⁻¹*(P t).re) := by
    rw [SchwartzMap.smul_apply,smul_eq_mul]
    nth_rw 1 [hP t]
    rw [← Complex.ofReal_inv,← Complex.ofReal_mul]
  have hψ0 : 0<(ψ 0).re := by
    rw [hψ,Complex.ofReal_re]
    exact mul_pos (inv_pos.mpr hI) hP0
  refine ⟨⟨ψ,?_,?_,?_,?_,?_⟩⟩
  · intro t
    rw [hψ,Complex.ofReal_re]
    exact ⟨rfl,mul_nonneg (inv_nonneg.mpr hI.le) (hPnon t)⟩
  · intro t
    change (I:ℂ)⁻¹*P (-t)=(I:ℂ)⁻¹*P t
    rw [hPeven]
  · have hIP : (∫ t,P t)=(I:ℂ) := by
      unfold I
      rw [← integral_complex_ofReal]
      congr 1
      funext t
      exact hP t
    change (∫ t,(I:ℂ)⁻¹*P t)=1
    rw [integral_const_mul,hIP,inv_mul_cancel₀ (by exact_mod_cast hI.ne')]
  · let η := (ψ 0).re/2
    have hη : 0<η := half_pos hψ0
    have hη' : η<(ψ 0).re := by dsimp [η]; linarith
    have hcont : Continuous (fun t=>(ψ t).re) := Complex.continuous_re.comp ψ.continuous
    have H : {t : ℝ|η<(ψ t).re}∈nhds 0 := (hcont.tendsto 0) (Ioi_mem_nhds hη')
    obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp H
    refine ⟨δ/2,η,by positivity,hη,fun t ht=>le_of_lt (hball ?_)⟩
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    linarith
  · intro ξ hξ
    have Hraw := hband ξ hξ
    have Hψ : (ψ:ℝ→ℂ)=(I:ℂ)⁻¹ • (P:ℝ→ℂ) := rfl
    rw [Hψ]
    -- Scalar homogeneity of the actual Fourier integral.
    rw [Real.fourierIntegral_real_eq_integral_exp_smul] at Hraw ⊢
    simp_rw [Pi.smul_apply,smul_eq_mul,show ∀ t : ℝ,Complex.exp (↑(-2*Real.pi*t*ξ)*Complex.I)*((I:ℂ)⁻¹*P t)=
      (I:ℂ)⁻¹*(Complex.exp (↑(-2*Real.pi*t*ξ)*Complex.I)*P t) by intro t; ring]
    rw [integral_const_mul]
    simp only [smul_eq_mul] at Hraw
    rw [Hraw,mul_zero]

/-- Construct the actual averaging kernel used in the paper: take the
squared modulus of the Fourier transform of a real compactly supported
smooth bump, and normalize its nonzero real mass. The true Fourier support
is contained in [-1,1], not a stipulated abstract cutoff. -/
theorem actualPositiveBandlimitedKernel_exists : Nonempty ActualPositiveBandlimitedKernel := by
  let b : ContDiffBump (0:ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩
  let g : 𝓢(ℝ,ℂ) := realSchwartzOfCompact (fun t=>Complex.ofReal (b t))
    (Complex.ofRealCLM.contDiff.comp b.contDiff) (b.hasCompactSupport.comp_left Complex.ofReal_zero)
  have hg (t : ℝ) : g t=Complex.ofReal (b t) := rfl
  have hg0 : g 0=1 := by rw [hg,b.one_of_mem_closedBall (by simp [b])]; norm_num
  have hgs (t : ℝ) : star (g t)=g t := by simp [hg]
  have hsupport (t : ℝ) (ht : 1/2≤|t|) : g t=0 := by
    rw [hg,b.zero_of_le_dist (by simpa [Real.dist_eq,b] using ht),Complex.ofReal_zero]
  let F : 𝓢(ℝ,ℂ) := SchwartzMap.fourierTransformCLM ℂ g
  let Fneg : 𝓢(ℝ,ℂ) := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ (E:=ℝ)) F
  have hFn (t : ℝ) : Fneg t=F (-t) := rfl
  let P := schwartzRealMul F Fneg
  have hP (t : ℝ) : P t=Complex.ofReal (‖F t‖^2) := by
    rw [schwartzRealMul_apply,hFn]
    change F t * 𝓕 (g:ℝ→ℂ) (-t)=_
    rw [real_fourier_realinput_conj hgs]
    change F t*star (F t)=_
    rw [Complex.ofReal_pow]
    exact Complex.mul_conj' (F t)
  have hPeven (t : ℝ) : P (-t)=P t := by
    change F (-t)*Fneg (-t)=F t*Fneg t
    rw [hFn,hFn,neg_neg,mul_comm]
  have hF0 : 0<(F 0).re := by
    change 0<(𝓕 (g:ℝ→ℂ) 0).re
    rw [Real.fourierIntegral_real_eq_integral_exp_smul]
    have h0 : (fun t : ℝ=>Complex.exp (↑(-2*Real.pi*t*0)*Complex.I) • g t) =
        fun t=>Complex.ofReal (b t) := by funext t; simp [hg]
    rw [h0,integral_complex_ofReal,Complex.ofReal_re]
    apply Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero b.continuous b.hasCompactSupport b.nonneg'
    have H : b 0=1 := b.one_of_mem_closedBall (by simp [b])
    rw [H]
    norm_num
  have hP0 : 0<(P 0).re := by
    rw [hP,Complex.ofReal_re]
    have H : F 0≠0 := by intro h; rw [h,Complex.zero_re] at hF0; linarith
    exact sq_pos_of_pos (norm_pos_iff.mpr H)
  have hPP (t : ℝ) : P t=Complex.ofReal (P t).re := by rw [hP t,Complex.ofReal_re]
  have hPnon (t : ℝ) : 0≤(P t).re := by rw [hP t,Complex.ofReal_re]; exact sq_nonneg _
  have Hraw (ξ : ℝ) (hξ : 1 < |ξ|) : 𝓕 (P:ℝ→ℂ) ξ=0 := by
    change 𝓕 (fun t=>𝓕 (g:ℝ→ℂ) t*𝓕 (g:ℝ→ℂ) (-t)) ξ=0
    rw [real_fourier_autocorrelation g ξ]
    have Hzero (s : ℝ) : g s*g (s+ξ)=0 := by
      by_cases H : 1/2≤|s|
      · rw [hsupport s H,zero_mul]
      · have H' : 1/2≤|s+ξ| := by
          have Htri : |ξ|≤|s|+|s+ξ| := by
            have HH := abs_sub (s+ξ) s
            rw [show (s+ξ)-s=ξ by ring] at HH
            linarith
          linarith
        rw [hsupport (s+ξ) H',mul_zero]
    simp_rw [Hzero,integral_zero]
  exact actualPositiveBandlimitedKernel_of_raw P hPP hPnon hPeven hP0 Hraw

end
end R411
