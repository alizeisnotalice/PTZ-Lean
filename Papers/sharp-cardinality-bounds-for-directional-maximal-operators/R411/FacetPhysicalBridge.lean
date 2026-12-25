import R411.FacetTransportKernel
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

lemma facetBallMax_bounded {n : ℕ} (f : 𝓢(DVec n,ℂ)) (x : DVec n) :
    facetBallMax f x≤ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 0 f) := by
  apply iSup_le
  intro r
  unfold actualThinAverage
  let B := ball (0:DVec n) r.val
  have hb0 : volume B≠0 := (measure_ball_pos volume _ r.property).ne'
  have hbt : volume B≠⊤ := measure_ball_lt_top.ne
  have H : (∫⁻ y in B, ‖f (x+actualPlaneFrame (facetWholeSpace n) y)‖ₑ)≤
      ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 0 f)*volume B := by
    rw [← show (∫⁻ _ : DVec n in B,ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 0 f))=ENNReal.ofReal (SchwartzMap.seminorm ℝ 0 0 f)*volume B by rw [lintegral_const,Measure.restrict_apply MeasurableSet.univ,univ_inter]]
    apply lintegral_mono
    intro y
    dsimp only
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (SchwartzMap.norm_le_seminorm ℝ f _)
  exact (mul_le_mul_left' H (volume B)⁻¹).trans_eq (by rw [mul_left_comm,ENNReal.inv_mul_cancel hb0 hbt,mul_one])

def facetMajorant {n : ℕ} (f : 𝓢(DVec n,ℂ)) (x : DVec n) : ℂ :=
  Complex.ofReal (‖f x‖+(facetBallMax f x).toReal)

lemma facetMajorant_enorm {n : ℕ} (f : 𝓢(DVec n,ℂ)) (x : DVec n) :
    ‖facetMajorant f x‖ₑ=‖f x‖ₑ+facetBallMax f x := by
  have h : facetBallMax f x≠⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (facetBallMax_bounded f x)
  rw [← ofReal_norm,facetMajorant,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),ENNReal.ofReal_add (norm_nonneg _) ENNReal.toReal_nonneg,ofReal_norm,ENNReal.ofReal_toReal h]

lemma facetMajorant_measurable {n : ℕ} (f : 𝓢(DVec n,ℂ)) : Measurable (facetMajorant f) :=
  Complex.continuous_ofReal.measurable.comp (f.continuous.norm.measurable.add
    (ENNReal.measurable_toReal.comp (actualThinAll_measurable _ f.continuous.measurable)))

def facetBallConstant (n : ℕ) : ℝ := Real.sqrt (8*(10:ℝ)^n)

lemma facetMajorant_L2_bound {n : ℕ} (hn : 0<n) (f : 𝓢(DVec n,ℂ)) :
    eLpNorm (facetMajorant f) 2 volume ≤ENNReal.ofReal (1+facetBallConstant n)*ENNReal.ofReal ‖schwartzEmbed n f‖ := by
  have H : actualOutputLp 2 (facetBallMax f) ≤ ENNReal.ofReal (facetBallConstant n)*eLpNorm (f:DVec n→ℂ) 2 volume := by
    rw [← ENNReal.rpow_le_rpow_iff (by norm_num : 0<(2:ℝ)),ENNReal.rpow_ofNat,ENNReal.rpow_ofNat,
      mul_pow,actualOutputLp_two_square,eLpNorm_two_square_eq]
    rw [facetBallConstant,← ENNReal.ofReal_pow (Real.sqrt_nonneg _),Real.sq_sqrt (by positivity)]
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤8),ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤10)]
    push_cast
    simpa [facetBallMax] using actualThinAll_square_bound hn (facetWholeSpace n) f.continuous.measurable
  have HE : actualOutputLp 2 (fun x=>‖f x‖ₑ)=eLpNorm (f:DVec n→ℂ) 2 volume := by
    rw [← actualInputLp_two_eLpNorm]; rfl
  rw [← actualInputLp_two_eLpNorm,actualInputLp,show (fun x=>‖facetMajorant f x‖ₑ)=fun x=>‖f x‖ₑ+facetBallMax f x from funext (facetMajorant_enorm f)]
  refine (actualOutputLp_two_add f.continuous.measurable.enorm.aemeasurable
    (actualThinAll_measurable _ f.continuous.measurable).aemeasurable).trans ?_
  rw [HE]
  refine (add_le_add_left H _).trans_eq ?_
  rw [show ENNReal.ofReal (1+facetBallConstant n)=1+ENNReal.ofReal (facetBallConstant n) by rw [ENNReal.ofReal_add zero_le_one (show 0≤facetBallConstant n from Real.sqrt_nonneg _),ENNReal.ofReal_one],
    add_mul,one_mul]
  rw [← actualInputLp_two_eLpNorm,actualInputLp_two_ofLp (f.memLp 2 volume)]
  rfl

lemma facetMajorant_memLp {n : ℕ} (hn : 0<n) (f : 𝓢(DVec n,ℂ)) : MemLp (facetMajorant f) 2 volume :=
  ⟨(facetMajorant_measurable f).aestronglyMeasurable,(facetMajorant_L2_bound hn f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)⟩

lemma facetAmbientConv_measurable {n : ℕ} {k : DVec n→ℂ} (hk : Measurable k) {f : DInput n} (hf : Measurable f) :
    Measurable (facetAmbientConv k f) := by
  have H : StronglyMeasurable (fun z : DVec n×DVec n=>k z.2*f (z.1-z.2)) :=
    ((hk.comp measurable_snd).mul (hf.comp (by fun_prop))).stronglyMeasurable
  exact H.integral_prod_right.measurable

lemma facetLowMultiplier_physical {d : ℕ} (P : ActualPositiveBandlimitedKernel)
    (y : DVec d) {r δ : ℝ} (hr : 0<r) (hδ : 0<δ) (f : 𝓢(DVec (d+1),ℂ)) :
    (actualFourierMultiplier (actualSmoothLowSymbol P facetRadialCutoff.toActualLowCutoff y r δ) (schwartzEmbed _ f) : DVec (d+1)→ℂ)=ᵐ[volume]
      actualLineConv (actualChartDirection y) (actualSmoothKernel P r)
        (facetAmbientConv (facetScaledKernel (d+1) (r*(coneEps d*δ*‖actualChartDirection y‖))) f) := by
  let v := actualChartDirection y
  let s := r*(coneEps d*δ*‖v‖)
  have hs : 0<s := by dsimp [s,v]; exact mul_pos hr (mul_pos (mul_pos (coneEps_pos d) hδ) (norm_pos_iff.mpr (actualChartDirection_nonzero y)))
  let k := facetScaledKernel (d+1) s
  let hi := facetScaledKernel_integrable (d+1) hs
  let hM := facetScaledKernel_measurable (d+1) s
  let w := (facetAmbientConv_memLp hi hM f).toLp (facetAmbientConv k f)
  have hEq : actualFourierMultiplier (actualSmoothLowSymbol P facetRadialCutoff.toActualLowCutoff y r δ) (schwartzEmbed _ f)=
      actualFourierMultiplier (actualSmoothSymbol P v r) w := by
    rw [show w=actualFourierMultiplier (facetAmbientSymbol k hi) (schwartzEmbed _ f) from facetAmbientConv_eq_multiplier hi hM f,← actualFourierMultiplier_product]
    apply actualFourierMultiplier_congr
    intro ξ
    change _*facetCutoff (r*(coneEps d*δ*‖v‖*‖ξ‖)) = _ * 𝓕 k ξ
    rw [facetScaledKernel_fourier _ hs]
    congr 2
    unfold s
    ring
  rw [hEq]
  exact (actualSmoothMultiplier_eq_physical P v r hr w).trans
    (actualLineConv_congr_ae v _ (Lp.stronglyMeasurable w).measurable (facetAmbientConv_measurable hM f.continuous.measurable) (facetAmbientConv_memLp hi hM f).coeFn_toLp)

theorem facetPhysical_joint_domination {n : ℕ} (P : ActualPositiveBandlimitedKernel) (C : ℝ) (hC : 0≤C) :
    ∃ K : ℝ,0<K ∧ ∀ (s r : ℝ),0<s→0<r→∀ (v w : DVec n),‖v-w‖≤C*s/r→
      ∀ (f : 𝓢(DVec n,ℂ)) (x : DVec n),
      ‖actualLineConv v (actualSmoothKernel P r) (facetAmbientConv (facetScaledKernel n s) f) x‖ₑ≤
        ENNReal.ofReal K * actualLineMax w (facetMajorant f) x := by
  obtain ⟨A,hA,hA'⟩ := facetJointKernel_bound (n:=n) P C hC
  let B := 2*ENNReal.ofReal ((2:ℝ)^(n+1))*volume (ball (0:DVec n) 1)
  have hBt : B≠⊤ := by dsimp [B]; finiteness
  let K := 1+16*A*B.toReal
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro s r hs hr v w hΔ f x
  let k := actualSmoothKernel P r
  let l := facetScaledKernel n s
  have hmL := facetScaledKernel_measurable n s
  have HF : ∀ t : ℝ, (∫⁻ u : DVec n,‖l u‖ₑ*‖f (x-t•v-u)‖ₑ)=
      ∫⁻ u : DVec n,‖l (u-t•(v-w))‖ₑ*‖f (x-t•w-u)‖ₑ := by
    intro t
    rw [← lintegral_sub_right_eq_self (fun u : DVec n=>‖l u‖ₑ*‖f (x-t•v-u)‖ₑ) (t•(v-w))]
    apply lintegral_congr
    intro u
    rw [show x-t•v-(u-t•(v-w))=x-t•w-u by module]
  calc
    _ ≤ ∫⁻ t : ℝ,‖k t‖ₑ*‖facetAmbientConv l f (x-t•v)‖ₑ := by
      simpa only [actualLineConv,enorm_mul] using (enorm_integral_le_lintegral_enorm (fun t : ℝ=>k t*facetAmbientConv l f (x-t•v)))
    _ ≤ ∫⁻ t : ℝ,‖k t‖ₑ*(∫⁻ u : DVec n,‖l u‖ₑ*‖f (x-t•v-u)‖ₑ) := by
      apply lintegral_mono
      intro t
      apply mul_le_mul_left'
      simpa only [facetAmbientConv,enorm_mul] using (enorm_integral_le_lintegral_enorm (fun u : DVec n=>l u*f (x-t•v-u)))
    _ = ∫⁻ t : ℝ,∫⁻ u : DVec n, (‖k t‖ₑ*‖l (u-t•(v-w))‖ₑ)*‖f (x-t•w-u)‖ₑ := by
      simp_rw [HF]
      apply lintegral_congr
      intro t
      simp_rw [mul_assoc]
      rw [lintegral_const_mul' _ _ (by simp)]
    _ ≤ ∫⁻ t : ℝ,∫⁻ u : DVec n, (ENNReal.ofReal A*ENNReal.ofReal (poissonEnvelope r t)*ENNReal.ofReal (facetRadialEnvelope s u))*‖f (x-t•w-u)‖ₑ := by
      apply lintegral_mono
      intro t
      apply lintegral_mono
      intro u
      apply mul_le_mul_right'
      change ‖k t‖ₑ*‖l (u-t•(v-w))‖ₑ≤ENNReal.ofReal A*ENNReal.ofReal (poissonEnvelope r t)*ENNReal.ofReal (facetRadialEnvelope s u)
      rw [← ofReal_norm (k t),← ofReal_norm (l (u-t•(v-w))),← ENNReal.ofReal_mul (norm_nonneg _),← ENNReal.ofReal_mul hA.le,
        ← ENNReal.ofReal_mul (mul_nonneg hA.le (show 0≤poissonEnvelope r t by unfold poissonEnvelope; positivity))]
      exact ENNReal.ofReal_le_ofReal (hA' s r hs hr (v-w) u t hΔ)
    _ = ∫⁻ t : ℝ, (ENNReal.ofReal A*ENNReal.ofReal (poissonEnvelope r t))*
        (∫⁻ u : DVec n,ENNReal.ofReal (facetRadialEnvelope s u)*‖f (x-t•w-u)‖ₑ) := by
      simp_rw [mul_assoc,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ t : ℝ,(ENNReal.ofReal A*ENNReal.ofReal (poissonEnvelope r t))*(B*facetBallMax f (x-t•w)) := by
      apply lintegral_mono
      intro t
      exact mul_le_mul_left' (facetRadialEnvelope_ball_bound s hs f.continuous.measurable (x-t•w)) _
    _ ≤ ∫⁻ t : ℝ,(ENNReal.ofReal A*B)*(ENNReal.ofReal (poissonEnvelope r t)*‖facetMajorant f (x-t•w)‖ₑ) := by
      apply lintegral_mono
      intro t
      dsimp only
      rw [facetMajorant_enorm]
      calc _ = (ENNReal.ofReal A*B)*(ENNReal.ofReal (poissonEnvelope r t)*facetBallMax f (x-t•w)) := by ac_rfl
           _ ≤ _ := by gcongr; exact le_add_left le_rfl
    _ ≤ (ENNReal.ofReal A*B)*(16*actualLineMax w (facetMajorant f) x) := by
      rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBt)]
      exact mul_le_mul_left' (poissonEnvelope_line_bound w r hr (facetMajorant_measurable f) x) _
    _ ≤ _ := by
      rw [← mul_assoc,← ENNReal.ofReal_toReal hBt,← ENNReal.ofReal_mul hA.le,← ENNReal.ofReal_ofNat,← ENNReal.ofReal_mul (by positivity)]
      apply mul_le_mul_right'
      apply ENNReal.ofReal_le_ofReal
      dsimp [K]
      linarith

end
end R411
