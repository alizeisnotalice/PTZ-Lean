import R411.HilbertMaxL2
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace SchwartzMap
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 100000

lemma actualHilbertMaxTrunc_finite_ae {n : ℕ} (v : DVec n) (hv : v≠0) (u : ActualL2 n) :
    ∀ᵐ x : DVec n ∂volume, actualHilbertMaxTrunc v u x<⊤ := by
  have hM := actualHilbertMaxTrunc_aemeasurable v hv (Lp.stronglyMeasurable u).measurable (Lp.memLp u)
  have hF := (actualHilbertMaxTrunc_square_bound v hv u).trans_lt
    (ENNReal.mul_lt_top (by norm_num) (by rw [← eLpNorm_two_square_eq]; exact ENNReal.pow_lt_top (Lp.eLpNorm_lt_top u)))
  filter_upwards [ae_lt_top' (hM.pow_const 2) hF.ne] with x hx
  by_contra h
  rw [not_lt,top_le_iff] at h
  simp [h] at hx

lemma actualHilbertMaxTrunc_real_eLpNorm_bound {n : ℕ} (v : DVec n) (hv : v≠0) (u : ActualL2 n) :
    eLpNorm (fun x=>(actualHilbertMaxTrunc v u x).toReal) 2 volume ≤405*eLpNorm u 2 volume := by
  have HE : (eLpNorm (fun x=>(actualHilbertMaxTrunc v u x).toReal) 2 volume)^2 =
      ∫⁻ x,(actualHilbertMaxTrunc v u x)^2 := by
    rw [eLpNorm_eq_lintegral_rpow_enorm (by norm_num) (by norm_num)]
    norm_num [ENNReal.rpow_ofNat]
    rw [← ENNReal.rpow_ofNat,← ENNReal.rpow_mul]
    norm_num
    apply lintegral_congr_ae
    filter_upwards [actualHilbertMaxTrunc_finite_ae v hv u] with x hx
    rw [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hx.ne]
  have H : (eLpNorm (fun x=>(actualHilbertMaxTrunc v u x).toReal) 2 volume)^2 ≤
      (405*eLpNorm u 2 volume)^2 := by
    rw [HE,mul_pow,eLpNorm_two_square_eq]
    exact (actualHilbertMaxTrunc_square_bound v hv u).trans (mul_le_mul_right' (by norm_num) _)
  have Hhalf (a : ℝ≥0∞) : (a^2)^(1/2:ℝ)=a := by
    rw [← ENNReal.rpow_natCast a 2,← ENNReal.rpow_mul]
    norm_num
  simpa only [Hhalf] using ENNReal.rpow_le_rpow H (show 0≤(1/2:ℝ) by norm_num)

lemma actualHilbertMaxTrunc_real_memLp {n : ℕ} (v : DVec n) (hv : v≠0) (u : ActualL2 n) :
    MemLp (fun x=>(actualHilbertMaxTrunc v u x).toReal) 2 volume :=
  ⟨(ENNReal.measurable_toReal.comp_aemeasurable (actualHilbertMaxTrunc_aemeasurable v hv
    (Lp.stronglyMeasurable u).measurable (Lp.memLp u))).aestronglyMeasurable,
   (actualHilbertMaxTrunc_real_eLpNorm_bound v hv u).trans_lt
      (ENNReal.mul_lt_top (by norm_num) (Lp.eLpNorm_lt_top u))⟩

def HmaxRealLp {n : ℕ} (v : DVec n) (hv : v≠0) (u : ActualL2 n) :
    Lp ℝ 2 (volume : Measure (DVec n)) :=
  (actualHilbertMaxTrunc_real_memLp v hv u).toLp (fun x=>(actualHilbertMaxTrunc v u x).toReal)

lemma HmaxRealLp_norm {n : ℕ} (v : DVec n) (hv : v≠0) (u : ActualL2 n) :
    ‖HmaxRealLp v hv u‖≤405*‖u‖ := by
  rw [HmaxRealLp,Lp.norm_toLp,Lp.norm_def]
  have H := ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (Lp.eLpNorm_lt_top u).ne)
    (actualHilbertMaxTrunc_real_eLpNorm_bound v hv u)
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_ofNat] using H

lemma actualHilbertTrunc_sub_fiber {n : ℕ} (v : DVec n) (r : ℝ) (hr : 0<r)
    {f g : DInput n} (x : DVec n)
    (hf : MemLp (fun t : ℝ=>f (x-t•v)) 2 volume)
    (hg : MemLp (fun t : ℝ=>g (x-t•v)) 2 volume) :
    actualHilbertTrunc v r (fun y=>f y-g y) x =
      actualHilbertTrunc v r f x-actualHilbertTrunc v r g x := by
  simp_rw [actualHilbertTrunc_eq_conv,actualLineConv,mul_sub]
  exact integral_sub ((sharpTailKernel_memLp r hr).integrable_mul hf)
    ((sharpTailKernel_memLp r hr).integrable_mul hg)

lemma actualHilbertTrunc_all_congr_ae {n : ℕ} (v : DVec n) {f g : DInput n}
    (hf : Measurable f) (hg : Measurable g) (he : f=ᵐ[volume]g) :
    ∀ᵐ x : DVec n ∂volume, ∀ r : ℝ, actualHilbertTrunc v r f x=actualHilbertTrunc v r g x := by
  filter_upwards [ae_line_congr v hf hg he] with x hx
  intro r
  simp_rw [actualHilbertTrunc_eq_conv,actualLineConv]
  apply integral_congr_ae
  filter_upwards [hx] with t ht
  rw [ht]

lemma actualHilbertTrunc_sub_Lp_ae {n : ℕ} (v : DVec n) (hv : v≠0)
    (u w : ActualL2 n) :
    ∀ᵐ x : DVec n ∂volume, ∀ r : ℝ, 0<r →
    actualHilbertTrunc v r ((u-w:ActualL2 n) : DVec n→ℂ) x=actualHilbertTrunc v r u x-actualHilbertTrunc v r w x := by
  have hu : Measurable (u : DVec n→ℂ) := (Lp.stronglyMeasurable u).measurable
  have hw : Measurable (w : DVec n→ℂ) := (Lp.stronglyMeasurable w).measurable
  have H := actualHilbertTrunc_all_congr_ae v (Lp.stronglyMeasurable (u-w)).measurable
    (hu.sub hw) (Lp.coeFn_sub u w)
  filter_upwards [H,lineFiber_memLp_ae v hv hu (Lp.memLp u),lineFiber_memLp_ae v hv hw (Lp.memLp w)]
    with x hx hu' hw'
  intro r hr
  rw [hx r]
  exact actualHilbertTrunc_sub_fiber v r hr x hu' hw'

lemma actualHilbertPV_pointwise_from_approx {n : ℕ} (v : DVec n) (hv : v≠0)
    (u : ActualL2 n) (G : ℕ→𝓢(DVec n,ℂ)) (x : DVec n)
    (hAx : Tendsto (fun j=>(actualHilbertMaxTrunc v (((u-schwartzEmbed n (G j)):ActualL2 n) : DVec n→ℂ) x).toReal) atTop (nhds 0))
    (hBx : Tendsto (fun j=>actualFourierMultiplier (actualHilbertSymbol v) (schwartzEmbed n (G j)) x) atTop
      (nhds (actualFourierMultiplier (actualHilbertSymbol v) u x)))
    (hDx : ∀ j, actualHilbertMaxTrunc v (((u-schwartzEmbed n (G j)):ActualL2 n) : DVec n→ℂ) x<⊤)
    (hEx : ∀ j r, 0<r → actualHilbertTrunc v r (((u-schwartzEmbed n (G j)):ActualL2 n) : DVec n→ℂ) x=
      actualHilbertTrunc v r u x-actualHilbertTrunc v r (schwartzEmbed n (G j)) x)
    (hFx : ∀ j r, actualHilbertTrunc v r (schwartzEmbed n (G j)) x=actualHilbertTrunc v r (G j) x)
    (hIx : ∀ j, actualHilbertPV v (G j) x=actualFourierMultiplier (actualHilbertSymbol v) (schwartzEmbed n (G j)) x) :
    HasActualHilbertPV v u x (actualFourierMultiplier (actualHilbertSymbol v) u x) := by
  let H := actualFourierMultiplier (actualHilbertSymbol v)
  let g (j : ℕ) := schwartzEmbed n (G j)
  rw [HasActualHilbertPV,Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have h1 := (Metric.tendsto_atTop.mp hAx) (ε/3) (by positivity)
  have h2 := (Metric.tendsto_atTop.mp hBx) (ε/3) (by positivity)
  obtain ⟨N,hN⟩ := h1
  obtain ⟨M,hM⟩ := h2
  let j := max N M
  have H0 := hN (max N M) (le_max_left _ _)
  have H1 := hM (max N M) (le_max_right _ _)
  change dist (actualHilbertMaxTrunc v ((u-g j:ActualL2 n) : DVec n→ℂ) x).toReal 0 < ε/3 at H0
  change dist (H (g j) x) (H u x)< ε/3 at H1
  rw [Real.dist_eq,sub_zero,abs_of_nonneg ENNReal.toReal_nonneg] at H0
  have hsmall : ∀ r : ℝ, 0<r→ dist (actualHilbertTrunc v r u x) (actualHilbertTrunc v r (G j) x)<ε/3 := by
    intro r hr
    have HB := le_iSup (fun R : {R : ℝ //0<R}=>‖actualHilbertTrunc v R.val ((u-g j:ActualL2 n) : DVec n→ℂ) x‖ₑ) ⟨r,hr⟩
    change ‖actualHilbertTrunc v r ((u-g j:ActualL2 n) : DVec n→ℂ) x‖ₑ≤actualHilbertMaxTrunc v ((u-g j:ActualL2 n) : DVec n→ℂ) x at HB
    have Hreal := ENNReal.toReal_mono (hDx j).ne HB
    rw [hEx j r hr, hFx j r,← ofReal_norm,ENNReal.toReal_ofReal (norm_nonneg _)] at Hreal
    rw [dist_eq_norm]
    exact Hreal.trans_lt H0
  have hPV := schwartz_actualHilbertPV_exists v hv (G j) x
  rw [← schwartz_actualHilbertPV_eq v hv (G j) x,hIx j] at hPV
  obtain ⟨δ,hδ,hδb⟩ := (Metric.tendsto_nhdsWithin_nhds.mp hPV) (ε/3) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro r hr hd
  have HT := hsmall r hr
  have HU := hδb hr hd
  have HV := dist_triangle (actualHilbertTrunc v r u x) (actualHilbertTrunc v r (G j) x) (H u x)
  have HW := dist_triangle (actualHilbertTrunc v r (G j) x) (H (g j) x) (H u x)
  linarith

set_option maxHeartbeats 900000 in
/-- Common subsequence for the actual maximal error and Fourier-multiplier approximation. -/
lemma joint_schwartz_approximation_ae {n : ℕ} (v : DVec n) (hv : v≠0)
    (u : ActualL2 n) :
    ∃ G : ℕ→𝓢(DVec n,ℂ), ∀ᵐ x : DVec n ∂volume,
      Tendsto (fun j=>(actualHilbertMaxTrunc v ((u-schwartzEmbed n (G j):ActualL2 n):DVec n→ℂ) x).toReal) atTop (nhds 0) ∧
      Tendsto (fun j=>actualFourierMultiplier (actualHilbertSymbol v) (schwartzEmbed n (G j)) x) atTop
        (nhds (actualFourierMultiplier (actualHilbertSymbol v) u x)) := by
  let H : ActualL2 n→ActualL2 n := actualFourierMultiplier (actualHilbertSymbol v)
  obtain ⟨G,hG⟩ : ∃ G : ℕ→𝓢(DVec n,ℂ), ∀ j, dist u (schwartzEmbed n (G j))<abelDelta j := by
    have h : ∀ j : ℕ, ∃ f : 𝓢(DVec n,ℂ), dist u (schwartzEmbed n f)<abelDelta j := by
      intro j
      exact (Metric.denseRange_iff.mp (actualSchwartz_dense (n:=n))) u (abelDelta j) (abelDelta_pos j)
    choose G hG using h
    exact ⟨G,hG⟩
  let g (j : ℕ) : ActualL2 n := schwartzEmbed n (G j)
  let a (j : ℕ) : Lp ℝ 2 (volume : Measure (DVec n)) := HmaxRealLp v hv (u-g j)
  have hg : Tendsto g atTop (nhds u) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun j=>norm_nonneg _) (fun j=>by
      have H := (hG j).le
      rw [dist_eq_norm,norm_sub_rev] at H
      exact H) abelDelta_tendsto
  have ha : Tendsto a atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    apply squeeze_zero (fun j=>norm_nonneg _) (fun j=>show ‖a j‖≤405*abelDelta j from
      (HmaxRealLp_norm v hv (u-g j)).trans (mul_le_mul_of_nonneg_left (by
        have H := (hG j).le
        rw [dist_eq_norm] at H
        exact H) (by norm_num)))
    simpa only [mul_zero] using abelDelta_tendsto.const_mul 405
  have hHC : Tendsto H (nhds u) (nhds (H u)) :=
    (actualFourierMultiplier_continuous (actualHilbertSymbol v)).tendsto u
  have hH : Tendsto (fun j=>H (g j)) atTop (nhds (H u)) := hHC.comp hg
  obtain ⟨ns,hns,hA⟩ := (tendstoInMeasure_of_tendsto_Lp ha).exists_seq_tendsto_ae
  have hH' : Tendsto (fun j=>H (g (ns j))) atTop (nhds (H u)) := hH.comp hns.tendsto_atTop
  obtain ⟨ms,hms,hB⟩ := (tendstoInMeasure_of_tendsto_Lp hH').exists_seq_tendsto_ae
  have hA' : ∀ᵐ x : DVec n ∂volume, Tendsto (fun j=>a (ns (ms j)) x) atTop (nhds 0) := by
    filter_upwards [hA,Lp.coeFn_zero (E:=ℝ) (p:=2) (μ:=(volume:Measure (DVec n)))] with x hx hz
    have H := hx.comp hms.tendsto_atTop
    simpa only [Function.comp_apply,hz] using H
  have hC : ∀ᵐ x : DVec n ∂volume, ∀ j : ℕ,
      a j x=(actualHilbertMaxTrunc v ((u-g j:ActualL2 n) : DVec n→ℂ) x).toReal :=
    ae_all_iff.mpr (fun j=>(actualHilbertMaxTrunc_real_memLp v hv (u-g j)).coeFn_toLp)
  refine ⟨fun j=>G (ns (ms j)),?_⟩
  filter_upwards [hA',hB,hC] with x hx hy hz
  exact ⟨hx.congr (fun j=>hz (ns (ms j))),hy⟩

/-- True sharp all-real-radius principal-value convergence on every L²
input, with limit the actual completed sign Fourier multiplier. The proof
uses the proven all-radius maximal bound and genuine Schwartz density. -/
theorem actualHilbertPV_exists_all_L2 {n : ℕ} (v : DVec n) (hv : v≠0)
    (u : ActualL2 n) :
    ∀ᵐ x : DVec n ∂volume,
      HasActualHilbertPV v u x (actualFourierMultiplier (actualHilbertSymbol v) u x) := by
  obtain ⟨G,hG⟩ := joint_schwartz_approximation_ae v hv u
  let H : ActualL2 n→ActualL2 n := actualFourierMultiplier (actualHilbertSymbol v)
  let g (j : ℕ) : ActualL2 n := schwartzEmbed n (G j)
  have hD : ∀ᵐ x : DVec n ∂volume, ∀ j : ℕ, actualHilbertMaxTrunc v ((u-g j:ActualL2 n) : DVec n→ℂ) x<⊤ :=
    ae_all_iff.mpr (fun j=>actualHilbertMaxTrunc_finite_ae v hv (u-g j))
  have hE : ∀ᵐ x : DVec n ∂volume, ∀ j : ℕ, ∀ r : ℝ, 0<r →
    actualHilbertTrunc v r ((u-g j:ActualL2 n) : DVec n→ℂ) x=actualHilbertTrunc v r u x-actualHilbertTrunc v r (g j) x :=
    ae_all_iff.mpr (fun j=>actualHilbertTrunc_sub_Lp_ae v hv u (g j))
  have hF : ∀ᵐ x : DVec n ∂volume, ∀ j : ℕ, ∀ r : ℝ,
    actualHilbertTrunc v r (g j) x=actualHilbertTrunc v r (G j) x :=
    ae_all_iff.mpr (fun j => actualHilbertTrunc_all_congr_ae v (Lp.stronglyMeasurable (g j)).measurable
      (G j).continuous.measurable ((G j).coeFn_toLp 2 volume))
  have hI : ∀ᵐ x : DVec n ∂volume, ∀ j : ℕ, actualHilbertPV v (G j) x=H (g j) x :=
    ae_all_iff.mpr (fun j => actualHilbertPV_eq_sign_multiplier_schwartz v hv (G j))
  filter_upwards [hG,hD,hE,hF,hI] with x hx hDx hEx hFx hIx
  exact actualHilbertPV_pointwise_from_approx v hv u G x hx.1 hx.2 hDx hEx hFx hIx

/-- For every actual L² input the original PV value equals the completed
sign multiplier, including the original all-real radii limit semantics. -/
theorem actualHilbertPV_eq_sign_multiplier_all_L2 {n : ℕ} (v : DVec n) (hv : v≠0) (u : ActualL2 n) :
    actualHilbertPV v u=ᵐ[volume](actualFourierMultiplier (actualHilbertSymbol v) u : DVec n→ℂ) := by
  filter_upwards [actualHilbertPV_exists_all_L2 v hv u] with x hx
  unfold actualHilbertPV
  let z := actualFourierMultiplier (actualHilbertSymbol v) u x
  have H : ∃ h, HasActualHilbertPV v u x h := ⟨z,hx⟩
  rw [dif_pos H]
  exact tendsto_nhds_unique (Classical.choose_spec H) hx

theorem actualHilbertPV_exists_measurable_L2 {n : ℕ} (v : DVec n) (hv : v≠0)
    {f : DInput n} (hf : Measurable f) (hL : MemLp f 2 volume) :
    ∀ᵐ x : DVec n ∂volume,
      HasActualHilbertPV v f x (actualFourierMultiplier (actualHilbertSymbol v) (hL.toLp f) x) := by
  let u := hL.toLp f
  filter_upwards [actualHilbertTrunc_all_congr_ae v (Lp.stronglyMeasurable u).measurable hf hL.coeFn_toLp,
    actualHilbertPV_exists_all_L2 v hv u] with x hx hPV
  unfold HasActualHilbertPV at *
  exact hPV.congr (fun r=>hx r)

theorem actualHilbertPV_eq_sign_multiplier_measurable_L2 {n : ℕ} (v : DVec n) (hv : v≠0)
    {f : DInput n} (hf : Measurable f) (hL : MemLp f 2 volume) :
    actualHilbertPV v f=ᵐ[volume](actualFourierMultiplier (actualHilbertSymbol v) (hL.toLp f) : DVec n→ℂ) := by
  filter_upwards [actualHilbertPV_exists_measurable_L2 v hv hf hL] with x hx
  unfold actualHilbertPV
  let z := actualFourierMultiplier (actualHilbertSymbol v) (hL.toLp f) x
  have H : ∃ h, HasActualHilbertPV v f x h := ⟨z,hx⟩
  rw [dif_pos H]
  exact tendsto_nhds_unique (Classical.choose_spec H) hx

theorem actualHilbertPV_measurable_L2_bound {n : ℕ} (v : DVec n) (hv : v≠0)
    {f : DInput n} (hf : Measurable f) (hL : MemLp f 2 volume) :
    ∃ hPV : MemLp (actualHilbertPV v f) 2 volume,
      ‖hPV.toLp (actualHilbertPV v f)‖≤‖hL.toLp f‖ := by
  let H := actualFourierMultiplier (actualHilbertSymbol v) (hL.toLp f)
  have he := actualHilbertPV_eq_sign_multiplier_measurable_L2 v hv hf hL
  let hPV : MemLp (actualHilbertPV v f) 2 volume := (Lp.memLp H).ae_eq he.symm
  refine ⟨hPV,?_⟩
  have HE : hPV.toLp (actualHilbertPV v f)=H := by
    apply Lp.ext
    exact hPV.coeFn_toLp.trans he
  rw [HE]
  exact (actualFourierMultiplier_norm_le (actualHilbertSymbol v) (hL.toLp f)).trans_eq (one_mul _)

theorem actualHilbertMaxTrunc_measurable_L2_square_bound {n : ℕ} (v : DVec n) (hv : v≠0)
    {f : DInput n} (hf : Measurable f) (hL : MemLp f 2 volume) :
    (∫⁻ x,(actualHilbertMaxTrunc v f x)^2)≤163840*(∫⁻ x,‖f x‖ₑ^2) := by
  let u := hL.toLp f
  have HE : actualHilbertMaxTrunc v u=ᵐ[volume]actualHilbertMaxTrunc v f := by
    filter_upwards [actualHilbertTrunc_all_congr_ae v (Lp.stronglyMeasurable u).measurable hf hL.coeFn_toLp] with x hx
    unfold actualHilbertMaxTrunc
    simp_rw [hx]
  have H1 : (∫⁻ x,(actualHilbertMaxTrunc v f x)^2)=∫⁻ x,(actualHilbertMaxTrunc v u x)^2 := by
    apply lintegral_congr_ae
    filter_upwards [HE] with x hx
    rw [hx]
  have H2 : (∫⁻ x,‖f x‖ₑ^2)=∫⁻ x,‖u x‖ₑ^2 := by
    apply lintegral_congr_ae
    filter_upwards [hL.coeFn_toLp] with x hx
    rw [hx]
  rw [H1,H2]
  exact actualHilbertMaxTrunc_square_bound v hv u

end
end R411
