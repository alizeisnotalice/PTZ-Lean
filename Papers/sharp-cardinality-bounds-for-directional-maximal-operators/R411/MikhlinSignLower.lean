import R411.ThinWeakAll
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace ContDiff
noncomputable section
set_option maxHeartbeats 500000

def actualSign1D (s : ℝ) : ℂ :=
  -Complex.I*(if s<0 then -1 else if 0<s then 1 else 0)

lemma actualSign1D_pos {s : ℝ} (hs : 0<s) : actualSign1D s= -Complex.I := by
  simp [actualSign1D,hs,not_lt_of_ge hs.le]
lemma actualSign1D_neg {s : ℝ} (hs : s<0) : actualSign1D s=Complex.I := by simp [actualSign1D,hs]

lemma iteratedDeriv_constant_succ (j : ℕ) (c : ℂ) (s : ℝ) :
    iteratedDeriv (j+1) (fun _ : ℝ=>c) s=0 := by
  induction j generalizing s with
  | zero => simp [iteratedDeriv_succ]
  | succ j ih =>
    rw [iteratedDeriv_succ,show iteratedDeriv (j+1) (fun _ : ℝ=>c)=fun _=>0 from funext ih]
    simp

lemma actualSign1D_mikhlin (n : ℕ) : ActualMikhlinCondition n 1 actualSign1D := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold actualSign1D
    exact measurable_const.mul (measurable_const.piecewise (measurableSet_lt measurable_id measurable_const)
      (measurable_const.piecewise (measurableSet_lt measurable_const measurable_id) measurable_const))
  · exact contDiffOn_const.congr (fun s hs=>actualSign1D_pos hs)
  · exact contDiffOn_const.congr (fun s hs=>actualSign1D_neg hs)
  · intro j hj s hs
    rcases lt_or_gt_of_ne hs with hs'|hs'
    · have HE : actualSign1D=ᶠ[nhds s] (fun _=>Complex.I) :=
        (show ∀ᶠ t : ℝ in nhds s,t∈Iio 0 from Iio_mem_nhds hs').mono (fun t ht=>actualSign1D_neg ht)
      rw [HE.iteratedDeriv_eq j]
      cases j with
      | zero => simp
      | succ j => rw [iteratedDeriv_constant_succ, norm_zero,mul_zero]; norm_num
    · have HE : actualSign1D=ᶠ[nhds s] (fun _=> -Complex.I) :=
        (show ∀ᶠ t : ℝ in nhds s,t∈Ioi 0 from Ioi_mem_nhds hs').mono (fun t ht=>actualSign1D_pos ht)
      rw [HE.iteratedDeriv_eq j]
      cases j with
      | zero => simp
      | succ j => rw [iteratedDeriv_constant_succ, norm_zero,mul_zero]; norm_num

lemma actualSign1D_symbol_eq {n : ℕ} (v : DVec n) (f : ActualL2 n) :
    actualFourierMultiplier (actualMikhlinSymbol 1 actualSign1D (actualSign1D_mikhlin n) v) f =
      actualFourierMultiplier (actualHilbertSymbol v) f := by
  apply (actualFourierL2 n).injective
  apply Lp.ext
  filter_upwards [actualFourierMultiplier_freq_ae (actualMikhlinSymbol 1 actualSign1D (actualSign1D_mikhlin n) v) f,
    actualFourierMultiplier_freq_ae (actualHilbertSymbol v) f] with ξ h1 h2
  rw [h1,h2]
  congr 1
  change (if inner ℝ ξ v=0 then 0 else actualSign1D (inner ℝ ξ v))=actualSign1D (inner ℝ ξ v)
  by_cases h : inner ℝ ξ v=0
  · rw [if_pos h,h]; simp [actualSign1D]
  · rw [if_neg h]

def smoothRadialBump (n : ℕ) (δ : ℝ) (hd : 0<δ) : ContDiffBump (0:DVec n) :=
  ⟨2*δ,3*δ,by positivity,by linarith⟩

def compactSmoothSchwartz {n : ℕ} (f : DInput n) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) : 𝓢(DVec n,ℂ) where
  toFun := f
  smooth' := hf
  decay' k j := by
    let g : DVec n→ℝ := fun x=>‖x‖^k*‖iteratedFDeriv ℝ j f x‖
    have hj : (j:WithTop ℕ∞) ≤ (∞:WithTop ℕ∞) := by exact_mod_cast (le_top : (j:ℕ∞)≤⊤)
    have hcont : Continuous (fun x=>iteratedFDeriv ℝ j f x) := hf.continuous_iteratedFDeriv hj
    have hc : Continuous g := (continuous_norm.pow k).mul hcont.norm
    have hcs : HasCompactSupport g := (hfc.iteratedFDeriv (𝕜:=ℝ) j).norm.mul_left
    obtain ⟨C,hC⟩ := hc.bounded_above_of_compact_support hcs
    refine ⟨C,fun x=>?_⟩
    exact (le_abs_self (g x)).trans (by simpa [Real.norm_eq_abs] using hC x)

def smoothRadialTest (n : ℕ) (δ : ℝ) (hd : 0<δ) : 𝓢(DVec n,ℂ) :=
  compactSmoothSchwartz (fun x=>(smoothRadialBump n δ hd x:ℂ))
    (Complex.ofRealCLM.contDiff.comp (smoothRadialBump n δ hd).contDiff)
    ((smoothRadialBump n δ hd).hasCompactSupport.comp_left Complex.ofReal_zero)

@[simp] lemma smoothRadialTest_apply (n : ℕ) (δ : ℝ) (hd : 0<δ) (x : DVec n) :
    smoothRadialTest n δ hd x=(smoothRadialBump n δ hd x:ℂ) := rfl

lemma smoothRadial_norm_le_radialTest {n : ℕ} (δ : ℝ) (hd : 0<δ) (x : DVec n) :
    ‖smoothRadialTest n δ hd x‖≤‖radialTest δ x‖ := by
  by_cases hx : x∈ball (0:DVec n) (3*δ)
  · rw [smoothRadialTest_apply,radialTest,indicator_of_mem hx,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (smoothRadialBump n δ hd).nonneg,norm_one]
    exact (smoothRadialBump n δ hd).le_one
  · have h0 : (smoothRadialBump n δ hd) x=0 :=
      (smoothRadialBump n δ hd).zero_of_le_dist (not_lt.mp hx)
    simp [h0,radialTest,hx]

lemma smoothRadial_inputLp_le {n : ℕ} (δ : ℝ) (hd : 0<δ) :
    ENNReal.ofReal ‖schwartzEmbed n (smoothRadialTest n δ hd)‖≤actualInputLp 2 (radialTest (n:=n) δ) := by
  let F := smoothRadialTest n δ hd
  have H : (∫⁻ x, ‖F x‖ₑ^2)≤∫⁻ x : DVec n, ‖radialTest δ x‖ₑ^2 := by
    apply lintegral_mono
    intro x
    apply pow_le_pow_left'
    simp_rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (smoothRadial_norm_le_radialTest δ hd x)
  have HE := actualL2_norm_sq_energy (schwartzEmbed n F)
  rw [lintegral_congr_ae (by
    filter_upwards [F.coeFn_toLp 2 volume] with x hx
    change ‖F.toLp 2 volume x‖ₑ^2=_
    rw [hx])] at HE
  have HH := ENNReal.rpow_le_rpow (HE.trans_le H) (by norm_num : 0≤(1/2:ℝ))
  rw [ENNReal.ofReal_pow (norm_nonneg _),← ENNReal.rpow_natCast,← ENNReal.rpow_mul] at HH
  norm_num at HH
  simpa [actualInputLp,actualOutputLp,ENNReal.rpow_two] using HH

lemma smoothRadialHilbert_pointwise {n : ℕ} {δ : ℝ} (hd : 0<δ) (hd1 : δ≤1/32)
    {x v : DVec n} (hx0 : (1/4:ℝ)≤‖x‖) (hx1 : ‖x‖≤1/2)
    (hv : ‖v‖=1) (hnear : ‖v-‖x‖⁻¹•x‖≤δ) :
    ENNReal.ofReal (2*δ/Real.pi)≤‖actualHilbertPV v (smoothRadialTest n δ hd) x‖ₑ := by
  let F := smoothRadialTest n δ hd
  let b := smoothRadialBump n δ hd
  let G : ℝ→ℝ := fun t=>t⁻¹*b (x-t•v)
  have hS := radialFiberSupport_bounded hd hd1 hx0 hx1 hv hnear
  have hin := radialFiberSupport_contains hd (by linarith : 0<‖x‖) hx1 hv hnear
  have hzero (t : ℝ) (ht : t∉radialFiberSupport δ x v) : b (x-t•v)=0 :=
    b.zero_of_le_dist (not_lt.mp ht)
  have hG0 : ∀ t,0≤G t := by
    intro t
    by_cases ht : t∈radialFiberSupport δ x v
    · exact mul_nonneg (inv_nonneg.mpr (by linarith [(hS ht).1])) b.nonneg
    · simp [G,hzero t ht]
  have hG : Integrable G := by
    apply (radialFiberRealIntegrand_integrable hS).mono'
      (measurable_id.inv.mul ((b.contDiff (n:=⊤)).continuous.measurable.comp (by fun_prop))).aestronglyMeasurable
    filter_upwards with t
    change ‖G t‖≤radialFiberRealIntegrand δ x v t
    rw [Real.norm_eq_abs,abs_of_nonneg (hG0 t)]
    by_cases ht : t∈radialFiberSupport δ x v
    · rw [radialFiberRealIntegrand,indicator_of_mem ht]
      exact mul_le_of_le_one_right (inv_nonneg.mpr (by linarith [(hS ht).1])) b.le_one
    · simp [G,hzero t ht,radialFiberRealIntegrand,ht]
  let J := Icc (‖x‖-δ) (‖x‖+δ)
  have hJ : Integrable (J.indicator (fun _=>1:ℝ→ℝ)) :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp [J,Real.volume_Icc]))
  have hL : 2*δ≤∫ t,G t := by
    have H := integral_mono hJ hG (show J.indicator (fun _=>1:ℝ→ℝ)≤G from by
      intro t
      by_cases ht : t∈J
      · have ht' : |t-‖x‖|≤δ := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
        have Hdist := radial_lower_dist_le (by linarith : 0<‖x‖) hx1 hnear ht' hv
        have hb1 : b (x-t•v)=1 := b.one_of_mem_closedBall (by
          change ‖x-t•v-0‖≤2*δ
          simp only [sub_zero]; linarith)
        rw [indicator_of_mem ht]
        unfold G
        rw [hb1,mul_one]
        exact (one_le_inv₀ (by linarith [(hS (hin ht)).1])).mpr (hS (hin ht)).2
      · rw [indicator_of_notMem ht]
        exact hG0 t)
    rw [integral_indicator measurableSet_Icc,integral_const,Measure.real,Measure.restrict_apply MeasurableSet.univ,
      univ_inter,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith),smul_eq_mul,mul_one] at H
    linarith
  have hPV : actualHilbertPV v F x = ((Real.pi⁻¹*(∫ t,G t):ℝ):ℂ) := by
    have hva : v≠0 := norm_ne_zero_iff.mp (by rw [hv]; norm_num)
    rw [schwartz_actualHilbertPV_eq v hva F x,schwartzHilbertValue]
    have HG : (∫ t in Ioi (0:ℝ),oddLineQuotient v F x t)=∫ t,(G t:ℂ) := by
      rw [← integral_indicator measurableSet_Ioi]
      apply integral_congr_ae
      filter_upwards with t
      by_cases ht : 0<t
      · have htneg : -t∉radialFiberSupport δ x v := by
          intro ht'; linarith [(hS ht').1]
        have Hzero : b (x+t•v)=0 := by simpa [neg_smul] using hzero (-t) htneg
        rw [indicator_of_mem (show t∈Ioi (0:ℝ) from ht),oddLineQuotient]
        change (t:ℂ)⁻¹*(↑(b (x-t•v))-↑(b (x+t•v)))=↑(t⁻¹*b (x-t•v))
        simp [Hzero]
      · have htno : t∉radialFiberSupport δ x v := fun ht'=>by linarith [(hS ht').1]
        rw [indicator_of_notMem (show t∉Ioi (0:ℝ) from ht)]
        simp [G,hzero t htno]
    rw [HG,integral_complex_ofReal,Complex.ofReal_mul,Complex.ofReal_inv]
  change ENNReal.ofReal (2*δ/Real.pi)≤‖actualHilbertPV v F x‖ₑ
  rw [hPV,← ofReal_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg
    (inv_nonneg.mpr Real.pi_pos.le) (integral_nonneg hG0))]
  exact ENNReal.ofReal_le_ofReal (by rw [div_eq_mul_inv,mul_comm (2*δ)]; gcongr)

lemma smoothRadial_embed_nonzero {n : ℕ} (δ : ℝ) (hd : 0<δ) :
    schwartzEmbed n (smoothRadialTest n δ hd)≠0 := by
  intro h
  have hf : smoothRadialTest n δ hd=0 := (SchwartzMap.injective_toLp 2 volume) (by exact h)
  have h1 := congrFun (congrArg DFunLike.coe hf) (0:DVec n)
  change (smoothRadialBump n δ hd (0:DVec n):ℂ)=0 at h1
  rw [(smoothRadialBump n δ hd).one_of_mem_closedBall (mem_closedBall_self (by
    change 0≤2*δ; positivity)),Complex.ofReal_one] at h1
  exact one_ne_zero h1

end
end R411
