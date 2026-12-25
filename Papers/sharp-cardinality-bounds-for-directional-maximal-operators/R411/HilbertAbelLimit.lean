import R411.HilbertAbelKernel
namespace R411
open MeasureTheory Set Filter
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

def abelDelta (j : ℕ) : ℝ := 1/((j:ℝ)+1)
lemma abelDelta_pos (j : ℕ) : 0<abelDelta j := by unfold abelDelta; positivity
lemma abelDelta_le_one (j : ℕ) : abelDelta j≤1 := by
  unfold abelDelta
  apply (div_le_iff₀ (by positivity)).2
  linarith [show 0≤(j:ℝ) by positivity]
lemma abelDelta_tendsto : Tendsto abelDelta atTop (nhds 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

lemma abelSin_tail_error (ε b r : ℝ) (he : 0<ε) (hr : 0<r) :
    |(∫ t in Ioi r, Real.exp (-ε*t)*Real.sin (b*t)/t)-abelSin ε b|≤ |b| *r := by
  let g : ℝ→ℝ := fun t=>Real.exp (-ε*t)*Real.sin (b*t)/t
  have hg : IntegrableOn g (Ioi 0) := abelSin_integrable ε b he
  have hset : Ioi (0:ℝ)=Ioc 0 r ∪ Ioi r := by
    ext t
    simp
    constructor
    · intro ht; by_cases H : t≤r
      · exact Or.inl ⟨ht,H⟩
      · exact Or.inr (lt_of_not_ge H)
    · intro ht; rcases ht with h|h; exact h.1; exact hr.trans h
  have h0 := hg.mono_set (show Ioc 0 r⊆Ioi 0 from fun t ht=>ht.1)
  have h1 := hg.mono_set (Ioi_subset_Ioi hr.le)
  have H : abelSin ε b = (∫ t in Ioc 0 r,g t)+(∫ t in Ioi r,g t) := by
    change (∫ t in Ioi 0,g t)=_
    rw [hset,setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi h0 h1]
  rw [H]
  change |(∫ t in Ioi r,g t)-((∫ t in Ioc 0 r,g t)+(∫ t in Ioi r,g t))|≤_
  rw [show (∫ t in Ioi r,g t)-((∫ t in Ioc 0 r,g t)+(∫ t in Ioi r,g t))=-(∫ t in Ioc 0 r,g t) by ring,abs_neg,← Real.norm_eq_abs]
  have HM : (volume:Measure ℝ) (Ioc 0 r) < ⊤ := measure_Ioc_lt_top
  have Hbound : ∀ t ∈ Ioc (0:ℝ) r, ‖g t‖≤|b| := by
    intro t ht
    have ht' : 0<t := ht.1
    unfold g
    rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos ht']
    apply (div_le_iff₀ ht').2
    calc
      _ ≤ Real.exp (-ε*t)*|b*t| := mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (Real.exp_pos _).le
      _ ≤ 1*|b*t| := mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by nlinarith)) (abs_nonneg _)
      _ = _ := by rw [one_mul,abs_mul,abs_of_pos ht']
  have H' := norm_setIntegral_le_of_norm_le_const HM Hbound
  simpa [Measure.real,Real.volume_Ioc,sub_zero,hr.le] using H'

def abelExact (ε s : ℝ) : ℂ :=
  (-2*Complex.I/(Real.pi:ℂ))*(Real.arctan (2*Real.pi*s/ε):ℂ)

lemma abelExact_norm (ε s : ℝ) : ‖abelExact ε s‖≤1 := by
  unfold abelExact
  rw [norm_mul,norm_div,norm_mul,norm_neg,Complex.norm_two,Complex.norm_I,mul_one,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_real,Real.norm_eq_abs]
  have H : |Real.arctan (2*Real.pi*s/ε)|≤Real.pi/2 :=
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le,(Real.arctan_lt_pi_div_two _).le⟩
  calc _ ≤ 2/Real.pi*(Real.pi/2) := mul_le_mul_of_nonneg_left H (by positivity)
       _ = 1 := by field_simp [Real.pi_ne_zero]

lemma abelKernel_fourier_error (ε r s : ℝ) (he : 0<ε) (hr : 0<r) :
    ‖𝓕 (abelKernel ε r) s-abelExact ε s‖≤4*|s| *r := by
  rw [abelKernel_fourier ε r s he hr,abelExact,← mul_sub,← Complex.ofReal_sub,norm_mul,norm_div,norm_mul,
    norm_neg,Complex.norm_two,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,Complex.norm_real,Real.norm_eq_abs]
  rw [← abelSin_eq_arctan ε (2*Real.pi*s) he]
  have H := abelSin_tail_error ε (2*Real.pi*s) r he hr
  refine (mul_le_mul_of_nonneg_left H (show 0≤2/Real.pi by positivity)).trans_eq ?_
  rw [abs_mul,abs_mul,abs_of_pos Real.pi_pos,show |(2:ℝ)|=2 by norm_num]
  field_simp [Real.pi_ne_zero]
  ring

lemma abelExact_tendsto (s : ℝ) :
    Tendsto (fun j=>abelExact (abelDelta j) s) atTop
      (nhds (-Complex.I*(if s<0 then -1 else if 0<s then 1 else 0))) := by
  have harg : ∀ j, 2*Real.pi*s/abelDelta j= (2*Real.pi*s)*((j:ℝ)+1) := by
    intro j
    unfold abelDelta
    field_simp [show (j:ℝ)+1≠0 by positivity]
  have hc : Tendsto (fun j : ℕ=>(j:ℝ)+1) atTop atTop := by
    have H := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
    exact H.congr (fun j=>by simp [Function.comp_def])
  by_cases hs : s<0
  · have H := Real.tendsto_arctan_atBot.comp (hc.atTop_mul_neg (show 2*Real.pi*s<0 by nlinarith [Real.pi_pos]) tendsto_const_nhds)
    have H' : Tendsto (fun j : ℕ=>Real.arctan (2*Real.pi*s/abelDelta j)) atTop (nhds (-(Real.pi/2))) := by
      apply (H.mono_right nhdsWithin_le_nhds).congr
      intro j
      simp only [Function.comp_apply,harg]
      congr 1
      ring
    have HT := H'.ofReal.const_mul (-2*Complex.I/(Real.pi:ℂ))
    simp only [if_pos hs]
    convert HT using 1 <;> simp [abelExact]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    ring
  · by_cases hs' : 0<s
    · have H := Real.tendsto_arctan_atTop.comp (Filter.Tendsto.const_mul_atTop (show 0<2*Real.pi*s by positivity) hc)
      have H' : Tendsto (fun j : ℕ=>Real.arctan (2*Real.pi*s/abelDelta j)) atTop (nhds (Real.pi/2)) := by
        apply (H.mono_right nhdsWithin_le_nhds).congr
        intro j
        simp only [Function.comp_apply,harg]
      have HT := H'.ofReal.const_mul (-2*Complex.I/(Real.pi:ℂ))
      simp only [if_neg hs,if_pos hs']
      convert HT using 1 <;> simp [abelExact]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
      ring
    · have H : s=0 := by linarith
      subst s
      simp [abelExact,tendsto_const_nhds]

lemma abelKernel_fourier_tendsto (s : ℝ) :
    Tendsto (fun j=>𝓕 (abelKernel (abelDelta j) (abelDelta j)) s) atTop
      (nhds (-Complex.I*(if s<0 then -1 else if 0<s then 1 else 0))) := by
  have H : Tendsto (fun j=>𝓕 (abelKernel (abelDelta j) (abelDelta j)) s-abelExact (abelDelta j) s)
      atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    apply squeeze_zero (fun j=>norm_nonneg _) (fun j=>abelKernel_fourier_error _ _ _ (abelDelta_pos j) (abelDelta_pos j))
    simpa using abelDelta_tendsto.const_mul (4*|s|)
  have H' := H.add (abelExact_tendsto s)
  simpa using H'

lemma abelKernel_fourier_bound (s : ℝ) (j : ℕ) :
    ‖𝓕 (abelKernel (abelDelta j) (abelDelta j)) s‖≤1+4*|s| := by
  let z := abelExact (abelDelta j) s
  calc
    _ = ‖(𝓕 (abelKernel (abelDelta j) (abelDelta j)) s-z)+z‖ := by rw [sub_add_cancel]
    _ ≤ ‖𝓕 (abelKernel (abelDelta j) (abelDelta j)) s-z‖+‖z‖ := norm_add_le _ _
    _ ≤ 4*|s| *abelDelta j+1 := add_le_add (abelKernel_fourier_error _ _ _ (abelDelta_pos j) (abelDelta_pos j)) (abelExact_norm _ _)
    _ ≤ _ := by nlinarith [abelDelta_le_one j,mul_le_mul_of_nonneg_left (abelDelta_le_one j) (show 0≤4*|s| by positivity)]

/-- Simultaneous damping and sharp truncation converge to the true physical
PV on every Schwartz input, pointwise at every x. -/
lemma actualLineConv_abel_tendsto {n : ℕ} (v : DVec n) (hv : v≠0)
    (f : 𝓢(DVec n,ℂ)) (x : DVec n) :
    Tendsto (fun j=>actualLineConv v (abelKernel (abelDelta j) (abelDelta j)) f x) atTop
      (nhds (schwartzHilbertValue v f x)) := by
  let μ := (volume:Measure ℝ).restrict (Ioi 0)
  let g := oddLineQuotient v f x
  have hg : Integrable g μ := oddLineQuotient_integrable v hv f x
  have H : Tendsto (fun j : ℕ=>∫ t, (Ioi (abelDelta j)).indicator
      (fun t=>(Real.exp (-abelDelta j*t):ℂ)*g t) t ∂μ)
      atTop (nhds (∫ t,g t ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun t=>‖g t‖)
    · intro j
      exact ((by fun_prop : Measurable (fun t : ℝ=>(Real.exp (-abelDelta j*t):ℂ))).mul
        (oddLineQuotient_measurable v f x)).aestronglyMeasurable.indicator measurableSet_Ioi
    · exact hg.norm
    · intro j
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
      by_cases Ht : t∈Ioi (abelDelta j)
      · rw [indicator_of_mem Ht,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
        exact (mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (by
          have ht' : 0<t := ht
          nlinarith [abelDelta_pos j])) (norm_nonneg _)).trans_eq (one_mul _)
      · rw [indicator_of_notMem Ht,norm_zero]; exact norm_nonneg _
    · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
      have ht' : 0<t := ht
      have HA := abelDelta_tendsto.neg.mul_const t
      have HB := ((Real.continuous_exp.tendsto _).comp HA).ofReal.mul (tendsto_const_nhds (x:=g t))
      have HC : Tendsto (fun j=> (Real.exp (-abelDelta j*t):ℂ)*g t) atTop (nhds (g t)) := by simpa using HB
      apply HC.congr'
      filter_upwards [abelDelta_tendsto.eventually (Iio_mem_nhds ht')] with j hj
      rw [indicator_of_mem (show t∈Ioi (abelDelta j) from hj)]
  have H' := H.const_mul ((Real.pi:ℂ)⁻¹)
  apply H'.congr
  intro j
  rw [actualLineConv_abel_pair v _ _ (abelDelta_pos j) (abelDelta_pos j) f x,
    integral_indicator measurableSet_Ioi]
  change ((Real.pi:ℂ)⁻¹)*(∫ t in Ioi (abelDelta j), (Real.exp (-abelDelta j*t):ℂ)*g t ∂volume.restrict (Ioi 0))=_
  rw [Measure.restrict_restrict measurableSet_Ioi,inter_eq_left.mpr (Ioi_subset_Ioi (abelDelta_pos j).le)]

end
end R411
