import R17.SweptKernel

namespace R17
open MeasureTheory Set Metric Real Filter
open scoped ENNReal NNReal Classical
noncomputable section
set_option maxHeartbeats 1900000
variable {d:ℕ}

/-- Explicit modulus constant controlled by the real support radius,
Lipschitz modulus and L¹ norm; this is essential for uniformity across
the actual maximizing centers and velocities. -/
def translationConstant (f:X d→ℝ) (K:ℝ≥0) (R:ℝ):ℝ :=
  max ((volume (closedBall (0:X d) (R+1))).toReal*(K:ℝ)) (2*∫ x,|f x| ∂volume)

theorem compact_lip_L1_translation_explicit {f:X d→ℝ} {K:ℝ≥0}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f)
    (R:ℝ) (hR:tsupport f⊆closedBall 0 R) :
    ∀ h:X d,
      (∫ x,|f (x+h)-f x| ∂volume)≤translationConstant f K R*min 1 ‖h‖ := by
  let W:=closedBall (0:X d) (R+1)
  let C₁:ℝ:=(volume W).toReal*(K:ℝ)
  let C₂:ℝ:=2*∫ x,|f x| ∂volume
  change ∀ h:X d, (∫ x,|f (x+h)-f x| ∂volume)≤ max C₁ C₂*min 1 ‖h‖
  intro h
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hS
  have hi:Integrable (fun x=>f (x+h)) volume :=
    ((measurePreserving_add_right (volume:Measure (X d)) h).integrable_comp_emb
      (measurableEmbedding_addRight _)).mpr hfi
  have hdiff:Integrable (fun x=>|f (x+h)-f x|) volume := (hi.sub hfi).abs
  by_cases hh:‖h‖≤1
  · rw [min_eq_right hh]
    have hs : ∀ x, |f (x+h)-f x|≤W.indicator (fun _=>(K:ℝ)*‖h‖) x := by
      intro x
      by_cases hx:x∈W
      · rw [indicator_of_mem hx]
        exact by simpa [Real.dist_eq,dist_eq_norm] using hf.dist_le_mul (x+h) x
      · rw [indicator_of_notMem hx]
        have hn : R+1<‖x‖ := lt_of_not_ge (by intro H;apply hx;simpa [W] using H)
        have hxR : x∉closedBall (0:X d) R := by
          intro H
          have h' : ‖x‖≤R:=by simpa using H
          linarith
        have hyR : x+h∉closedBall (0:X d) R := by
          intro H
          have h':‖x+h‖≤R:=by simpa using H
          have ht:‖x‖≤‖x+h‖+‖h‖:=by simpa using norm_sub_le (x+h) h
          linarith
        have hx0 : f x=0 := by
          by_contra hfn
          exact hxR (hR (subset_tsupport f hfn))
        have hy0 : f (x+h)=0 := by
          by_contra hfn
          exact hyR (hR (subset_tsupport f hfn))
        simp [hx0,hy0]
    have hI : Integrable (W.indicator (fun _=>(K:ℝ)*‖h‖)) volume := by
      rw [integrable_indicator_iff (show MeasurableSet W from measurableSet_closedBall)]
      exact integrableOn_const measure_closedBall_lt_top.ne
    have hmono:=integral_mono hdiff hI hs
    rw [integral_indicator (show MeasurableSet W from measurableSet_closedBall),setIntegral_const,
      smul_eq_mul] at hmono
    have H:(∫ x,|f (x+h)-f x| ∂volume)≤C₁*‖h‖:=by
      simpa [C₁,Measure.real_def,mul_assoc] using hmono
    exact H.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rw [min_eq_left (le_of_not_ge hh),mul_one]
    have hmono := integral_mono hdiff (hi.abs.add hfi.abs) (fun x=>abs_sub _ _)
    change (∫ x,|f (x+h)-f x| ∂volume)≤(∫ x,|f (x+h)|+|f x| ∂volume) at hmono
    rw [integral_add hi.abs hfi.abs,integral_translate_abs_eq] at hmono
    exact (show (∫ x,|f (x+h)-f x| ∂volume)≤C₂ by dsimp [C₂];linarith).trans (le_max_right _ _)

theorem centerKernel_modulus_explicit {f κ:X d→ℝ} {K:ℝ≥0} {B:ℝ}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f)
    (hκ:Measurable κ) (hB:0≤B) (hKb:∀ y,‖κ y‖≤B) :
    ∀ (R:ℝ),tsupport f⊆closedBall 0 R → ∀ {u:ℝ},u≠0 → ∀ y h:X d,
      |centerKernel f κ u (y+h)-centerKernel f κ u y|≤
        B*translationConstant f K R*min 1 (‖h‖/|u|) := by
  intro R hR
  have hmod:=compact_lip_L1_translation_explicit hf hS R hR
  intro u hu y h
  rw [centerKernel_shift_identity f κ hu,centerKernel]
  let k:=u⁻¹ • h
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hS
  have hi:Integrable (fun z=>f (z-k)) volume := by
    simpa only [sub_eq_add_neg] using
      ((measurePreserving_add_right (volume:Measure (X d)) (-k)).integrable_comp_emb
        (measurableEmbedding_addRight _)).mpr hfi
  have h1:=centerKernel_integrable hB hκ hKb hi u y
  have h2:=centerKernel_integrable hB hκ hKb hfi u y
  rw [←integral_sub h1 h2,←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hI : Integrable (fun z=>|f (z-k)-f z| *B) volume :=
    (hi.sub hfi).abs.mul_const B
  have hdiff:Integrable (fun z=>‖f (z-k)*κ (y+u • z)-f z*κ (y+u • z)‖) volume :=
    (h1.sub h2).norm
  have hm:=integral_mono hdiff hI (fun z=>by
    rw [←sub_mul,norm_mul,Real.norm_eq_abs (f (z-k)-f z)]
    exact mul_le_mul_of_nonneg_left (hKb _) (abs_nonneg _))
  rw [integral_mul_const] at hm
  have he : ‖-k‖=‖h‖/|u| := by
    dsimp [k]
    rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_inv,div_eq_inv_mul]
  have hh := hmod (-k)
  rw [he] at hh
  have H := mul_le_mul_of_nonneg_right hh hB
  have heq : (fun z=>|f (z+-k)-f z|)=(fun z=>|f (z-k)-f z|) := by funext z;simp only [sub_eq_add_neg]
  rw [heq] at H
  exact hm.trans (by linarith)


theorem sweptKernel_half_holder_explicit {f κ:X d→ℝ} {K:ℝ≥0} {B ε:ℝ}
    (hf:LipschitzWith K f) (hS:HasCompactSupport f)
    (hκ:Measurable κ) (hB:0≤B) (hKb:∀y,‖κ y‖≤B) (he:0<ε):
    ∀ (R:ℝ),tsupport f⊆closedBall 0 R → ∀ v y h:X d,∀{t:ℝ},0≤t → t≤1 →
      |sweptKernel f κ ε v (y+h) t-sweptKernel f κ ε v y t|≤
      B*translationConstant f K R*(1+ε⁻¹)*Real.sqrt ‖h‖ := by
  intro R hR
  let C:=translationConstant f K R
  have hC:0≤C := by
    dsimp [C,translationConstant]
    exact (mul_nonneg ENNReal.toReal_nonneg K.coe_nonneg).trans (le_max_left _ _)
  have hmod : ∀ {u:ℝ},u≠0 → ∀ y h:X d,
      |centerKernel f κ u (y+h)-centerKernel f κ u y|≤B*C*min 1 (‖h‖/|u|) :=
    centerKernel_modulus_explicit hf hS hκ hB hKb R hR
  intro v y h t ht ht1
  have hfi : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hS
  have hfm := hf.continuous.measurable
  let A:ℝ→ℝ := fun l=>centerKernel f κ (ε*l) (y+h+l • v)
  let A':ℝ→ℝ := fun l=>centerKernel f κ (ε*l) (y+l • v)
  have hI := sweptKernel_integrable hfi hfm hκ hB hKb ε v (y+h) t
  have hI' := sweptKernel_integrable hfi hfm hκ hB hKb ε v y t
  let ρ:=Real.sqrt ‖h‖
  have hρ:0≤ρ:=Real.sqrt_nonneg _
  have hρ2:ρ^2=‖h‖:=Real.sq_sqrt (norm_nonneg _)
  let F:ℝ→ℝ:=fun l=>(Ioc 0 ρ).indicator (fun _=>B*C) l+B*C*(ρ/ε)
  have hF : IntegrableOn F (Ioc 0 t) volume := by
    apply Integrable.add
    · apply Integrable.integrableOn
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact integrableOn_const measure_Ioc_lt_top.ne
    · exact integrableOn_const measure_Ioc_lt_top.ne
  have hdom : ∀ l∈Ioc 0 t,‖A l-A' l‖≤F l := by
    intro l hl
    have hlp:0<l:=hl.1
    have he' : 0<ε*l:=mul_pos he hlp
    have HH := hmod he'.ne' (y+l • v) h
    rw [show y+l • v+h=y+h+l • v by abel,abs_of_pos he'] at HH
    change |A l-A' l|≤_ at HH
    rw [Real.norm_eq_abs]
    refine HH.trans ?_
    by_cases hx:l≤ρ
    · dsimp [F]
      rw [indicator_of_mem (show l∈Ioc 0 ρ from ⟨hlp,hx⟩)]
      have H := mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (‖h‖/(ε*l))) (mul_nonneg hB hC)
      linarith [mul_nonneg (mul_nonneg hB hC) (div_nonneg hρ he.le)]
    · dsimp [F]
      rw [indicator_of_notMem (show l∉Ioc 0 ρ from fun h=>hx h.2),zero_add]
      have H : ‖h‖/(ε*l)≤ρ/ε:=by
        apply (div_le_div_iff₀ he' he).mpr
        rw [←hρ2]
        nlinarith [mul_le_mul_of_nonneg_left (le_of_not_ge hx) (mul_nonneg he.le hρ)]
      exact mul_le_mul_of_nonneg_left ((min_le_right _ _).trans H) (mul_nonneg hB hC)
  have hm:=setIntegral_mono_on (hI.sub hI').norm hF measurableSet_Ioc hdom
  unfold sweptKernel
  rw [←integral_sub hI hI',←Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (hm.trans ?_)
  have hcut : (∫ l in Ioc 0 t,(Ioc 0 ρ).indicator (fun _=>B*C) l ∂volume)≤B*C*ρ := by
    have hJ: Integrable ((Ioc 0 ρ).indicator (fun _=>B*C)) volume := by
      rw [integrable_indicator_iff measurableSet_Ioc]
      exact integrableOn_const measure_Ioc_lt_top.ne
    have hp:0≤ᵐ[(volume:Measure ℝ)] (Ioc 0 ρ).indicator (fun _=>B*C) :=
      Eventually.of_forall fun l=>indicator_nonneg (fun _ _=>mul_nonneg hB hC) l
    have H := setIntegral_le_integral (s:=Ioc 0 t) hJ hp
    have Htot:(∫ x,(Ioc 0 ρ).indicator (fun _=>B*C) x ∂volume)=B*C*ρ := by
      rw [integral_indicator measurableSet_Ioc,setIntegral_const,Measure.real_def,
        Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith : 0≤ρ-0),sub_zero,smul_eq_mul]
      ring
    exact H.trans_eq Htot
  have hconst : (∫ _l in Ioc 0 t,B*C*(ρ/ε) ∂volume)≤B*C*(ρ/ε) := by
    rw [setIntegral_const,Measure.real_def,Real.volume_Ioc,ENNReal.toReal_ofReal (by linarith : 0≤t-0),sub_zero,
      smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) ht1
  unfold F
  rw [integral_add]
  · have heq : B*C*(1+ε⁻¹)*ρ=B*C*ρ+B*C*(ρ/ε) := by ring
    rw [heq];linarith
  · apply Integrable.integrableOn
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact integrableOn_const measure_Ioc_lt_top.ne
  · exact integrableOn_const measure_Ioc_lt_top.ne

end
end R17
