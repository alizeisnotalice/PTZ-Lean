import R17.LineLocality

namespace R17
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1800000

private def seqT (n:ℕ):ℝ:=((n:ℝ)+1)⁻¹
private lemma tpos (n:ℕ):0<seqT n:=by unfold seqT;positivity
private lemma tlim : Tendsto seqT atTop (𝓝[≠] (0:ℝ)) := by
  have H : Tendsto (fun n:ℕ=>(n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have ht : Tendsto seqT atTop (𝓝 0) := tendsto_inv_atTop_zero.comp H
  rw [tendsto_nhdsWithin_iff]
  exact ⟨ht,Eventually.of_forall fun n=>(tpos n).ne'⟩

/-- A true bounded nonincreasing Lipschitz extension has integral of
the negative derivative at most its range on every interval. Our proof
uses positive difference quotients, exact interval translation and dominated
convergence, avoiding a stipulated absolutely-continuous bridge. -/
theorem antitone_lipschitz_line_energy {H:ℝ→ℝ} {K:ℝ≥0} {L U a b:ℝ}
    (hH:LipschitzWith K H) (hanti:Antitone H) (hB:∀x,L≤H x ∧ H x≤U)
    (hab:a≤b):
    (∫ x in Ioc a b,-deriv H x ∂volume)≤U-L := by
  let Q:ℕ→ℝ→ℝ:=fun n x=>(H x-H (x+seqT n))/seqT n
  let μ:Measure ℝ:=volume.restrict (Ioc a b)
  have hmeas (n:ℕ):AEStronglyMeasurable (Q n) μ := by
    apply Continuous.aestronglyMeasurable
    dsimp [Q];have hh:=hH.continuous;fun_prop
  have hQ (n:ℕ) (x:ℝ) : 0≤Q n x ∧ Q n x≤(K:ℝ) := by
    have hp:=tpos n
    have hx:=hanti (show x≤x+seqT n by linarith)
    have hdist:=hH.dist_le_mul x (x+seqT n)
    rw [Real.dist_eq,Real.dist_eq,show x-(x+seqT n)= -seqT n by ring,
      abs_neg,abs_of_pos hp] at hdist
    constructor
    · exact div_nonneg (sub_nonneg.mpr hx) hp.le
    · exact (div_le_iff₀ hp).mpr (by linarith [(le_abs_self _).trans hdist])
  have hI : Integrable (fun _=> (K:ℝ)) μ := by
    exact integrableOn_const measure_Ioc_lt_top.ne
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n=>Q n x) atTop (𝓝 (-deriv H x)) := by
    have hd := hH.ae_differentiableAt (μ:=volume)
    filter_upwards [ae_restrict_of_ae hd] with x hx
    have hs := hx.hasDerivAt.tendsto_slope_zero.comp tlim
    apply hs.neg.congr'
    filter_upwards with n
    simp [Q,slope_def_field,(tpos n).ne',neg_div,neg_sub,mul_comm] <;> ring
  have ht := tendsto_integral_of_dominated_convergence _ hmeas hI
    (fun n=>Eventually.of_forall fun x=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (hQ n x).1];exact (hQ n x).2) hlim
  have hbound : ∀ n, (∫ x,Q n x ∂μ)≤U-L := by
    intro n
    let t:=seqT n
    have ht0:0<t:=tpos n
    have hInt (c d:ℝ) : IntervalIntegrable H volume c d :=
      hH.continuous.intervalIntegrable c d
    have hInt' : IntervalIntegrable (fun x=>H (x+t)) volume a b :=
      (hH.continuous.comp (continuous_id.add continuous_const)).intervalIntegrable a b
    have hA := intervalIntegral.integral_add_adjacent_intervals (hInt a b) (hInt b (b+t))
    have hB' := intervalIntegral.integral_add_adjacent_intervals (hInt a (a+t)) (hInt (a+t) (b+t))
    have hUp : intervalIntegral H a (a+t) volume≤t*U := by
      have hu:=intervalIntegral.integral_mono_on (μ:=volume)
        (show a≤a+t by linarith) (hInt a (a+t))
        (continuous_const.intervalIntegrable a (a+t)) (fun x _=>(hB x).2)
      simpa [intervalIntegral.integral_const,smul_eq_mul] using hu
    have hLo : t*L ≤ intervalIntegral H b (b+t) volume := by
      have hl:=intervalIntegral.integral_mono_on (μ:=volume)
        (show b≤b+t by linarith) (continuous_const.intervalIntegrable b (b+t))
        (hInt b (b+t)) (fun x _=>(hB x).1)
      simpa [intervalIntegral.integral_const,smul_eq_mul] using hl
    change (∫ x in Ioc a b,(H x-H (x+t))/t ∂volume)≤U-L
    rw [←intervalIntegral.integral_of_le hab,intervalIntegral.integral_div,
      intervalIntegral.integral_sub (hInt a b) hInt',
      intervalIntegral.integral_comp_add_right H t]
    apply (div_le_iff₀ ht0).mpr
    linarith
  exact le_of_tendsto ht (Eventually.of_forall hbound)

/-- The exact one-dimensional ordered set energy gate used in §3.
Its conclusion concerns true derivatives of the given input on a measurable
ordered subset, not just an extension. -/
theorem ordered_subset_line_energy {f:ℝ→ℝ} {K:ℝ≥0} {E:Set ℝ} {a b L U:ℝ}
    (hf:LipschitzWith K f) (hE:MeasurableSet E) (hord:AntitoneOn f E)
    (hL:∀ x∈E,L≤f x) (hU:∀ x∈E,f x≤U)
    (hLU:L≤U) (hab:a≤b) (hsub:E⊆Ioc a b):
    (∫ x in E,|deriv f x| ∂volume)≤U-L := by
  by_cases he:E.Nonempty
  · obtain ⟨ha,hLip,hbounds⟩:=orderedLineExtension_properties (K:=K) he hLU hU
    let H := orderedLineExtension f K E L
    have heq:=orderedLineExtension_eqOn he hf hord hL hU
    have hDer:=derivative_eqOn_ae hLip hf hE heq
    have hs : ∀x,deriv H x≤0 := by
      intro x
      by_cases ht:DifferentiableAt ℝ H x
      · have hlim := ht.hasDerivAt.tendsto_slope_zero.comp tlim
        apply le_of_tendsto hlim
        apply Eventually.of_forall
        intro n
        change (seqT n)⁻¹*(H (x+seqT n)-H x)≤0
        have h: H (x+seqT n)≤H x:=ha (by linarith [tpos n])
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (tpos n).le) (sub_nonpos.mpr h)
      · rw [deriv_zero_of_not_differentiableAt ht]
    have hA : (fun x=>|deriv f x|)=ᵐ[volume.restrict E] (fun x=>-deriv H x) := by
      filter_upwards [hDer] with x hx
      change deriv H x=deriv f x at hx
      rw [←hx,abs_of_nonpos (hs x)]
    rw [integral_congr_ae hA]
    have hI : IntegrableOn (fun x=>-deriv H x) (Ioc a b) volume := by
      apply (integrableOn_const (C:=(K:ℝ)) measure_Ioc_lt_top.ne).mono'
        ((measurable_deriv H).neg.aestronglyMeasurable)
      apply Eventually.of_forall
      intro x
      rw [norm_neg]
      exact norm_deriv_le_of_lipschitz hLip
    refine (setIntegral_mono_set hI (Eventually.of_forall fun x=>neg_nonneg.mpr (hs x))
      hsub.eventuallyLE).trans ?_
    exact antitone_lipschitz_line_energy hLip ha hbounds hab
  · have hz:E=∅:=not_nonempty_iff_eq_empty.mp he
    rw [hz,setIntegral_empty]
    linarith

end
end R17
