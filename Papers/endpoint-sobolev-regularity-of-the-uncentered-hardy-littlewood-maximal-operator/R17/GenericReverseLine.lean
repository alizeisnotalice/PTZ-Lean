import R17.BandLineEnergy

namespace R17
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ} [Nonempty (Fin d)]

/-- Geometric ordered-subset transfer independent of the averaging
body. The actual Lipschitz function and its genuine gradient appear
throughout; antitonicity is supplied by the maximizing-body geometry. -/
theorem generic_reverse_line {G:X d→ℝ} {K:ℝ≥0} (hG:LipschitzWith K G)
    {η a b D:ℝ} (hη:0<η) (hab:a≤b) (hD:0≤D)
    (c w:X d) (hw:‖w‖=1)
    {E:Set ℝ} (hE:MeasurableSet E) (hsub:E⊆Ioc a b)
    (hgrad:∀t∈E,DifferentiableAt ℝ G (c+t • w))
    (hneg:∀t∈E,gradient G (c+t • w)≠0 ∧
      @inner ℝ _ _ (gradient G (c+t • w)) w≤ -η*‖gradient G (c+t • w)‖)
    (hord:AntitoneOn (fun t:ℝ=>G (c+t • w)) E)
    (hdrop:∀t∈E,∀s∈E,t≤s→G (c+t • w)-G (c+s • w)≤D):
    η*(∫t in E,‖gradient G (c+t • w)‖ ∂volume)≤D:=by
  let F:ℝ→ℝ:=fun t=>G (c+t • w)
  have hF:=line_lipschitz hG c w hw
  by_cases he:E.Nonempty
  · let L:=sInf (F '' E)
    let U:=sSup (F '' E)
    have hbb : BddBelow (F '' E) := (isCompact_Icc.image hF.continuous).bddBelow.mono
      (image_mono (hsub.trans Ioc_subset_Icc_self))
    have hba : BddAbove (F '' E) := (isCompact_Icc.image hF.continuous).bddAbove.mono
      (image_mono (hsub.trans Ioc_subset_Icc_self))
    have hL : ∀x∈E,L≤F x:=fun x hx=>csInf_le hbb ⟨x,hx,rfl⟩
    have hU : ∀x∈E,F x≤U:=fun x hx=>le_csSup hba ⟨x,hx,rfl⟩
    have hLU : L≤U:=by obtain ⟨x,hx⟩:=he;exact (hL x hx).trans (hU x hx)
    have hD' : U-L≤D:=by
      have H : U-D≤L := by
        apply le_csInf (he.image _)
        rintro f ⟨s,hs,rfl⟩
        have Hs : U≤F s+D := by
          apply csSup_le (he.image _)
          rintro f ⟨t,ht,rfl⟩
          by_cases hts:t≤s
          · have hd := hdrop t ht s hs hts
            change F t-F s≤D at hd;linarith
          · linarith [hord hs ht (le_of_not_ge hts)]
        linarith
      linarith
    have henergy:=ordered_subset_line_energy hF hE hord hL hU hLU hab hsub
    have hGradMeas : Measurable (fun t:ℝ=>gradient G (c+t • w)) := by
      unfold gradient
      exact (InnerProductSpace.toDual ℝ (X d)).symm.continuous.measurable.comp
        ((measurable_fderiv ℝ G).comp (by fun_prop))
    have hGradI : IntegrableOn (fun t:ℝ=>‖gradient G (c+t • w)‖) E volume := by
      apply (integrableOn_const (C:=(K:ℝ)) ((lt_of_le_of_lt (measure_mono hsub) (measure_Ioc_lt_top (μ:=(volume:Measure ℝ)))).ne)).mono'
        hGradMeas.norm.aestronglyMeasurable
      apply Eventually.of_forall
      intro t
      rw [Real.norm_of_nonneg (norm_nonneg _),gradient_norm_eq]
      exact norm_fderiv_le_of_lipschitz ℝ hG
    have hDerI : IntegrableOn (fun t=>|deriv F t|) E volume := by
      apply (integrableOn_const (C:=(K:ℝ)) ((lt_of_le_of_lt (measure_mono hsub) (measure_Ioc_lt_top (μ:=(volume:Measure ℝ)))).ne)).mono'
        ((measurable_deriv F).abs.aestronglyMeasurable)
      apply Eventually.of_forall
      intro t
      rw [Real.norm_of_nonneg (abs_nonneg _),←Real.norm_eq_abs]
      exact norm_deriv_le_of_lipschitz hF
    have hmono : ∀ t∈E,η*‖gradient G (c+t • w)‖≤|deriv F t| := by
      intro t ht
      have hx:HasDerivAt F (@inner ℝ _ _ (gradient G (c+t • w)) w) t :=
        line_hasDerivAt_gradient (hgrad t ht)
      have hn := (hneg t ht).2
      change @inner ℝ _ _ (gradient G (c+t • w)) w≤-η*‖gradient G (c+t • w)‖ at hn
      have hnp : @inner ℝ _ _ (gradient G (c+t • w)) w≤0 := hn.trans (by nlinarith [mul_nonneg hη.le (norm_nonneg (gradient G (c+t • w)))])
      rw [hx.deriv,abs_of_nonpos hnp]
      linarith only [hn]
    have H := setIntegral_mono_on (hGradI.const_mul η) hDerI hE hmono
    rw [integral_const_mul] at H
    exact H.trans (henergy.trans hD')
  · have hx:E=∅:=not_nonempty_iff_eq_empty.mp he
    rw [hx,setIntegral_empty,mul_zero]
    exact hD

end
end R17
