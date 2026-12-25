import R17.LineEnergy
import R17.BallBandGradient

namespace R17
open MeasureTheory Set Metric Filter Real
open scoped ENNReal NNReal Topology Classical Gradient
noncomputable section
set_option maxHeartbeats 1600000
variable {d:ℕ} [Nonempty (Fin d)]

lemma gradient_norm_eq (f:X d→ℝ) (x:X d) :
    ‖gradient f x‖=‖fderiv ℝ f x‖ := by
  unfold gradient
  exact (InnerProductSpace.toDual ℝ (X d)).symm.norm_map _

lemma line_hasDerivAt_gradient {f:X d→ℝ} {c w:X d} {t:ℝ}
    (hd:DifferentiableAt ℝ f (c+t • w)):
    HasDerivAt (fun z:ℝ=>f (c+z • w))
      (@inner ℝ _ _ (gradient f (c+t • w)) w) t := by
  have h := (hasDerivAt_id t).smul_const w
  have hp : HasDerivAt (fun z:ℝ=>c+z • w) w t:=by simpa using h.const_add c
  exact hd.hasGradientAt.hasFDerivAt.comp_hasDerivAt t hp

lemma line_lipschitz {f:X d→ℝ} {K:ℝ≥0} (hf:LipschitzWith K f) (c w:X d)
    (hw:‖w‖=1) : LipschitzWith K (fun t:ℝ=>f (c+t • w)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h:=hf.dist_le_mul (c+x • w) (c+y • w)
  rw [dist_add_left,show dist (x • w) (y • w)=‖x • w-y • w‖ by exact dist_eq_norm _ _,←sub_smul,norm_smul,Real.norm_eq_abs,hw,mul_one] at h
  simpa [Real.dist_eq] using h

/-- Actual reverse gradient control on a single short ordered section
of the continuum Euclidean-band maximum. The only analytic input left
here is the pointwise drop budget D (source (3.2)); all geometry,
gradient and measure-theoretic line ordering are proved. -/
theorem actual_band_reverse_line {g:X d→ℝ} {K:ℝ≥0} (hg:LipschitzWith K g)
    {J:Set ℝ} (hJ:IsCompact J) (hJn:J.Nonempty)
    {α rmin η a b D:ℝ} (hα:0<α) (hr:0<rmin)
    (hJsub:J⊆Ici rmin) (hη:0<η) (hab:a≤b)
    (hlen:b-a≤2*rmin*α*η) (hD:0≤D)
    (c w:X d) (hw:‖w‖=1)
    {E:Set ℝ} (hE:MeasurableSet E) (hsub:E⊆Ioc a b)
    (hgrad:∀t∈E,DifferentiableAt ℝ (signedBand J α g) (c+t • w))
    (hneg:∀t∈E,gradient (signedBand J α g) (c+t • w)≠0 ∧
      @inner ℝ _ _ (gradient (signedBand J α g) (c+t • w)) w ≤
        -η*‖gradient (signedBand J α g) (c+t • w)‖)
    (hdrop:∀ t∈E,∀s∈E,t≤s→
      signedBand J α g (c+t • w)-signedBand J α g (c+s • w)≤D):
    η*(∫ t in E,‖gradient (signedBand J α g) (c+t • w)‖ ∂volume)≤D := by
  let G:=signedBand J α g
  let F:ℝ→ℝ:=fun t=>G (c+t • w)
  have hG:=signedBand_lipschitz hg hJ hJn hα.le
  have hF:=line_lipschitz hG c w hw
  have hord : AntitoneOn F E := by
    intro t ht s hs hts
    have hst : 0≤s-t:=sub_nonneg.mpr hts
    have hst':s-t≤2*rmin*α*η:=by
      have ht':t∈Ioc a b:=hsub ht
      have hs':s∈Ioc a b:=hsub hs
      linarith [ht'.1,hs'.2]
    have H:=band_order_backward hg.continuous hJ hJn rmin hr hJsub hα
      (hgrad s hs).hasGradientAt (hneg s hs).1 hw hη.le hst hst' (hneg s hs).2
    have hEq:c+s • w-(s-t) • w=c+t • w:=by rw [sub_smul];abel
    rw [hEq] at H
    exact H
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
