import R17.CenterBump

namespace R17
open MeasureTheory Metric Set Filter Real
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ}

def bumpLaw (d:ℕ) (ρ:ℝ):Measure (X d) :=
  volume.withDensity (fun z=>ENNReal.ofReal (normalizedBump ρ z))

theorem bumpLaw_probability {ρ:ℝ} (hρ:0<ρ) :
    IsProbabilityMeasure (bumpLaw d ρ) := by
  have hp:=normalizedBump_properties (d:=d) hρ
  constructor
  rw [bumpLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ←ofReal_integral_eq_lintegral_ofReal hp.2.1 (Eventually.of_forall hp.1),hp.2.2.1]
  norm_num

theorem bumpLaw_ae_ball {ρ:ℝ} (hρ:0<ρ):
    ∀ᵐ z ∂bumpLaw d ρ,z∈ball (0:X d) ρ := by
  have hp:=normalizedBump_properties (d:=d) hρ
  rw [ae_iff]
  change bumpLaw d ρ (ball (0:X d) ρ)ᶜ=0
  rw [bumpLaw,withDensity_apply _ measurableSet_ball.compl]
  obtain ⟨K,hLip⟩:=hp.2.2.2.2.2
  apply (lintegral_eq_zero_iff hLip.continuous.measurable.ennreal_ofReal).mpr
  filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
  have h0 : normalizedBump ρ z=0 := by
    by_contra H
    exact hz (hp.2.2.2.2.1 H)
  simp [h0]

/-- Probability-law integration is the actual ordinary normalized
Lebesgue-density pairing, including on nonsmooth values. -/
theorem bumpLaw_integral {ρ:ℝ} (hρ:0<ρ) (F:X d→ℝ):
    (∫ z,F z ∂bumpLaw d ρ)=∫ z,normalizedBump ρ z*F z ∂volume := by
  have hp:=normalizedBump_properties (d:=d) hρ
  obtain ⟨K,hLip⟩:=hp.2.2.2.2.2
  let f:X d→ℝ≥0:=fun z=>(normalizedBump ρ z).toNNReal
  have hm : Measurable f:=hLip.continuous.measurable.real_toNNReal
  have he : (fun z:X d=>ENNReal.ofReal (normalizedBump ρ z))=(fun z=>(f z:ℝ≥0∞)):=rfl
  rw [bumpLaw,he,integral_withDensity_eq_integral_smul hm]
  apply integral_congr_ae (Eventually.of_forall _)
  intro z
  change ((f z:ℝ) * F z)=_
  simp [f,Real.coe_toNNReal, hp.1 z]

variable [Nonempty (Fin d)]

/-- Concrete centre smoothing: the actual compact radial probability density
is available within the positive aperture; the entire averaged moving
centre derivative is controlled by the actual band difference. -/
theorem band_move_bump {g:X d→ℝ} (hg:ContDiff ℝ 1 g)
    (hS:HasCompactSupport g) {J:Set ℝ} (hJ:IsCompact J) {α r t ε ρ:ℝ}
    (hr:0<r) (hrJ:r∈J) (ht:0≤t) (he:0≤ε) (hle:t*ε≤r)
    {x b w:X d} (hb:‖b‖≤α) (hρ:0<ρ) (hρα:ρ≤α)
    (hm:signedBand J α g x=unitAvg g (x-r • b) r):
    (∫ z,normalizedBump ρ z*
      intervalIntegral (fun l:ℝ=>unitAvgDerivative g
        ((x-r • b)+l • velocity w b ε z) r (velocity w b ε z)) 0 t volume ∂volume) ≤
      signedBand J α g (x+t • w)-signedBand J α g x := by
  let ν:=bumpLaw d ρ
  letI:IsProbabilityMeasure ν:=bumpLaw_probability hρ
  have hz : ∀ᵐ z ∂ν,‖z‖≤α:=by
    filter_upwards [bumpLaw_ae_ball (d:=d) hρ] with z hz
    have h:‖z‖<ρ:=by simpa using hz
    exact h.le.trans hρα
  have H:=band_move_probability hg hS hJ hr hrJ ht he hle (w:=w) hb hm ν hz
  unfold ν at H
  rw [bumpLaw_integral hρ] at H
  exact H

end
end R17
