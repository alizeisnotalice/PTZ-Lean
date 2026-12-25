import R210.ActualMixedDensity
namespace R210.Actual
open MeasureTheory Set Filter Complex Metric
open scoped ENNReal Classical Topology FourierTransform SchwartzMap
noncomputable section
set_option maxHeartbeats 2400000

def approximationRadius (n:ℕ):ℝ:=1/((n:ℝ)+1)
lemma approximationRadius_pos (n:ℕ):0<approximationRadius n:=by unfold approximationRadius;positivity
lemma approximationRadius_tendsto :Tendsto approximationRadius atTop (𝓝 0):=by
  unfold approximationRadius
  rw [show (fun n:ℕ=>1/((n:ℝ)+1))=(fun n:ℕ=>((n:ℝ)+1)⁻¹) by ext n;rw [one_div]]
  exact tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

lemma approximationRadius_ennreal_tendsto:Tendsto (fun n=>ENNReal.ofReal (approximationRadius n)) atTop (𝓝 0):=by
  simpa using (ENNReal.continuous_ofReal.tendsto _).comp approximationRadius_tendsto

def physicalSchwartzSpectrum (S:𝓢(Plane,ℂ)):Spectrum:=
  spectrumOfSchwartz (SchwartzMap.fourierTransformCLE ℂ S)

lemma physicalSchwartzSpectrum_inverse (S:𝓢(Plane,ℂ)):(physicalSchwartzSpectrum S).inverse=⇑S:=by
  change 𝓕⁻ (⇑(SchwartzMap.fourierTransformCLE ℂ S))=⇑S
  rw [←SchwartzMap.fourierTransformCLE_symm_apply (𝕜:=ℂ),ContinuousLinearEquiv.symm_apply_apply]

theorem mixedSpectrum_sequence (f:L2) (hf:MemLp f 4 volume):
    ∃ s:ℕ→Spectrum,Tendsto (fun n=>(s n).l2) atTop (𝓝 f) ∧
      Tendsto (fun n=>eLpNorm ((s n).inverse-⇑f) 4 volume) atTop (𝓝 0):=by
  have H:∀ n,∃ S:𝓢(Plane,ℂ),
      eLpNorm (⇑S-⇑f) 2 volume<ENNReal.ofReal (approximationRadius n) ∧
      eLpNorm (⇑S-⇑f) 4 volume<ENNReal.ofReal (approximationRadius n):=
    fun n=>actual_mixed_Schwartz_approx (Lp.memLp f) hf _ (approximationRadius_pos n)
  choose S HS2 HS4 using H
  let s:=fun n=>physicalSchwartzSpectrum (S n)
  have hInv:∀ n,(s n).inverse=⇑(S n):=fun n=>physicalSchwartzSpectrum_inverse _
  have h4:Tendsto (fun n=>eLpNorm ((s n).inverse-⇑f) 4 volume) atTop (𝓝 0):=by
    simp_rw [hInv]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds approximationRadius_ennreal_tendsto (fun _=>zero_le _) (fun n=>(HS4 n).le)
  have h2:Tendsto (fun n=>eLpNorm ((s n).inverse-⇑f) 2 volume) atTop (𝓝 0):=by
    simp_rw [hInv]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds approximationRadius_ennreal_tendsto (fun _=>zero_le _) (fun n=>(HS2 n).le)
  refine ⟨s,?_,h4⟩
  rw [←Lp.toLp_coeFn f (Lp.memLp f)]
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm (fun n=>(s n).l2) (⇑f) (Lp.memLp f)).mpr
  have he:∀ n,eLpNorm (⇑(s n).l2-⇑f) 2 volume=eLpNorm ((s n).inverse-⇑f) 2 volume:=
    fun n=>eLpNorm_congr_ae ((s n).inverse_ae.symm.sub EventuallyEq.rfl)
  simp_rw [he]
  exact h2

end
end R210.Actual
