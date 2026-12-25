import R411.FacetSwitchProved
namespace R411
open MeasureTheory Set Filter Metric
open scoped ENNReal FourierTransform Classical SchwartzMap RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2800000

lemma facetDense_extend {n : ℕ} {Q : Type*} [Countable Q]
    (m : Q→ActualSymbol n) (K : ℝ) (hK : 0≤K)
    (h : ∀ f : 𝓢(DVec n,ℂ),actualOutputLp 2 (actualFamilyMax (fun a=>actualFourierMultiplier (m a) (schwartzEmbed n f)))≤
      ENNReal.ofReal K*ENNReal.ofReal ‖schwartzEmbed n f‖)
    (u : ActualL2 n) :
    actualOutputLp 2 (actualFamilyMax (fun a=>actualFourierMultiplier (m a) u))≤ENNReal.ofReal (2*K)*ENNReal.ofReal ‖u‖ := by
  by_cases hu : u=0
  · subst u
    have H (a : Q) : actualFourierMultiplier (m a) 0=0 := (actualFourierMultiplierLM (m a)).map_zero
    have he : actualFamilyMax (fun a=>actualFourierMultiplier (m a) 0)=ᵐ[volume] (fun _=>0) := by
      filter_upwards [Lp.coeFn_zero (E:=ℂ) (p:=2) (μ:=(volume:Measure (DVec n)))] with x hx
      unfold actualFamilyMax
      simp_rw [H]
      change (⨆ a : Q,‖(0:ActualL2 n) x‖ₑ)=0
      rw [hx]
      simp
    exact (actualOutputLp_two_mono_ae he.le).trans (by simp [actualOutputLp])
  · obtain ⟨G,hG⟩ : ∃ G : ℕ→𝓢(DVec n,ℂ), ∀ j,dist u (schwartzEmbed n (G j))< min (abelDelta j) ‖u‖ := by
      have h' (j : ℕ) : ∃ f : 𝓢(DVec n,ℂ),dist u (schwartzEmbed n f)< min (abelDelta j) ‖u‖ :=
        (Metric.denseRange_iff.mp (actualSchwartz_dense (n:=n))) u _ (lt_min (abelDelta_pos j) (norm_pos_iff.mpr hu))
      choose G hG using h'
      exact ⟨G,hG⟩
    let g (j : ℕ) := schwartzEmbed n (G j)
    have hg : Tendsto g atTop (nhds u) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      apply squeeze_zero (fun j=>norm_nonneg _) (fun j=>by
        have H := (hG j).le.trans (min_le_left _ _)
        rw [dist_eq_norm,norm_sub_rev] at H
        exact H) abelDelta_tendsto
    have hgn (j : ℕ) : ‖g j‖≤2*‖u‖ := by
      have H := (hG j).le.trans (min_le_right _ _)
      rw [dist_eq_norm] at H
      have H' : ‖g j-u‖≤‖u‖ := by simpa only [norm_sub_rev (g j) u] using H
      calc
        ‖g j‖ = ‖(g j-u)+u‖ := by rw [sub_add_cancel]
        _ ≤ ‖g j-u‖+‖u‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    apply actualCountableFamily_bound_closed (fun j a=>actualFourierMultiplier (m a) (g j))
      (fun a=>actualFourierMultiplier (m a) u) (fun a=>((actualFourierMultiplier_continuous (m a)).tendsto u).comp hg)
    intro j
    refine (h (G j)).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),mul_assoc,mul_left_comm]
    exact mul_le_mul_left' (by exact (ENNReal.ofReal_le_ofReal (hgn j)).trans_eq (ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2))) _

/-- Actual DPP-type facet-switch receiver, with the explicit fixed smooth
radial cutoff. The spatial Schwartz/Poisson tube domination, genuine
full-dimensional centered maximal bound and actual lower-dimensional
hyperplane fiber lifting prove the exact receiver used in the original
paper. No analytic local inequality is an assumption. -/
theorem actualFacetSwitchLocalTheorem_proved (d F : ℕ) (P : ActualPositiveBandlimitedKernel) :
    ActualFacetSwitchLocalTheorem d F P facetRadialCutoff := by
  obtain ⟨K,hK,hS⟩ := actualFacetSwitch_schwartz d F P
  refine ⟨2*K,by positivity,?_⟩
  intro Q instQ M L hM hL hc hLower y z δ normal hy hδ hn hFac u
  let m (p : Q×PositiveRational) := actualSmoothLowSymbol P facetRadialCutoff.toActualLowCutoff (y p.1) (p.2.val:ℝ) (δ p.1)
  have H := facetDense_extend m (K*L) (by positivity)
    (hS M L hM hL hc hLower y z δ normal hδ hn hFac) u
  convert H using 2
  ring

/-- Three original main theorems jointly from four named external
classical theorem families. DPP analytic localization and all thin
Haar geometry are now internal. -/
theorem paper_R411_main_from_four_ingredients
    (hKatz : ActualKatzPlanarBound)
    (hGeom : ∀ d : ℕ,2≤d→ActualSmoothGeometricDensity d)
    (hW : ScalarHilbertWeakOne)
    (hHonzik : ∀ d : ℕ,2≤d→ActualHonzikLocalBound (d+1)) :
    PaperR411MainTheorems := by
  obtain ⟨P⟩ := actualPositiveBandlimitedKernel_exists
  let hLine := paper_line_theorem_from_external_ingredients P facetRadialCutoff hKatz hGeom
    (fun d _ F=>actualFacetSwitchLocalTheorem_proved d F P) hW
  exact ⟨hLine,paper_mikhlin_from_geometry_Honzik
    (fun d hd=>actualMikhlinGeometricDensity_of_smooth (hGeom d hd)) hHonzik,
    paper_thin_from_actual_line hLine⟩

end
end R411
