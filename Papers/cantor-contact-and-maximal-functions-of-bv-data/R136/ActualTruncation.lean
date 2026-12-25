import R136.TruncationAction
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1600000

lemma softMin_action_bound {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) {D A:Set (BVSpace d)}
    (hD:MeasurableSet D) (hA:MeasurableSet A) {l δ:ℝ} (hδ:0<δ)
    (hgood:∀ y∈A,∃ L:ℝ,l ≤ L ∧ strongApproxValue u y L)
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ)
    (hs:tsupport φ⊆D) {B:ℝ} (hb:∀ x,|φ x| ≤ B) (v:BVSpace d):
    ENNReal.ofReal |∫ x,softMin l δ (u x)*fderiv ℝ φ x v| ≤
      ENNReal.ofReal ‖v‖ * (ENNReal.ofReal B*G.mass (D\A)) :=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have Hn:=lipOne_mollification_test_tendsto hu G (softMin_lipschitz l δ) φ hφ hK v
  have Hleft:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp Hn.abs
  have Hgood:=truncKernel_good_integral_zero hu hφ.continuous hb hδ G.mass hD hA hs hgood
  have Hright:Tendsto (fun n=>ENNReal.ofReal ‖v‖ * (ENNReal.ofReal B*G.mass (D\A)+
      ∫⁻ y in (D\A)ᶜ,truncKernel u φ l δ n y ∂G.mass)) atTop
      (𝓝 (ENNReal.ofReal ‖v‖ * (ENNReal.ofReal B*G.mass (D\A)))):=by
    have H:=(tendsto_const_nhds (x:=ENNReal.ofReal B*G.mass (D\A))).add Hgood
    simpa using (ENNReal.continuous_const_mul (a:=ENNReal.ofReal ‖v‖) ENNReal.ofReal_ne_top).continuousAt.tendsto.comp H
  apply le_of_tendsto_of_tendsto' Hleft Hright
  intro n
  refine (softMin_mollification_action_bound hu G l δ n φ (hφ.of_le (by norm_num)) hK v).trans ?_
  apply mul_le_mul_left'
  rw [←lintegral_add_compl _ (hD.diff hA)]
  apply add_le_add_right
  exact (lintegral_mono (truncKernel_bound u φ hb l δ n)).trans_eq (by simp)

lemma hardMin_lipschitz (l:ℝ):LipschitzWith 1 (fun t:ℝ=>min t l):=by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  simp only [NNReal.coe_one,one_mul,Real.dist_eq]
  rcases le_total s t with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (min_le_min_right l h)),abs_of_nonpos (sub_nonpos.mpr h)]
    rcases le_total l s with hls|hsl
    · rw [min_eq_right hls,min_eq_right (hls.trans h)];linarith
    · rw [min_eq_left hsl]
      have H:=min_le_left t l
      linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (min_le_min_right l h)),abs_of_nonneg (sub_nonneg.mpr h)]
    rcases le_total l t with hlt|htl
    · rw [min_eq_right hlt,min_eq_right (hlt.trans h)];linarith
    · rw [min_eq_left htl]
      have H:=min_le_left s l
      linarith

lemma softMin_test_tendsto_hardMin {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (l:ℝ) (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ 1 φ) (hK:HasCompactSupport φ) (v:BVSpace d):
    Tendsto (fun n:ℕ=>∫ x,softMin l (1/((n:ℝ)+1)) (u x)*fderiv ℝ φ x v) atTop
      (𝓝 (∫ x,min (u x) l*fderiv ℝ φ x v)) :=by
  have hI:Integrable (fun x=>fderiv ℝ φ x v) volume:=
    ((hφ.continuous_fderiv (by norm_num)).clm_apply continuous_const).integrable_of_hasCompactSupport (hK.fderiv_apply ℝ v)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _=>norm_nonneg _) (g:=fun n:ℕ=>(2*(1/((n:ℝ)+1)))*(∫ x,‖fderiv ℝ φ x v‖))
  · intro n
    rw [←integral_sub (local_test_product_integrable (lipOne_localIntegrable hu (softMin_lipschitz l (1/((n:ℝ)+1)))) φ hφ hK v)
      (local_test_product_integrable (lipOne_localIntegrable hu (hardMin_lipschitz l)) φ hφ hK v)]
    simp_rw [←sub_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [←integral_const_mul]
    apply integral_mono_of_nonneg (Eventually.of_forall fun _=>norm_nonneg _) (hI.norm.const_mul _)
    apply Eventually.of_forall
    intro x
    change ‖(softMin l (1/((n:ℝ)+1)) (u x)-min (u x) l)*fderiv ℝ φ x v‖ ≤ _
    rw [norm_mul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (softMin_uniform_error (by positivity) _) (abs_nonneg _)
  · have H:Tendsto (fun n:ℕ=>(2:ℝ)*(1/((n:ℝ)+1))) atTop (𝓝 0):=by
      simpa using (tendsto_const_nhds (x:=(2:ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using H.mul_const (∫ x,‖fderiv ℝ φ x v‖)

/-- Distributional truncation estimate on a good set of actual strong
approximate continuity. Uses mollification, exact real gradient measures,
compact-test IBP and dominated convergence, without assuming coarea. -/
theorem hardMin_action_bound {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) {D A:Set (BVSpace d)}
    (hD:MeasurableSet D) (hA:MeasurableSet A) {l:ℝ}
    (hgood:∀ y∈A,∃ L:ℝ,l ≤ L ∧ strongApproxValue u y L)
    (φ:BVSpace d→ℝ) (hφ:ContDiff ℝ ((⊤:ℕ∞):WithTop ℕ∞) φ) (hK:HasCompactSupport φ)
    (hs:tsupport φ⊆D) {B:ℝ} (hb:∀ x,|φ x| ≤ B) (v:BVSpace d):
    ENNReal.ofReal |∫ x,min (u x) l*fderiv ℝ φ x v| ≤
      ENNReal.ofReal ‖v‖ * (ENNReal.ofReal B*G.mass (D\A)) :=by
  apply le_of_tendsto_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (softMin_test_tendsto_hardMin hu l φ (hφ.of_le (by norm_num)) hK v).abs) tendsto_const_nhds
  intro n
  exact softMin_action_bound hu G hD hA (by positivity:0<1/((n:ℝ)+1)) hgood φ hφ hK hs hb v

end
end R136
