import R136.BVStrongApproximation
import R136.SoftTruncation
import R136.SmoothTestIBP
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 1500000

lemma normedBump_shift_integral {d:ℕ} (n:ℕ) (y:BVSpace d):
    (∫⁻ x,ENNReal.ofReal ((shrinkingBump d n).normed volume (x-y)))=1 := by
  let φ:=shrinkingBump d n
  have hm:Measurable (φ.normed (volume:Measure (BVSpace d))):=(φ.contDiff_normed (μ:=volume) (n:=0)).continuous.measurable
  rw [(measurePreserving_sub_right volume y).lintegral_comp hm.ennreal_ofReal,
    ←ofReal_integral_eq_lintegral_ofReal ((φ.contDiff_normed (μ:=volume) (n:=0)).continuous.integrable_of_hasCompactSupport (φ.hasCompactSupport_normed (μ:=volume)))
    (Eventually.of_forall (φ.nonneg_normed (μ:=volume))),φ.integral_normed,ENNReal.ofReal_one]

def truncKernel {d:ℕ} (u φ:BVSpace d→ℝ) (l δ:ℝ) (n:ℕ) (y:BVSpace d):ℝ≥0∞:=
  ∫⁻ x,ENNReal.ofReal (clipSlope l δ (mollification u n x))*ENNReal.ofReal |φ x| *
    ENNReal.ofReal ((shrinkingBump d n).normed volume (x-y))

lemma truncKernel_measurable {d:ℕ} {u φ:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (hφ:Continuous φ) (l δ:ℝ) (n:ℕ):
    Measurable (truncKernel u φ l δ n) := by
  have h:Measurable (fun z:BVSpace d×BVSpace d=>ENNReal.ofReal (clipSlope l δ (mollification u n z.2))*
      ENNReal.ofReal |φ z.2| *ENNReal.ofReal ((shrinkingBump d n).normed volume (z.2-z.1))) := by
    exact (((clipSlope_continuous l δ).comp (mollification_contDiff hu n).continuous).measurable.comp measurable_snd).ennreal_ofReal.mul
      ((hφ.measurable.comp measurable_snd).abs.ennreal_ofReal) |>.mul
      ((((shrinkingBump d n).contDiff_normed (μ:=volume) (n:=0)).continuous.measurable.comp (measurable_snd.sub measurable_fst)).ennreal_ofReal)
  exact h.lintegral_prod_right

lemma truncKernel_bound {d:ℕ} (u φ:BVSpace d→ℝ) {B:ℝ} (hb:∀ x,|φ x| ≤ B)
    (l δ:ℝ) (n:ℕ) (y:BVSpace d):truncKernel u φ l δ n y ≤ ENNReal.ofReal B:=by
  unfold truncKernel
  calc
    _ ≤ ∫⁻ x,ENNReal.ofReal B*ENNReal.ofReal ((shrinkingBump d n).normed volume (x-y)) :=by
      apply lintegral_mono
      intro x
      apply mul_le_mul_right'
      calc
        _ ≤ ENNReal.ofReal 1*ENNReal.ofReal B:=mul_le_mul' (ENNReal.ofReal_le_ofReal (clipSlope_le_one _ _ _)) (ENNReal.ofReal_le_ofReal (hb x))
        _=_:=by simp
    _=_:=by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,normedBump_shift_integral,mul_one]

lemma truncKernel_eventually_zero_good {d:ℕ} [Nonempty (Fin d)] {u:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (φ:BVSpace d→ℝ) {l δ L:ℝ} (hδ:0<δ) (hL:l ≤ L)
    (y:BVSpace d) (hy:strongApproxValue u y L):
    ∀ᶠ n:ℕ in atTop,truncKernel u φ l δ n y=0 :=by
  filter_upwards [mollification_uniform_at_strongApproxValue hu y L hy hδ] with n hn
  unfold truncKernel
  have heq:(fun x:BVSpace d=>ENNReal.ofReal (clipSlope l δ (mollification u n x))*ENNReal.ofReal |φ x| *
      ENNReal.ofReal ((shrinkingBump d n).normed volume (x-y)))=0 :=by
    funext x
    by_cases hx:dist x y ≤ (shrinkingBump d n).rOut
    · have H:=hn x hx
      have ht:l-δ ≤ mollification u n x:=by
        have H': -δ< mollification u n x-L:=(abs_lt.mp H).1
        linarith
      simp [clipSlope_above hδ ht]
    · have hker:(shrinkingBump d n).normed volume (x-y)=0 :=by
        by_contra H
        have H':x-y∈Function.support ((shrinkingBump d n).normed volume):=H
        rw [(shrinkingBump d n).support_normed_eq,mem_ball,dist_zero_right,←dist_eq_norm] at H'
        exact hx H'.le
      simp [hker]
  rw [heq]
  exact lintegral_zero_fun

lemma truncKernel_eventually_zero_outside {d:ℕ} (u φ:BVSpace d→ℝ) (l δ:ℝ)
    (y:BVSpace d) (hy:y∉tsupport φ):
    ∀ᶠ n:ℕ in atTop,truncKernel u φ l δ n y=0 :=by
  obtain ⟨ε,hε,hsub⟩:=Metric.isOpen_iff.mp (isClosed_tsupport φ).isOpen_compl y hy
  filter_upwards [(shrinkingBump_radius_tends d).eventually (Iio_mem_nhds hε)] with n hn
  unfold truncKernel
  have heq:(fun x:BVSpace d=>ENNReal.ofReal (clipSlope l δ (mollification u n x))*ENNReal.ofReal |φ x| *
      ENNReal.ofReal ((shrinkingBump d n).normed volume (x-y)))=0 :=by
    funext x
    by_cases hx:dist x y ≤ (shrinkingBump d n).rOut
    · have H:x∉tsupport φ:=hsub (by exact hx.trans_lt hn)
      simp [image_eq_zero_of_notMem_tsupport H]
    · have hker:(shrinkingBump d n).normed volume (x-y)=0 :=by
        by_contra H
        have H':x-y∈Function.support ((shrinkingBump d n).normed volume):=H
        rw [(shrinkingBump d n).support_normed_eq,mem_ball,dist_zero_right,←dist_eq_norm] at H'
        exact hx H'.le
      simp [hker]
  rw [heq]
  exact lintegral_zero_fun

lemma truncKernel_good_integral_zero {d:ℕ} [Nonempty (Fin d)] {u φ:BVSpace d→ℝ}
    (hu:LocallyIntegrable u volume) (hφ:Continuous φ) {B l δ:ℝ} (hb:∀ x,|φ x| ≤ B)
    (hδ:0<δ) (μ:Measure (BVSpace d)) [IsFiniteMeasure μ] {D A:Set (BVSpace d)}
    (hD:MeasurableSet D) (hA:MeasurableSet A) (hs:tsupport φ⊆D)
    (hgood:∀ y∈A,∃ L:ℝ,l ≤ L ∧ strongApproxValue u y L):
    Tendsto (fun n=>∫⁻ y in (D\A)ᶜ,truncKernel u φ l δ n y ∂μ) atTop (𝓝 0) :=by
  have H:=tendsto_lintegral_of_dominated_convergence (μ:=μ.restrict (D\A)ᶜ)
    (fun _=>ENNReal.ofReal B) (fun n=>truncKernel_measurable hu hφ l δ n)
    (fun n=>Eventually.of_forall (truncKernel_bound u φ hb l δ n))
    (by rw [lintegral_const]; exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)).ne) (f:=fun _=>0) ?_
  · simpa using H
  · filter_upwards [ae_restrict_mem (hD.diff hA).compl] with y hy
    have E:∀ᶠ n:ℕ in atTop,truncKernel u φ l δ n y=0 :=by
      by_cases h:y∈D
      · have h':y∈A:= by
          by_contra hn
          exact hy ⟨h,hn⟩
        obtain ⟨L,hL,hap⟩:=hgood y h'
        exact truncKernel_eventually_zero_good hu φ hδ hL y hap
      · exact truncKernel_eventually_zero_outside u φ l δ y (fun ht=>h (hs ht))
    exact tendsto_const_nhds.congr' (E.mono fun _ hn=>hn.symm)

end
end R136
