import R136.BVTranslation
namespace R136
open MeasureTheory Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical Convolution
noncomputable section
set_option maxHeartbeats 750000

lemma mollification_continuous {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume) (n:ℕ):
    Continuous (mollification u n) := by
  let φ:=shrinkingBump d n
  exact ((φ.hasCompactSupport_normed (μ:=volume)).contDiff_convolution_right (lsmul ℝ ℝ) hu
    (φ.contDiff_normed (μ:=volume) (n:=1))).continuous

/-- Actual global BV translation inequality, established by genuine smooth
mollification from the distributional gradient, Tonelli, and Fatou. -/
theorem bv_translation_lintegral {d:ℕ} {u:BVSpace d→ℝ} (hu:LocallyIntegrable u volume)
    (G:PolarGradient univ u) (v:BVSpace d):
    (∫⁻ x,ENNReal.ofReal |u (x+v)-u x| ∂volume)≤ENNReal.ofReal ‖v‖*G.mass univ := by
  let F:ℕ→BVSpace d→ℝ≥0∞:=fun n x=>ENNReal.ofReal |mollification u n (x+v)-mollification u n x|
  have hm(n:ℕ):Measurable (F n):=by
    exact (((mollification_continuous hu n).comp (continuous_id.add continuous_const)).sub
      (mollification_continuous hu n)).abs.measurable.ennreal_ofReal
  have ha:=mollification_ae_tends hu
  have ha':∀ᵐ x ∂volume,Tendsto (fun n=>mollification u n (x+v)) atTop (𝓝 (u (x+v))) :=
    (measurePreserving_add_right volume v).quasiMeasurePreserving.ae ha
  have hlim:∀ᵐ x ∂volume,liminf (fun n=>F n x) atTop=ENNReal.ofReal |u (x+v)-u x| := by
    filter_upwards [ha,ha'] with x hx hx'
    have H:=ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hx'.sub hx).abs
    exact H.liminf_eq
  have hlim':(fun x=>liminf (fun n=>F n x) atTop)=ᵐ[volume]fun x=>ENNReal.ofReal |u (x+v)-u x|:=hlim
  calc
    _ = ∫⁻ x,liminf (fun n=>F n x) atTop ∂volume := lintegral_congr_ae hlim'.symm
    _ ≤ liminf (fun n=>∫⁻ x,F n x ∂volume) atTop := lintegral_liminf_le hm
    _ ≤ ENNReal.ofReal ‖v‖*G.mass univ := liminf_le_of_le (h:=fun b hb=>by
      obtain ⟨n,hn⟩:=hb.exists
      exact hn.trans (smooth_translation_L1 hu G n v))

end
end R136
