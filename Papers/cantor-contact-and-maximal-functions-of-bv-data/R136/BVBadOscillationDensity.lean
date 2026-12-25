import R136.BVUpperDensityReverse
import R136.BVMeanOscillationDiffuse
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1300000

def oscillationDensityThreshold (n k:ℕ):ℝ≥0∞:=
  ENNReal.ofReal ((1/((k:ℝ)+1))*(unitVolume (n+1)).toReal/((2:ℝ)^(n+2)*2^n))

lemma oscillationDensityThreshold_pos (n k:ℕ):0<oscillationDensityThreshold n k:=by
  have hV:0<(unitVolume (n+1)).toReal:=ENNReal.toReal_pos (unitVolume_pos _).ne' (unitVolume_ne_top _)
  exact ENNReal.ofReal_pos.mpr (by positivity)

lemma oscillationDensityThreshold_ne_top (n k:ℕ):oscillationDensityThreshold n k≠⊤:=ENNReal.ofReal_ne_top

/-- Failure of vanishing BV mean oscillation forces membership in a genuine
positive upper codimension-one density stratum. -/
theorem bad_oscillation_in_density {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) (x:BVSpace (n+1))
    (hBad:¬Tendsto (ballMeanOscillation u x) (𝓝[>] 0) (𝓝 0)):
    x∈⋃k:ℕ,codimUpperDensitySet G.mass (oscillationDensityThreshold n k) n:=by
  by_contra h
  apply hBad
  apply tendsto_order.mpr
  refine ⟨?_,?_⟩
  · intro b hb
    exact Eventually.of_forall (fun r=>hb.trans_le (ballMeanOscillation_nonneg u x r))
  · intro b hb
    obtain ⟨k,hk⟩:=exists_nat_one_div_lt hb
    have hxk:x∉codimUpperDensitySet G.mass (oscillationDensityThreshold n k) n:=fun h'=>h (mem_iUnion.mpr ⟨k,h'⟩)
    change ¬(∀ ε:ℝ,0<ε→∃r:ℝ,0<r ∧ r≤ε ∧ oscillationDensityThreshold n k*(ENNReal.ofReal r)^n≤G.mass (ball x r)) at hxk
    push_neg at hxk
    obtain ⟨ε,hε,hNo⟩:=hxk
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0<ε/2 by positivity))] with r hr hrε
    have hmid:ballMeanOscillation u x r<1/((k:ℝ)+1):=by
      by_contra hn
      have hn':1/((k:ℝ)+1)≤ballMeanOscillation u x r:=le_of_not_gt hn
      have H:=ballMeanOscillation_density hu G x hr (show 0<1/((k:ℝ)+1) by positivity) hn'
      exact (not_le_of_gt (hNo (2*r) (mul_pos (by norm_num) (show 0<r from hr)) (by linarith [show r<ε/2 from hrε]))) H
    exact hmid.trans hk

theorem bad_oscillation_null_on_measure_null {n:ℕ} {u:BVSpace (n+1)→ℝ}
    (hu:LocallyIntegrable u volume) (G:PolarGradient univ u) {S:Set (BVSpace (n+1))}
    (hμ:G.mass S=0) (hBad:∀ x∈S,¬Tendsto (ballMeanOscillation u x) (𝓝[>] 0) (𝓝 0)):
    μH[(n:ℝ)] S=0:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let A(k:ℕ):Set (BVSpace (n+1)):=S∩codimUpperDensitySet G.mass (oscillationDensityThreshold n k) n
  have hA(k:ℕ):μH[(n:ℝ)] (A k)=0:=
    hausdorff_null_of_measure_null_on_density G.mass (oscillationDensityThreshold_pos n k)
      (oscillationDensityThreshold_ne_top n k) n inter_subset_right (measure_mono_null inter_subset_left hμ)
  have hCover:S⊆⋃ k,A k:=by
    intro x hx
    obtain ⟨k,hk⟩:=mem_iUnion.mp (bad_oscillation_in_density hu G x (hBad x hx))
    exact mem_iUnion.mpr ⟨k,hx,hk⟩
  exact measure_mono_null hCover (measure_iUnion_null hA)

end
end R136
