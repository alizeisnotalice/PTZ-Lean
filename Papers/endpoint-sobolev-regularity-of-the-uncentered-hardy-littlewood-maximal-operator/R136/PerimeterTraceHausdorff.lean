import R136.BVIndicatorApprox
import R136.BVUpperDensityReverse
import R136.PerimeterTangentFull
namespace R136
open MeasureTheory MeasureTheory.Measure Set Metric Filter Real ContinuousLinearMap
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1900000
theorem actualPerimeter_indicator_density_cover {n:ℕ} {E:Set (BVSpace (n+1))} (hE:MeasurableSet E)
    (G:PolarGradient univ (setIndicator E)):
    ∃ c:ℕ→ℝ≥0∞,(∀ k,0<c k ∧ c k≠⊤) ∧
      ∀ x∉⋃k,codimUpperDensitySet G.mass (c k) n,
        strongApproxValue (setIndicator E) x 0 ∨ strongApproxValue (setIndicator E) x 1:=by
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  let V:ℝ:=(unitVolume (n+1)).toReal
  have hV:0<V:=ENNReal.toReal_pos (unitVolume_pos _).ne' (unitVolume_ne_top _)
  let a(k:ℕ):ℝ:=1/((k:ℝ)+1)
  let c(k:ℕ):ℝ≥0∞:=ENNReal.ofReal (a k*V/((2:ℝ)^(n+1)*2^n))
  let A(k:ℕ):Set (BVSpace (n+1)):=codimUpperDensitySet G.mass (c k) n
  have hk(k:ℕ):0<c k:=ENNReal.ofReal_pos.mpr (by unfold a;positivity)
  refine ⟨c,fun k=>⟨hk k,ENNReal.ofReal_ne_top⟩,?_⟩
  change ∀ x∉⋃k,A k,_
  intro x hx
  let p:=realBallMean (setIndicator E) x
  have hVar:Tendsto (fun r=>p r*(1-p r)) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    refine tendsto_order.mpr ⟨?_,?_⟩
    · intro b hb
      filter_upwards [self_mem_nhdsWithin] with r hr
      exact hb.trans_le (mul_nonneg (setIndicator_mean_bounds hE x hr).1 (sub_nonneg.mpr (setIndicator_mean_bounds hE x hr).2))
    · intro b hb
      obtain ⟨k,hk'⟩:=exists_nat_one_div_lt hb
      have hk'' : a k < b:=hk'
      have hxk:x∉A k:=fun h=>hx (mem_iUnion.mpr ⟨k,h⟩)
      change ¬(∀ ε:ℝ,0<ε→∃r:ℝ,0<r ∧ r≤ε ∧ c k*(ENNReal.ofReal r)^n≤G.mass (ball x r)) at hxk
      push_neg at hxk
      obtain ⟨ε,hε,hNo⟩:=hxk
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0<ε/2 by positivity))] with r hr hrε
      have hmid:p r*(1-p r)<a k:=by
        by_contra hn
        have hn':a k≤p r*(1-p r):=le_of_not_gt hn
        have H:=setIndicator_density_midpoint hE G x hr (show 0<a k by unfold a;positivity) hn'
        exact (not_le_of_gt (hNo (2*r) (mul_pos (by norm_num) (show 0<r from hr)) (by linarith [show r<ε/2 from hrε]))) H
      exact hmid.trans hk''
  apply setIndicator_strong_of_endpoint hE x
  exact continuous_density_endpoint (realBallMean_radius_continuousOn (setIndicator_localIntegrable hE) x)
    (fun r hr=>setIndicator_mean_bounds hE x hr) hVar

/-- Actual finite-perimeter trichotomy at codimension-one Hausdorff-almost
every point. No abstract existence of geometric traces is assumed. -/
theorem actual_perimeter_traces_hausdorff_ae {n:ℕ} (hn:1≤n)
    {E:Set (BVSpace (n+1))} (hE:MeasurableSet E) (G:PolarGradient univ (setIndicator E)):
    ∀ᵐ x ∂μH[(n:ℝ)],strongApproxValue (setIndicator E) x 0∨
      strongApproxValue (setIndicator E) x 1∨
      ∃ e:BVSpace (n+1),‖e‖=1 ∧ Tendsto (fun r:ℝ=>
        posBallAvg (stepError (setIndicator E) 0 1 x e) x r) (𝓝[>] 0) (𝓝 0):=by
  let I:=fun x:BVSpace (n+1)=>‖G.polar x‖=1 ∧ Tendsto (fun r:ℝ=>
        posBallAvg (stepError (setIndicator E) 0 1 x (G.polar x)) x r) (𝓝[>] 0) (𝓝 0)
  let S:= {x|¬I x}
  letI:IsFiniteMeasure G.mass:=⟨G.finite⟩
  have hS:G.mass S=0:=ae_iff.mp (perimeter_step_ae (by omega) hE G)
  obtain ⟨c,hc,hNo⟩:=actualPerimeter_indicator_density_cover hE G
  let A:=fun k=>S∩codimUpperDensitySet G.mass (c k) n
  have hN(k:ℕ):μH[(n:ℝ)] (A k)=0:=hausdorff_null_of_measure_null_on_density G.mass
      (hc k).1 (hc k).2 n inter_subset_right
      (measure_mono_null inter_subset_left hS)
  have hAE:∀ᵐ x ∂μH[(n:ℝ)],x∉⋃ k,A k:=by
    rw [ae_iff];simpa only [mem_setOf_eq,not_not] using measure_iUnion_null hN
  filter_upwards [hAE] with x hx
  by_cases h:I x
  · exact Or.inr (Or.inr ⟨G.polar x,h⟩)
  · have hA:x∉⋃k,codimUpperDensitySet G.mass (c k) n:=by
      intro hh
      obtain ⟨k,hk⟩:=mem_iUnion.mp hh
      exact hx (mem_iUnion.mpr ⟨k,h,hk⟩)
    rcases hNo x hA with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

end
end R136
