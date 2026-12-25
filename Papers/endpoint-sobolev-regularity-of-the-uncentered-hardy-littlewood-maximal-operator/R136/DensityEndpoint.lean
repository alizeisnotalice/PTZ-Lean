import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace R136
open Set Metric Filter Real
open scoped Topology Classical
noncomputable section
set_option maxHeartbeats 1200000

/-- A continuous [0,1]-valued function of a positive radius with variance
vanishing at zero has exactly one limiting endpoint. -/
theorem continuous_density_endpoint {p:ℝ→ℝ} (hp:ContinuousOn p (Ioi 0))
    (hB:∀ r:ℝ,0 < r → 0≤p r ∧ p r≤1)
    (hVar:Tendsto (fun r=>p r*(1-p r)) (𝓝[>] (0:ℝ)) (𝓝 0)):
    Tendsto p (𝓝[>] (0:ℝ)) (𝓝 0) ∨ Tendsto p (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have hE:∀ᶠ r:ℝ in 𝓝[>] (0:ℝ),p r*(1-p r)<1/16:=hVar.eventually (Iio_mem_nhds (by norm_num))
  rw [eventually_nhdsWithin_iff] at hE
  obtain ⟨R,hR,hsmall⟩:=Metric.mem_nhds_iff.mp hE
  have hsmall'(r:ℝ) (hr:0<r) (hrR:r<R):p r < 1/4 ∨ 3/4 < p r:=by
    have H:=hsmall (show r∈ball 0 R from by simpa [Real.dist_eq,abs_of_pos hr] using hrR) hr
    by_contra hh
    push_neg at hh
    have H1:0≤p r-1/4:=sub_nonneg.mpr hh.1
    have H2:0≤3/4-p r:=sub_nonneg.mpr hh.2
    nlinarith [mul_nonneg H1 H2]
  let r0:=R/2
  have h0:0<r0:=by unfold r0;positivity
  have h0R:r0<R:=by unfold r0;linarith
  rcases hsmall' r0 h0 h0R with hl|hu
  · left
    have Hside:∀ r:ℝ,0 < r → r < R → p r < 1/4:=by
      intro r hr hrR
      rcases hsmall' r hr hrR with h|h
      · exact h
      · exfalso
        have Hc:ContinuousOn p (Ioo 0 R):=hp.mono (fun x hx=>hx.1)
        have HH:=isPreconnected_Ioo.intermediate_value (show r0∈Ioo 0 R from ⟨h0,h0R⟩)
          (show r∈Ioo 0 R from ⟨hr,hrR⟩) Hc
        obtain ⟨s,hs,hps⟩:=HH (show (1/2:ℝ)∈Icc (p r0) (p r) from ⟨by linarith,by linarith⟩)
        rcases hsmall' s hs.1 hs.2 with h'|h' <;> linarith
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h:=fun r=>2*(p r*(1-p r)))
      (by simpa using (tendsto_const_nhds (x:=(2:ℝ))).mul hVar)
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact (hB r hr).1
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)] with r hr hrR
      have H:=Hside r hr hrR
      nlinarith [mul_nonneg (hB r hr).1 (show 0≤1/2-p r by linarith)]
  · right
    have Hside:∀ r:ℝ,0 < r → r < R → 3/4 < p r:=by
      intro r hr hrR
      rcases hsmall' r hr hrR with h|h
      · exfalso
        have Hc:ContinuousOn p (Ioo 0 R):=hp.mono (fun x hx=>hx.1)
        have HH:=isPreconnected_Ioo.intermediate_value (show r∈Ioo 0 R from ⟨hr,hrR⟩)
          (show r0∈Ioo 0 R from ⟨h0,h0R⟩) Hc
        obtain ⟨s,hs,hps⟩:=HH (show (1/2:ℝ)∈Icc (p r) (p r0) from ⟨by linarith,by linarith⟩)
        rcases hsmall' s hs.1 hs.2 with h'|h' <;> linarith
      · exact h
    have H:Tendsto (fun r=>1-p r) (𝓝[>] (0:ℝ)) (𝓝 0):=by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (h:=fun r=>2*(p r*(1-p r)))
        (by simpa using (tendsto_const_nhds (x:=(2:ℝ))).mul hVar)
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact sub_nonneg.mpr (hB r hr).2
      · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)] with r hr hrR
        have H:=Hside r hr hrR
        nlinarith [mul_nonneg (sub_nonneg.mpr (hB r hr).2) (show 0≤p r-1/2 by linarith)]
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub H

end
end R136
