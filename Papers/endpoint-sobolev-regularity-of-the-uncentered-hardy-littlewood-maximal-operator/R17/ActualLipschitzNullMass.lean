import R17.BVOpenLocality
import R136.BVLipschitzCutoff
namespace R17
open MeasureTheory Set Metric Real Filter R136
open scoped ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1500000
variable {d:ℕ}[Nonempty (Fin d)]

/-- Genuine finite BV variation of a bounded global Lipschitz function
vanishes on every compact Lebesgue null set. This uses actual compact
Lipschitz polar construction and open-set distributional locality. -/
theorem actual_lipschitz_nullMass_compact {f:X d→ℝ}{L:ℝ≥0}(hL:LipschitzWith L f)
    {M:ℝ}(hM:0≤M)(hb:∀x,|f x|≤M)(G:PolarGradient univ f)
    {K:Set (X d)}(hK:IsCompact K)(hNull:volume K=0):G.mass K=0:=by
  obtain ⟨r,hr⟩:∃r:ℝ,K⊆closedBall 0 r:=(Metric.isBounded_iff_subset_closedBall 0).mp hK.isBounded
  let R:=r+1
  have hSub:K⊆ball (0:X d) R:=hr.trans (closedBall_subset_ball (by unfold R;linarith))
  obtain ⟨φ,hφ,hφK,_,hRange,hOne⟩:=compact_smooth_cutoff (isCompact_closedBall (0:X d) R) isOpen_univ (subset_univ _)
  obtain ⟨D,hD⟩:=ContDiff.lipschitzWith_of_hasCompactSupport hφK hφ (by norm_num)
  let w:=fun x=>φ x*f x
  have hW:=lipschitz_product_bounded hD hL zero_le_one hM
    (fun x=>by rw [abs_of_nonneg (hRange x).1];exact (hRange x).2) hb
  have hWK:HasCompactSupport w:=hφK.mul_right
  let H:=compactLipschitzPolar hW hWK
  have hw:Integrable w volume:=hW.continuous.integrable_of_hasCompactSupport hWK
  have hf:LocallyIntegrable f volume:=hL.continuous.locallyIntegrable
  have he: (fun x=>f x-w x)=ᵐ[(volume:Measure (X d)).restrict (ball 0 R)]fun _=>0:=by
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_ball (x:=(0:X d)) (ε:=R))] with x hx
    simp [w,hOne x (ball_subset_closedBall hx)]
  have hE:=actualBV_mass_eq_on_open_const_difference hf hw.locallyIntegrable G H isOpen_ball he
  have hN:H.mass K=0:=compactLipschitzPolar_ac hW hWK hNull
  have hEq:G.mass K=H.mass K:=by
    have hh:=congrArg (fun μ:Measure (X d)=>μ K) hE
    simpa [Measure.restrict_apply hK.measurableSet,inter_eq_left.mpr hSub] using hh
  exact hEq.trans hN

end
end R17
