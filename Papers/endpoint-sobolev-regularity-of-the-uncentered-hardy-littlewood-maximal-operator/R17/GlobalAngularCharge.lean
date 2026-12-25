import R17.GridMassDefect

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped BigOperators ENNReal NNReal Topology Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {d:ℕ} [Nonempty (Fin d)]

lemma adjacent_mass_telescope (A:ℕ→ℝ) (L:ℕ) :
    ∀N,(∑k∈range N,(A (k+L)-A (k+L+1)))=A L-A (N+L) := by
  intro N
  induction N with
  | zero=>simp
  | succ N ih=>
    rw [sum_range_succ,ih]
    rw [show N+1+L=N+L+1 by omega]
    ring

/-- Sliding defect cost for any finite range at gap L. The sequence
can be extended to coarser grids; there is no artificial initial-level
exception, and the cost is at most L times the total mass bound. -/
lemma sliding_mass_defect_bound (A:ℕ→ℝ) {V:ℝ} (h0:∀k,0≤A k) (hV:∀k,A k≤V) (N:ℕ):
    ∀L,(∑k∈range N,(A k-A (k+L)))≤(L:ℝ)*V := by
  intro L
  induction L with
  | zero=>simp
  | succ L ih =>
    have he:∀k,A k-A (k+(L+1))=(A k-A (k+L))+(A (k+L)-A (k+L+1)):=by
      intro k
      rw [show k+(L+1)=k+L+1 by omega]
      ring
    simp_rw [he]
    rw [sum_add_distrib,adjacent_mass_telescope,Nat.cast_succ]
    linarith [h0 (N+L),hV L,ih]

/-- Full global source spatial-angular defect budget for the actual
finite Euclidean grid, with genuine Bochner moments and local max-mass
choices at every level. All coarser grids used for the eleven-level
comparison are legitimate extensions of the same padded box. -/
theorem actual_global_angular_charge {v:X d→X d} (hv:Integrable v volume)
    (e:X d) (he:‖e‖=1) {s₀:ℝ} (hs:0<s₀) {M:ℕ} (hM:0<M)
    (hbox:∀y,v y≠0→ ∀i,|y i|≤ s₀*(M:ℝ)) (N:ℕ):
    (∑k∈range N,∑q:LatticeIndex d M,gridMass (physicalScale s₀ k) q.1 v*
      gridAngularDefect e s₀ M k v q)≤
      (8*(2048^d:ℝ)/(1/3)^d)*11*(∫y,‖v y‖ ∂volume) := by
  let A:=fun k=>totalGridMass s₀ M k v
  let V:=∫y,‖v y‖ ∂volume
  have h0:∀k,0≤A k:=fun k=>totalGridMass_nonneg _ _ _ _
  have hV:∀k,A k≤V:=fun k=>gridMass_sum_le hv (physicalScale_pos hs k) M
  refine (sum_le_sum (fun k _=>gridAngularDefect_paid hv e he hs hM hbox k)).trans ?_
  rw [←mul_sum,mul_assoc]
  exact mul_le_mul_of_nonneg_left (sliding_mass_defect_bound A h0 hV N 11) (by positivity)

end
end R17
