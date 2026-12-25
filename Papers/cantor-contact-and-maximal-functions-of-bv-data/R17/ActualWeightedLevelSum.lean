import R17.ActualMeshWeightedCover

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1300000
variable {d M:ℕ} [Nonempty (Fin d)]

/-- Sum the exact physical weighted-cover estimates over all finite
levels. The constants are independent of the number of levels. -/
theorem actualWeightedLevelSum (s:ℕ→ℝ) (hs:∀k,0<s k) (hd:0<d) (N:ℕ) {B:ℝ}
    (hpad:∀k≤N,B+4*s k<s k*(M:ℝ))
    (F w:ℕ→X d→ℝ≥0∞) (hF:∀k,Measurable (F k)) (hw:∀k,Measurable (w k))
    (hS:∀k≤N,Function.support (F k)⊆coordinateBox d (B+s k))
    {C R:ℝ≥0∞} (hR:R≠⊤) (D a ψ:ℕ→LatticeIndex d M→ℝ≥0∞)
    (hcost:∀k≤N,∀p∈validMeshCells (d:=d) (M:=M) (s k) B,∀j:Subcell d,
      (∫⁻x in closedBall (subcellCenter (s k) p j) (s k),F k x ∂volume)≤
        C*(D k p+∑q∈gridNeighborhood 5 p,a k q))
    (hweight:∀k≤N,∀p∈validMeshCells (d:=d) (M:=M) (s k) B,∀j:Subcell d,
      ∀ᵐx∂(volume:Measure (X d)).restrict (closedBall (subcellCenter (s k) p j) (s k)),
        w k x ≤ R∧∀q∈gridNeighborhood 5 p,w k x ≤ ψ k q):
    (∑k∈range (N+1),∫⁻x,w k x*F k x ∂volume)≤
      C*((d+1)^d:ℕ)*(R*(∑k∈range (N+1),∑p,D k p)+(11^d:ℕ)*(∑k∈range (N+1),∑q,ψ k q*a k q)):=by
  refine (sum_le_sum fun k hk=>actualMeshWeightedCover (hs k) hd (hpad k (by have H:=mem_range.mp hk;omega))
    (hF k) (hw k) (hS k (by have H:=mem_range.mp hk;omega)) hR (D k) (a k) (ψ k)
    (hcost k (by have H:=mem_range.mp hk;omega)) (hweight k (by have H:=mem_range.mp hk;omega))).trans_eq ?_
  simp_rw [←mul_sum,sum_add_distrib]
  rw [←mul_sum,←mul_sum]

end
end R17
