import R17.ActualWeightedLevelSum

namespace R17
open MeasureTheory Set Metric Real Filter Finset
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 1700000
variable {d M:ℕ} [Nonempty (Fin d)]

/-- Real-valued specialization retaining the exact finite budget
constants, without requiring any measure-theoretic dominated convergence
of the finite histories. -/
theorem realWeightedLevelSum (s:ℕ→ℝ) (hs:∀k,0<s k) (hd:0<d) (N:ℕ) {B:ℝ}
    (hpad:∀k≤N,B+4*s k<s k*(M:ℝ))
    (F w:ℕ→X d→ℝ) (hF:∀k,Measurable (F k)) (hw:∀k,Measurable (w k))
    (hFn:∀k x,0 ≤ F k x) (hwn:∀k x,0 ≤ w k x)
    (hS:∀k≤N,Function.support (F k)⊆coordinateBox d (B+s k))
    {C R:ℝ} (hC:0≤C) (hR:0≤R) (D a ψ:ℕ→LatticeIndex d M→ℝ)
    (hD:∀k p,0 ≤ D k p) (ha:∀k q,0 ≤ a k q) (hψ:∀k q,0 ≤ ψ k q)
    (hcost:∀k≤N,∀p∈validMeshCells (d:=d) (M:=M) (s k) B,∀j:Subcell d,
      (∫⁻x in closedBall (subcellCenter (s k) p j) (s k),ENNReal.ofReal (F k x) ∂volume)≤
        ENNReal.ofReal (C*(D k p+∑q∈gridNeighborhood 5 p,a k q)))
    (hweight:∀k≤N,∀p∈validMeshCells (d:=d) (M:=M) (s k) B,∀j:Subcell d,
      ∀ᵐx∂(volume:Measure (X d)).restrict (closedBall (subcellCenter (s k) p j) (s k)),
        w k x ≤ R∧∀q∈gridNeighborhood 5 p,w k x ≤ ψ k q):
    (∑k∈range (N+1),∫⁻x,ENNReal.ofReal (w k x*F k x) ∂volume)≤
      ENNReal.ofReal (C*((d+1)^d:ℕ)*(R*(∑k∈range (N+1),∑p,D k p)+(11^d:ℕ)*(∑k∈range (N+1),∑q,ψ k q*a k q))):=by
  let D':=fun k p=>ENNReal.ofReal (D k p)
  let a':=fun k q=>ENNReal.ofReal (a k q)
  let ψ':=fun k q=>ENNReal.ofReal (ψ k q)
  have hS':∀k≤N,Function.support (fun x=>ENNReal.ofReal (F k x))⊆coordinateBox d (B+s k):=by
    intro k hk x hx
    apply hS k hk
    intro H
    exact hx (by change ENNReal.ofReal (F k x)=0;rw [H,ENNReal.ofReal_zero])
  have hcost':∀k≤N,∀p∈validMeshCells (d:=d) (M:=M) (s k) B,∀j:Subcell d,
      (∫⁻x in closedBall (subcellCenter (s k) p j) (s k),ENNReal.ofReal (F k x) ∂volume)≤
        ENNReal.ofReal C*(D' k p+∑q∈gridNeighborhood 5 p,a' k q):=by
    intro k hk p hp j
    refine (hcost k hk p hp j).trans_eq ?_
    rw [ENNReal.ofReal_mul hC,ENNReal.ofReal_add (hD _ _) (sum_nonneg fun q _=>ha _ q),
      ENNReal.ofReal_sum_of_nonneg (fun q _=>ha _ q)]
  have hweight':∀k≤N,∀p∈validMeshCells (d:=d) (M:=M) (s k) B,∀j:Subcell d,
      ∀ᵐx∂(volume:Measure (X d)).restrict (closedBall (subcellCenter (s k) p j) (s k)),
        ENNReal.ofReal (w k x)≤ENNReal.ofReal R∧∀q∈gridNeighborhood 5 p,ENNReal.ofReal (w k x)≤ψ' k q:=by
    intro k hk p hp j
    exact (hweight k hk p hp j).mono (fun x hx=>⟨ENNReal.ofReal_le_ofReal hx.1,fun q hq=>ENNReal.ofReal_le_ofReal (hx.2 q hq)⟩)
  have HH:=actualWeightedLevelSum s hs hd N hpad (fun k x=>ENNReal.ofReal (F k x)) (fun k x=>ENNReal.ofReal (w k x))
    (fun k=>(hF k).ennreal_ofReal) (fun k=>(hw k).ennreal_ofReal) hS' ENNReal.ofReal_ne_top D' a' ψ' hcost' hweight'
  simp_rw [←ENNReal.ofReal_mul (hwn _ _)] at HH
  refine HH.trans_eq ?_
  have hDt:(∑k∈range (N+1),∑p,D' k p)=ENNReal.ofReal (∑k∈range (N+1),∑p,D k p):=by
    unfold D'
    simp_rw [←ENNReal.ofReal_sum_of_nonneg (fun p _=>hD _ p)]
    exact (ENNReal.ofReal_sum_of_nonneg (fun k _=>sum_nonneg fun p _=>hD k p)).symm
  have hAt:(∑k∈range (N+1),∑q,ψ' k q*a' k q)=ENNReal.ofReal (∑k∈range (N+1),∑q,ψ k q*a k q):=by
    unfold ψ' a'
    simp_rw [←ENNReal.ofReal_mul (hψ _ _),←ENNReal.ofReal_sum_of_nonneg (fun q _=>mul_nonneg (hψ _ q) (ha _ q))]
    exact (ENNReal.ofReal_sum_of_nonneg (fun k _=>sum_nonneg fun q _=>mul_nonneg (hψ k q) (ha k q))).symm
  rw [hDt,hAt]
  have hDsum:0≤(∑k∈range (N+1),∑p,D k p):=sum_nonneg fun k _=>sum_nonneg fun p _=>hD k p
  have hAsum:0≤(∑k∈range (N+1),∑q,ψ k q*a k q):=sum_nonneg fun k _=>sum_nonneg fun q _=>mul_nonneg (hψ k q) (ha k q)
  rw [←ENNReal.ofReal_natCast ((d+1)^d),←ENNReal.ofReal_natCast (11^d),
    ←ENNReal.ofReal_mul hC,←ENNReal.ofReal_mul hR,
    ←ENNReal.ofReal_mul (Nat.cast_nonneg _),←ENNReal.ofReal_add (mul_nonneg hR hDsum) (mul_nonneg (Nat.cast_nonneg _) hAsum),
    ←ENNReal.ofReal_mul (mul_nonneg hC (Nat.cast_nonneg _))]

end
end R17
