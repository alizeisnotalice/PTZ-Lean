import R17.WeightedLocalReceiver
import R17.PaddedMeshReceiver

namespace R17
open MeasureTheory Finset Set Metric Real Filter
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section
set_option maxHeartbeats 2000000
variable {d M:ℕ} [Nonempty (Fin d)]

/-- All local inequalities on the true finite subcell covering assemble
to one weighted physical integral, with a dimension-only overlap
factor. Both cancellation and bad-cell/receiver masses are paid in
their separate correct quantities. -/
theorem actualMeshWeightedCover {s B:ℝ} (hs:0<s) (hd:0<d) (hpad:B+4*s<s*(M:ℝ))
    {F w:X d→ℝ≥0∞} (hF:Measurable F) (hw:Measurable w)
    (hS:Function.support F⊆coordinateBox d (B+s))
    {C R:ℝ≥0∞} (hR:R ≠ ⊤) (D a ψ:LatticeIndex d M→ℝ≥0∞)
    (hcost:∀p∈validMeshCells (d:=d) (M:=M) s B,∀j:Subcell d,
      (∫⁻x in closedBall (subcellCenter s p j) s,F x ∂volume)≤
        C*(D p+∑q∈gridNeighborhood 5 p,a q))
    (hweight:∀p∈validMeshCells (d:=d) (M:=M) s B,∀j:Subcell d,
      ∀ᵐx∂(volume:Measure (X d)).restrict (closedBall (subcellCenter s p j) s),
        w x ≤ R∧∀q∈gridNeighborhood 5 p,w x ≤ ψ q):
    (∫⁻x,w x*F x ∂volume)≤
      C*((d+1)^d:ℕ)*(R*(∑p,D p)+(11^d:ℕ)*∑q,ψ q*a q):=by
  let S:=validMeshCells (d:=d) (M:=M) s B
  let Q:=fun a:LatticeIndex d M×Subcell d=>closedBall (subcellCenter s a.1 a.2) s
  have hcov:∀ᵐx∂(volume:Measure (X d)),w x*F x≠0→∃a∈S×ˢ(Finset.univ:Finset (Subcell d)),x∈Q a:=by
    apply Eventually.of_forall
    intro x hx
    have hF':F x≠0:=fun H=>hx (by rw [H,mul_zero])
    obtain ⟨p,hp,j,hj⟩:=validMesh_cover hs hd hpad (hS hF')
    exact ⟨(p,j),Finset.mem_product.mpr ⟨hp,mem_univ _⟩,hj⟩
  have H:=lintegral_finiteCover volume (S×ˢ(Finset.univ:Finset (Subcell d))) Q (fun _ _=>measurableSet_closedBall) (hw.mul hF) hcov
  rw [Finset.sum_product] at H
  refine H.trans ?_
  refine (sum_le_sum fun p hp=>sum_le_sum fun j _=>weightedLocalReceiver volume
    (S:=gridNeighborhood 5 p) measurableSet_closedBall hR a ψ (hcost p hp j) (hweight p hp j)).trans ?_
  simp_rw [sum_const,nsmul_eq_mul,Finset.card_univ]
  have hN:Fintype.card (Subcell d)=(d+1)^d:=by simp [Subcell]
  -- The exact subcell number is independent of the cell and the scale.
  simp only [hN]
  have Hsum:(∑p∈S,((d+1)^d:ℕ)*(C*(R*D p+∑q∈gridNeighborhood 5 p,ψ q*a q)))≤
      ((d+1)^d:ℕ)*(C*(R*(∑p,D p)+(11^d:ℕ)*∑q,ψ q*a q)):=by
    simp_rw [←mul_sum]
    apply mul_le_mul_left'
    apply mul_le_mul_left'
    rw [sum_add_distrib,←mul_sum]
    exact add_le_add
      (mul_le_mul_left' (sum_le_sum_of_subset (subset_univ S)) _)
      ((sum_le_sum_of_subset (f:=fun p:LatticeIndex d M=>∑q∈gridNeighborhood 5 p,ψ q*a q) (subset_univ S)).trans
        (gridNeighborhood_mass_sum 5 (fun q=>ψ q*a q)))
  exact Hsum.trans_eq (by ac_rfl)

end
end R17
