import R339.CSWZStickyReference
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def rectCode {k m:ℕ}(θ:Param (k*m))(r s:ℝ)(p:Param (k+m)):Actual.Lattice k×Actual.Lattice m:=
  (gridIndex r (coordinateProjection θ p),gridIndex s (rightCoord p:Param m))

def rectCell {k m:ℕ}(P:Finset (Param (k+m)))(θ:Param (k*m))(r s:ℝ)(u:Actual.Lattice k×Actual.Lattice m):Finset (Param (k+m)):=
  P.filter fun p=> rectCode θ r s p=u

lemma rectCell_mem {k m:ℕ}{P:Finset (Param (k+m))}{θ:Param (k*m)}{r s:ℝ}{u:Actual.Lattice k×Actual.Lattice m}{p:Param (k+m)}:
    p∈rectCell P θ r s u↔p∈P∧rectCode θ r s p=u:=Finset.mem_filter
lemma rectCell_subset {k m:ℕ}{P:Finset (Param (k+m))}{θ:Param (k*m)}{r s:ℝ}{u:Actual.Lattice k×Actual.Lattice m}:
    rectCell P θ r s u⊆P:=Finset.filter_subset _ _

/-- The number of shear rectangles at dyadic-compatible coarse
widths is bounded by actual ambient cover count. -/
theorem rect_code_count {k m:ℕ}(P:Finset (Param (k+m)))(θ:Param (k*m))(hθ:∀i,|θ i| ≤ 1)
    {r s:ℝ}(hs:0 < s)(hsr:s ≤ r):
    (P.image (rectCode θ r s)).card ≤ (projectionCoverCount s P)*(2*m+5)^k:=by
  let T:=P.image (gridIndex s)
  let G:=fun t:Actual.Lattice (k+m)=> 
    (gridNeighbors ((m:ℤ)+2) (gridIndex r (coordinateProjection θ (gridCenter s t)))).image
      (fun u=> (u,fun i:Fin m=> t (Fin.natAdd k i)))
  have hSub:P.image (rectCode θ r s)⊆T.biUnion G:=by
    intro u hu
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hu
    let v:=gridIndex s p
    have hv:v∈T:=Finset.mem_image_of_mem _ hp
    have hd:dist p (gridCenter s v) ≤ s:=grid_dist_center hs ((gridCell_iff hs _ _).mpr rfl)
    have HD:dist (coordinateProjection θ p) (coordinateProjection θ (gridCenter s v)) ≤ ((m+1:ℕ):ℝ)*r:=by
      push_cast
      exact (signed_projection_dist θ hθ p (gridCenter s v)).trans (mul_le_mul_of_nonneg_left (hd.trans hsr) (by positivity))
    have hc:=gridIndex_near (hs.trans_le hsr) _ _ (m+1) HD
    refine Finset.mem_biUnion.mpr ⟨v,hv,Finset.mem_image.mpr ⟨gridIndex r (coordinateProjection θ p),gridNeighbors_mem ?_,rfl⟩⟩
    exact fun i=> by simpa using hc i
  calc
    _ ≤ (T.biUnion G).card:=Finset.card_le_card hSub
    _ ≤ ∑t∈T,(G t).card:=Finset.card_biUnion_le
    _ ≤ ∑_t∈T,(2*m+5)^k:=by
      apply Finset.sum_le_sum
      intro t ht
      refine Finset.card_image_le.trans_eq ?_
      rw [gridNeighbors_card (by positivity)]
      congr 1
    _=_:=by simp [T,projectionCoverCount]

/-- Coarse rectangle's actual mass, from a physical ball covering
the full shear rectangle. No artificial density substitute. -/
theorem rect_cell_mass_bound {k m:ℕ}(P Q:Finset (Param (k+m)))(μ:Param (k+m) → ℝ)
    (θ:Param (k*m))(hθ:∀i,|θ i| ≤ 1){δ t C r s:ℝ}(hδ:0 < δ)(hs:δ ≤ s)(hsr:s ≤ r)(hC:0 ≤ C)
    (hReg:FiniteStickyRegular P μ δ t C)(hQ:Q⊆P)(u:Actual.Lattice k×Actual.Lattice m):
    finiteMass (rectCell Q θ r s u) μ ≤ C*(((m:ℝ)+2)*r)^t:=by
  let W:=rectCell Q θ r s u
  have hs0:=hδ.trans_le hs
  have hr0:=hs0.trans_le hsr
  by_cases hW:W.Nonempty
  · obtain ⟨p,hp⟩:=hW
    have hSub:W⊆closedPart P p (((m:ℝ)+2)*r):=by
      intro q hq
      have he:rectCode θ r s q=rectCode θ r s p:=(rectCell_mem.mp hq).2.trans (rectCell_mem.mp hp).2.symm
      have H1:=same_gridIndex_dist_sharp hr0 (congrArg Prod.fst he)
      have H2:=same_gridIndex_dist_sharp hs0 (congrArg Prod.snd he)
      have H:=sticky_shear_inverse_dist θ hθ q p hr0.le hs0.le H1 H2
      refine closedPart_mem.mpr ⟨hQ (rectCell_mem.mp hq).1,H.trans ?_⟩
      have HH:=mul_le_mul_of_nonneg_left hsr (by positivity:0 ≤ (m:ℝ)+1)
      linarith only [HH]
    have hRδ:δ ≤ ((m:ℝ)+2)*r:=(hs.trans hsr).trans (by nlinarith only [Nat.cast_nonneg (α:=ℝ) m,hr0,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hr0.le])
    exact (finiteMass_mono hSub (fun q hq=> hReg.1 q (closedPart_mem.mp hq).1)).trans (hReg.2.1 _ _ hRδ)
  · change finiteMass W μ ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hW]
    simp [finiteMass]
    exact mul_nonneg hC (Real.rpow_nonneg (by positivity) _)

/-- Micro rectangle mass from actual low vertical count at r=δ,
R=s. Fine projection cell and actual right coarse cell are sufficient
for the exact high/low fiber receiver. -/
theorem micro_cell_mass_bound {k m:ℕ}(P Q:Finset (Param (k+m)))(μ:Param (k+m) → ℝ)
    (θ:Param (k*m))(hθ:∀i,|θ i| ≤ 1){δ t C s L:ℝ}(hδ:0 < δ)(hs:δ ≤ s)(hC:0 ≤ C)(hL:0 ≤ L)
    (hReg:FiniteStickyRegular P μ δ t C)(hQ:Q⊆P)(hLow:∀p∈Q,(fiberCount P θ p δ s:ℝ) ≤ L)
    (u:Actual.Lattice k×Actual.Lattice m):
    finiteMass (rectCell Q θ δ s u) μ ≤ ((4*m+11:ℕ):ℝ)^(k+m)*5^k*L*C^2*δ^t:=by
  let W:=rectCell Q θ δ s u
  by_cases hW:W.Nonempty
  · obtain ⟨p,hp⟩:=hW
    have hSub:W⊆fiberCandidate P θ p δ s:=by
      intro q hq
      have he:rectCode θ δ s q=rectCode θ δ s p:=(rectCell_mem.mp hq).2.trans (rectCell_mem.mp hp).2.symm
      exact fiberCandidate_mem.mpr ⟨hQ (rectCell_mem.mp hq).1,same_gridIndex_dist_sharp hδ (congrArg Prod.fst he),same_gridIndex_dist_sharp (hδ.trans_le hs) (congrArg Prod.snd he)⟩
    have H:=low_fiber_local_mass P W μ θ hθ p hδ le_rfl hC hL hReg hSub (hLow p (rectCell_mem.mp hp).1)
    rw [div_self hδ.ne',Real.one_rpow,mul_one] at H
    exact H
  · change finiteMass W μ ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hW]
    simp [finiteMass]
    positivity

/-- Comparison between actual rectangle mass and the number of
occupied micro x-cells, by summing actual disjoint fibers. -/
lemma rect_mass_le_micro_code {k m:ℕ}(Q:Finset (Param (k+m)))(μ:Param (k+m) → ℝ)
    (θ:Param (k*m))(δ Δ s:ℝ)(u:Actual.Lattice k×Actual.Lattice m)(B:ℝ)
    (hμ:∀p∈Q,0 ≤ μ p)(hB:∀v:Actual.Lattice k×Actual.Lattice m,finiteMass (rectCell Q θ δ s v) μ ≤ B):
    finiteMass (rectCell Q θ Δ s u) μ ≤ 
      (projectionCoverCount δ ((rectCell Q θ Δ s u).image (coordinateProjection θ)):ℝ)*B:=by
  let W:=rectCell Q θ Δ s u
  let U:=W.image (fun p=> gridIndex δ (coordinateProjection θ p))
  have hSub:∀v∈U,W.filter (fun p=> gridIndex δ (coordinateProjection θ p)=v)⊆rectCell Q θ δ s (v,u.2):=by
    intro v hv p hp
    obtain ⟨hp,hc⟩:=Finset.mem_filter.mp hp
    obtain ⟨hp,hR⟩:=rectCell_mem.mp hp
    have HY:gridIndex s (rightCoord p:Param m)=u.2:=congrArg Prod.snd hR
    exact rectCell_mem.mpr ⟨hp,Prod.ext hc HY⟩
  have hEq:finiteMass W μ=∑v∈U,finiteMass (W.filter fun p=> gridIndex δ (coordinateProjection θ p)=v) μ:=
    (Finset.sum_fiberwise_of_maps_to (fun p hp=> Finset.mem_image_of_mem _ hp) μ).symm
  rw [projection_cover_code]
  calc
    _=∑v∈U,finiteMass (W.filter fun p=> gridIndex δ (coordinateProjection θ p)=v) μ:=hEq
    _ ≤ ∑_v∈U,B:=Finset.sum_le_sum fun v hv=> (finiteMass_mono (hSub v hv) (fun p hp=> hμ p (rectCell_mem.mp hp).1)).trans (hB (v,u.2))
    _=_:=by simp [U,W]

end
end R339.CSWZ
