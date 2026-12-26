import R339.CSWZStickyFiberCount
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def closedPart {d:ℕ}(P:Finset (Param d))(x:Param d)(r:ℝ):Finset (Param d):=P.filter fun p=> dist p x ≤ r

/-- Finite weighted regular support, using actual closed sup-balls
and dyadic grid cover counts. Uniform constant for every radius. -/
def FiniteStickyRegular {d : ℕ} (P : Finset (Param d)) (μ : Param d → ℝ) (δ t C : ℝ) : Prop :=
  (∀ p ∈ P, 0 ≤ μ p) ∧
  (∀ (x : Param d) (r : ℝ), δ ≤ r → finiteMass (closedPart P x r) μ ≤ C * r ^ t) ∧
  (∀ (x : Param d) (r R : ℝ), δ ≤ r → r ≤ R → (projectionCoverCount r (closedPart P x R) : ℝ) ≤ C * (R/r) ^ t)

lemma closedPart_mem {d:ℕ}{P:Finset (Param d)}{p x:Param d}{r:ℝ}:
    p∈closedPart P x r↔p∈P∧dist p x ≤ r:=Finset.mem_filter

lemma coverCount_mono {d:ℕ}{P Q:Finset (Param d)}(r:ℝ)(h:P⊆Q):
    projectionCoverCount r P ≤ projectionCoverCount r Q:=Finset.card_le_card (Finset.image_subset_image h)

lemma finite_regular_cell_mass {d:ℕ}{P:Finset (Param d)}{μ:Param d→ℝ}{δ t C:ℝ}(hδ:0 < δ)
    (hR:FiniteStickyRegular P μ δ t C)(Q:Finset (Param d))(hQ:Q⊆P)(u:Actual.Lattice d):
    finiteMass (Q.filter fun p=> gridIndex δ p=u) μ ≤ C*δ^t:=by
  have H:Q.filter (fun p=> gridIndex δ p=u)⊆closedPart P (gridCenter δ u) δ:=by
    intro p hp
    obtain ⟨hp,H⟩:=Finset.mem_filter.mp hp
    exact closedPart_mem.mpr ⟨hQ hp,grid_dist_center hδ ((gridCell_iff hδ _ _).mpr H)⟩
  exact (finiteMass_mono H (fun p hp=> hR.1 p (closedPart_mem.mp hp).1)).trans (hR.2.1 _ _ le_rfl)

lemma finite_regular_mass_cover {d:ℕ}{P:Finset (Param d)}{μ:Param d→ℝ}{δ t C:ℝ}(hδ:0 < δ)
    (hR:FiniteStickyRegular P μ δ t C)(Q:Finset (Param d))(hQ:Q⊆P):
    finiteMass Q μ ≤ C*δ^t*(projectionCoverCount δ Q:ℝ):=by
  unfold finiteMass
  rw [←Finset.sum_fiberwise_of_maps_to (s:=Q) (t:=Q.image (gridIndex δ)) (fun p hp=> Finset.mem_image_of_mem _ hp)]
  calc
    _ ≤ ∑_u∈Q.image (gridIndex δ),C*δ^t:=Finset.sum_le_sum fun u hu=> finite_regular_cell_mass hδ hR Q hQ u
    _=_:=by simp [projectionCoverCount];ring

lemma fine_cover_from_coarse_cells {d:ℕ}{P:Finset (Param d)}{μ:Param d→ℝ}{δ t C:ℝ}(hδ:0 < δ)
    (hR:FiniteStickyRegular P μ δ t C)(Q:Finset (Param d))(hQ:Q⊆P){r s:ℝ}(hr:δ ≤ r)(hrs:r ≤ s):
    (projectionCoverCount r Q:ℝ) ≤ (projectionCoverCount s Q:ℝ)*C*(s/r)^t:=by
  let U:=Q.image (gridIndex s)
  let Q_u:=fun u:Actual.Lattice d=> Q.filter fun p=> gridIndex s p=u
  have hs:0 < s:=(hδ.trans_le hr).trans_le hrs
  have hSub:Q.image (gridIndex r)⊆U.biUnion (fun u=> (Q_u u).image (gridIndex r)):=by
    intro y hy
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hy
    exact Finset.mem_biUnion.mpr ⟨gridIndex s p,Finset.mem_image_of_mem _ hp,Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,rfl⟩,rfl⟩⟩
  have hL:∀u∈U,(((Q_u u).image (gridIndex r)).card:ℝ) ≤ C*(s/r)^t:=by
    intro u hu
    have H:Q_u u⊆closedPart P (gridCenter s u) s:=by
      intro p hp
      obtain ⟨hp,hcode⟩:=Finset.mem_filter.mp hp
      exact closedPart_mem.mpr ⟨hQ hp,grid_dist_center hs ((gridCell_iff hs _ _).mpr hcode)⟩
    exact (by exact_mod_cast coverCount_mono r H : (projectionCoverCount r (Q_u u):ℝ) ≤ projectionCoverCount r (closedPart P (gridCenter s u) s)).trans
      (hR.2.2 _ _ _ hr hrs)
  calc
    _ ≤ ((U.biUnion (fun u=> (Q_u u).image (gridIndex r))).card:ℝ):=by exact_mod_cast Finset.card_le_card hSub
    _ ≤ ∑u∈U,(((Q_u u).image (gridIndex r)).card:ℝ):=by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑_u∈U,C*(s/r)^t:=Finset.sum_le_sum hL
    _=_:=by simp [U,projectionCoverCount];ring

lemma cover_pair_code_bound {k m:ℕ}(P:Finset (Param (k+m)))(θ:Param (k*m))(hθ:∀i,|θ i| ≤ 1){r:ℝ}(hr:0 < r):
    projectionCoverCount r P ≤ (4*m+11)^(k+m)*(projectionCoverCount r (P.image (coordinateProjection θ)))*(projectionCoverCount r (P.image (rightCoord (k:=k) (m:=m)))):=by
  let f:=fun p:Param (k+m)=> (gridIndex r (coordinateProjection θ p),gridIndex r (rightCoord p:Param m))
  have hD:∀p∈P,∀q∈P,f p=f q→dist p q ≤ ((2*m+4:ℕ):ℝ)*r:=by
    intro p hp q hq h
    have H1:=same_gridIndex_dist hr (congrArg Prod.fst h)
    have H2:=same_gridIndex_dist hr (congrArg Prod.snd h)
    have H:=sticky_shear_inverse_dist θ hθ p q (show 0 ≤ 2*r by positivity) (show 0 ≤ 2*r by positivity) H1 H2
    push_cast
    exact H.trans_eq (by ring)
  have hC:=finite_cover_from_code r hr P f (2*m+4) hD
  have hDE:(fun a b:Actual.Lattice k×Actual.Lattice m=>Classical.propDecidable (a=b))=(inferInstance:DecidableEq (Actual.Lattice k×Actual.Lattice m)):=Subsingleton.elim _ _
  rw [hDE] at hC
  have hSub:P.image f⊆(P.image (fun p=> gridIndex r (coordinateProjection θ p)))×ˢ(P.image (fun p=> gridIndex r (rightCoord p:Param m))):=by
    intro u hu
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hu
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,Finset.mem_image_of_mem _ hp⟩
  have HH:=Finset.card_le_card hSub
  rw [Finset.card_product] at HH
  rw [projection_cover_code]
  have Hright:projectionCoverCount r (P.image (rightCoord (k:=k) (m:=m)))=
      (P.image (fun p=> gridIndex r (rightCoord p:Param m))).card:=by unfold projectionCoverCount;rw [Finset.image_image];rfl
  rw [Hright]
  calc
    _ ≤ (P.image f).card*(2*(2*m+4)+3)^(k+m):=hC
    _ ≤ ((P.image (fun p=>gridIndex r (coordinateProjection θ p))).card*
        (P.image (fun p=>gridIndex r (rightCoord p:Param m))).card)*(2*(2*m+4)+3)^(k+m):=
      Nat.mul_le_mul_right _ HH
    _ = _ := by ring

/-- True coarse covering from a narrow projection slab and a
low-multiplicity reference p. The count comes from actual y-codes;
no Euclidean tube wrapping is assumed. -/
lemma low_fiber_slab_cover {k m:ℕ}(P W:Finset (Param (k+m)))(θ:Param (k*m))(hθ:∀i,|θ i| ≤ 1)(p:Param (k+m))
    {r R:ℝ}(hr:0 < r)(hW:W⊆fiberCandidate P θ p r R):
    projectionCoverCount r W ≤ (4*m+11)^(k+m)*5^k*fiberCount P θ p r R:=by
  have hπ:projectionCoverCount r (W.image (coordinateProjection θ)) ≤ 5^k:=by
    rw [projection_cover_code]
    let U:=gridNeighbors 2 (gridIndex r (coordinateProjection θ p))
    have hSub:W.image (fun q=> gridIndex r (coordinateProjection θ q))⊆U:=by
      intro u hu
      obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hu
      apply gridNeighbors_mem
      intro i
      have H:=gridIndex_near hr (coordinateProjection θ q) (coordinateProjection θ p) 1 (by simpa using (fiberCandidate_mem.mp (hW hq)).2.1) i
      simpa using H
    refine (Finset.card_le_card hSub).trans_eq ?_
    exact gridNeighbors_card (by norm_num) _
  have hY:projectionCoverCount r (W.image (rightCoord (k:=k) (m:=m))) ≤ fiberCount P θ p r R:=by
    unfold projectionCoverCount fiberCount fiberCode
    rw [Finset.image_image]
    exact Finset.card_le_card (Finset.image_subset_image hW)
  exact (cover_pair_code_bound W θ hθ hr).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hπ) hY)

end
end R339.CSWZ
