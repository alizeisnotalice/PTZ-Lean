import R339.CSWZStickyGraph
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

def relativeDirection {k m:ℕ}(Δ:ℝ)(θ0 θ:Param (k*m)):Param (k*m):=
  affineGridMap Δ⁻¹ (-Δ⁻¹ • θ0) θ
def normalizedProjection {k:ℕ}(Δ:ℝ)(u:Actual.Lattice k)(x:Param k):Param k:=
  affineGridMap Δ⁻¹ (-Δ⁻¹ • gridCenter Δ u) x

lemma normalizedProjection_sub {k:ℕ}(Δ:ℝ)(u:Actual.Lattice k)(x:Param k):
    normalizedProjection Δ u x=Δ⁻¹ • (x-gridCenter Δ u):=by
  unfold normalizedProjection affineGridMap
  rw [smul_sub,sub_eq_add_neg,neg_smul]

lemma relative_projection_identity {k m:ℕ}(Δ:ℝ)(u:Actual.Lattice k)(θ0 θ:Param (k*m))(p:Param (k+m)):
    normalizedProjection Δ u (coordinateProjection θ p)=normalizedProjection Δ u (coordinateProjection θ0 p)+
      slopeApply (relativeDirection Δ θ0 θ) (rightCoord p:Param m):=by
  ext i
  unfold normalizedProjection relativeDirection affineGridMap coordinateProjection slopeApply rightCoord paramEntry
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  have H:(∑j:Fin m,(Δ⁻¹*θ (finProdFinEquiv (i,j))+-Δ⁻¹*θ0 (finProdFinEquiv (i,j)))*p (Fin.natAdd k j))=
      Δ⁻¹*((∑j:Fin m,θ (finProdFinEquiv (i,j))*p (Fin.natAdd k j))-(∑j:Fin m,θ0 (finProdFinEquiv (i,j))*p (Fin.natAdd k j))):=by
    rw [←Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [H]
  ring

lemma graph_point_projection_near {k m:ℕ}{δ Δ s:ℝ}(hδ:0 < δ)(hΔ:0 < Δ)(hE:Δ⁻¹*δ=s)(hs:0 < s)
    (u:Actual.Lattice k)(θ0 θ:Param (k*m))(hθ:∀i,|relativeDirection Δ θ0 θ i| ≤ 1)(p:Param (k+m)):
    dist ((stickyGraphPoint θ0 δ Δ s u p).1+slopeApply (relativeDirection Δ θ0 θ) (stickyGraphPoint θ0 δ Δ s u p).2)
      (normalizedProjection Δ u (coordinateProjection θ p)) ≤ ((m:ℝ)+1)*s:=by
  let φ:=relativeDirection Δ θ0 θ
  let x:=coordinateProjection θ0 p
  let y:Param m:=rightCoord p
  let x':=normalizedX δ Δ u (gridIndex δ x)
  let y':=snap s y
  have hx':x'=normalizedProjection Δ u (snap δ x):=by unfold x' normalizedX snap;rw [normalizedProjection_sub]
  have hX:dist x' (normalizedProjection Δ u x) ≤ s:=by
    rw [hx']
    unfold normalizedProjection
    rw [affineGridMap_dist (inv_pos.mpr hΔ)]
    rw [←hE]
    exact mul_le_mul_of_nonneg_left (by rw [dist_comm];exact snap_dist hδ _) (inv_nonneg.mpr hΔ.le)
  have hY:dist (slopeApply φ y':Param k) (slopeApply φ y) ≤ (m:ℝ)*s:=
    (signed_slope_dist φ hθ y' y).trans (mul_le_mul_of_nonneg_left (by unfold y';rw [dist_comm];exact snap_dist hs _) (by positivity))
  change dist (x'+slopeApply φ y') (normalizedProjection Δ u (coordinateProjection θ p)) ≤ _
  rw [relative_projection_identity]
  exact (dist_add_add_le _ _ _ _).trans ((add_le_add hX hY).trans_eq (by ring))

/-- Actual graph projections after shear, coarse slab normalization,
and dyadic rounding. Every graph point is paid to its PREIMAGE
direction projection cell; explicit finite neighbor expansion. -/
theorem sticky_graph_projection_count {k m:ℕ}(Q0 Q:Finset (Param (k+m)))(θ0 θ:Param (k*m))
    {δ Δ s:ℝ}(hδ:0 < δ)(hΔ:0 < Δ)(hs:0 < s)(hE:Δ⁻¹*δ=s)(hθ:∀i,|relativeDirection Δ θ0 θ i| ≤ 1)
    (H:Finset (Actual.Lattice k×Actual.Lattice m))(u:Actual.Lattice k):
    projectionCoverCount s ((stickyGraph Q0 Q θ0 δ Δ s H u).image (fun z=> z.1+slopeApply (relativeDirection Δ θ0 θ) z.2)) ≤ 
      (2*m+7)^k*(projectionCoverCount δ ((referenceSlab Q θ0 Δ u).image (coordinateProjection θ))):=by
  let φ:=relativeDirection Δ θ0 θ
  let W:=referenceSlab Q θ0 Δ u
  let U:=W.image (fun p=> gridIndex δ (coordinateProjection θ p))
  let V:=U.image (fun v=> gridIndex s (normalizedProjection Δ u (gridCenter δ v)))
  let K:ℤ:=(m:ℤ)+3
  let G:=stickyGraph Q0 Q θ0 δ Δ s H u
  let f:=fun z:Param k×Param m=> z.1+slopeApply φ z.2
  have hSub:(G.image f).image (gridIndex s)⊆gridExpand K V:=by
    intro a ha
    obtain ⟨b,hb,rfl⟩:=Finset.mem_image.mp ha
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hb
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
    have hW:p∈W:=referenceSlab_mem.mpr ⟨(Finset.mem_inter.mp (selectedHeavySlab_mem.mp hp).1).2,(selectedHeavySlab_mem.mp hp).2.2⟩
    let v:=gridIndex δ (coordinateProjection θ p)
    let c:=normalizedProjection Δ u (gridCenter δ v)
    have hNear:=graph_point_projection_near hδ hΔ hE hs u θ0 θ hθ p
    have hR:dist (normalizedProjection Δ u (coordinateProjection θ p)) c ≤ s:=by
      unfold c normalizedProjection
      rw [affineGridMap_dist (inv_pos.mpr hΔ)]
      rw [←hE]
      exact mul_le_mul_of_nonneg_left (grid_dist_center hδ ((gridCell_iff hδ _ _).mpr rfl)) (inv_nonneg.mpr hΔ.le)
    have H2:=dist_triangle (f (stickyGraphPoint θ0 δ Δ s u p)) (normalizedProjection Δ u (coordinateProjection θ p)) c
    have hD:dist (f (stickyGraphPoint θ0 δ Δ s u p)) c ≤ ((m+2:ℕ):ℝ)*s:=by
      change dist (f (stickyGraphPoint θ0 δ Δ s u p)) (normalizedProjection Δ u (coordinateProjection θ p)) ≤ ((m:ℝ)+1)*s at hNear
      push_cast
      linarith only [H2,hNear,hR]
    refine Finset.mem_biUnion.mpr ⟨gridIndex s c,Finset.mem_image.mpr ⟨v,Finset.mem_image_of_mem _ hW,rfl⟩,?_⟩
    exact gridNeighbors_mem (fun i=> by simpa [K] using gridIndex_near hs _ _ (m+2) hD i)
  have hCard:=Finset.card_le_card hSub
  have hExp:=gridExpand_card (show 0 ≤ K by unfold K;positivity) V
  have hEq:(2*K+1).toNat=2*m+7:=by unfold K;omega
  rw [hEq] at hExp
  rw [projection_cover_code]
  change ((G.image f).image (gridIndex s)).card≤_
  exact hCard.trans (hExp.trans ((Nat.mul_le_mul_right _ (Finset.card_image_le : V.card ≤ U.card)).trans_eq (mul_comm _ _)))

end
end R339.CSWZ
