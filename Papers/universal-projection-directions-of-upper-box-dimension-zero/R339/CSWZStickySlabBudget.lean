import R339.CSWZStickyGraphProjection
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 1200000

lemma ref_slab_proj_diameter {k m:ℕ}(P Q:Finset (Param (k+m)))(hBox:∀p∈P,p∈unitCube (k+m))(hQ:Q⊆P)
    (θ0 θ:Param (k*m)){Δ:ℝ}(hΔ:0 < Δ)(hθ:∀i,|relativeDirection Δ θ0 θ i| ≤ 1)(u:Actual.Lattice k)
    {p q:Param (k+m)}(hp:p∈referenceSlab Q θ0 Δ u)(hq:q∈referenceSlab Q θ0 Δ u):
    dist (coordinateProjection θ p) (coordinateProjection θ q) ≤ ((m:ℝ)+1)*Δ:=by
  have h1:=same_gridIndex_dist_sharp hΔ ((referenceSlab_mem.mp hp).2.trans (referenceSlab_mem.mp hq).2.symm)
  have h2:=unit_right_dist hBox (hQ (referenceSlab_mem.mp hp).1) (hQ (referenceSlab_mem.mp hq).1)
  have h3:dist (normalizedProjection Δ u (coordinateProjection θ0 p)) (normalizedProjection Δ u (coordinateProjection θ0 q)) ≤ 1:=by
    unfold normalizedProjection
    rw [affineGridMap_dist (inv_pos.mpr hΔ)]
    simpa only [inv_mul_cancel₀ hΔ.ne'] using mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hΔ.le)
  have h4:dist (slopeApply (relativeDirection Δ θ0 θ) (rightCoord p:Param m):Param k) (slopeApply (relativeDirection Δ θ0 θ) (rightCoord q:Param m)) ≤ (m:ℝ):=
    (signed_slope_dist _ hθ _ _).trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have H:dist (normalizedProjection Δ u (coordinateProjection θ p)) (normalizedProjection Δ u (coordinateProjection θ q)) ≤ (m:ℝ)+1:=by
    rw [relative_projection_identity Δ u θ0 θ p,relative_projection_identity Δ u θ0 θ q]
    exact (dist_add_add_le _ _ _ _).trans ((add_le_add h3 h4).trans_eq (add_comm _ _))
  unfold normalizedProjection at H
  rw [affineGridMap_dist (inv_pos.mpr hΔ)] at H
  apply (div_le_iff₀ hΔ).mp
  simpa [div_eq_inv_mul,mul_comm] using H

theorem reference_slab_projection_budget {k m:ℕ}(P Q:Finset (Param (k+m)))(μ:Param (k+m) → ℝ)
    (θ0 θ:Param (k*m))(hθ:∀i,|θ i| ≤ 1)
    {δ Δ r C t M L:ℝ}(hδ:0 < δ)(hΔ:0 < Δ)(hr:2*δ ≤ r)(hrW:4*((m:ℝ)+1)*Δ ≤ r)(hC:0 ≤ C)(hL:0 ≤ L)
    (hReg:FiniteStickyRegular P μ δ t C)(hBox:∀p∈P,p∈unitCube (k+m))(hQ:Q⊆P)
    (hHigh:∀p∈Q,M ≤ fiberCount P θ p δ 1)(hLow:∀p∈Q,(fiberCount P θ p r 1:ℝ) ≤ L)
    (hRel':∀i,|relativeDirection Δ θ0 θ i| ≤ 1)(u:Actual.Lattice k):
    M*(projectionCoverCount δ ((referenceSlab Q θ0 Δ u).image (coordinateProjection θ)):ℝ) ≤ 
      ((2*m+7:ℕ):ℝ)^k*((4*m+11:ℕ):ℝ)^(k+m)*5^k*L*C*(r/δ)^t:=by
  let S:=referenceSlab Q θ0 Δ u
  have hS:S⊆Q:=Finset.filter_subset _ _
  by_cases hSN:S.Nonempty
  · obtain ⟨p0,hp0⟩:=hSN
    refine high_low_sparse_slab P S μ θ hθ hδ hr hC hL hReg hBox (hS.trans hQ) (coordinateProjection θ p0) ?_ ?_ ?_
    · intro p hp
      exact (ref_slab_proj_diameter P Q hBox hQ θ0 θ hΔ hRel' u hp hp0).trans (by linarith only [hrW])
    · exact fun p hp=> hHigh p (hS hp)
    · exact fun p hp=> hLow p (hS hp)
  · change M*(projectionCoverCount δ (S.image _):ℝ) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hSN]
    simp [projectionCoverCount]
    have hr0:0 < r:=by linarith
    positivity

lemma heavy_Y_card_partition {k m:ℕ}(H:Finset (Actual.Lattice k×Actual.Lattice m))(s:ℝ)(hs:0 < s)(u:Actual.Lattice k):
    (H.filter (fun v=> v.1=u)).card=(stickyYSet H s u).card:=by
  unfold stickyYSet
  rw [Finset.card_image_of_injective _ (gridCenter_injective hs)]
  rw [Finset.card_image_of_injOn]
  intro v hv v' hv' he
  exact Prod.ext ((Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hv').2.symm) he

lemma heavy_slab_mass_bound {k m:ℕ}(Q0 Q:Finset (Param (k+m)))(μ:Param (k+m) → ℝ)
    (hμ:∀p∈Q0,0 ≤ μ p)(θ0:Param (k*m))(Δ s:ℝ)(hs:0 < s)
    (H:Finset (Actual.Lattice k×Actual.Lattice m))(u:Actual.Lattice k)(B:ℝ)
    (hB:∀v:Actual.Lattice k×Actual.Lattice m,finiteMass (rectCell Q0 θ0 Δ s v) μ ≤ B):
    finiteMass (selectedHeavySlab Q0 Q θ0 Δ s H u) μ ≤ B*((stickyYSet H s u).card:ℝ):=by
  rw [←heavy_Y_card_partition H s hs u,selectedHeavySlab_mass_partition]
  calc
    _ ≤ ∑_v∈H.filter (fun v=> v.1=u),B:=Finset.sum_le_sum fun v hv=> 
      (finiteMass_mono (fun p hp=> rectCell_mem.mpr ⟨(Finset.mem_inter.mp (rectCell_mem.mp hp).1).1,(rectCell_mem.mp hp).2⟩)
        (fun p hp=> hμ p (rectCell_mem.mp hp).1)).trans (hB v)
    _=_:=by simp;ring

end
end R339.CSWZ
