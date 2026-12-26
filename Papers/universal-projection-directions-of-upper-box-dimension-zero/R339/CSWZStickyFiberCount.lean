import R339.CSWZStickyFiberGeometry
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma projection_cover_code {k m:ℕ}(P:Finset (Param (k+m)))(θ:Param (k*m))(r:ℝ):
    projectionCoverCount r (P.image (coordinateProjection θ))=
      (P.image (fun p=> gridIndex r (coordinateProjection θ p))).card:=by
  unfold projectionCoverCount
  rw [Finset.image_image]
  rfl

/-- Every high approximate projection fiber supplies M distinct
vertical cells. Distinct projected cells are charged to actual
fine ambient cells with bounded overlap, including signed θ. -/
theorem high_fiber_projection_count {k m:ℕ}(P Q W:Finset (Param (k+m)))(θ:Param (k*m))(hθ:∀i,|θ i| ≤ 1)
    {δ:ℝ}(hδ:0 < δ)(M:ℝ)(hHigh:∀p∈Q,M ≤ fiberCount P θ p δ 1)
    (hW:∀p∈Q,fiberCandidate P θ p δ 1⊆W):
    M*(projectionCoverCount δ (Q.image (coordinateProjection θ)):ℝ) ≤ 
      ((2*m+7:ℕ):ℝ)^k*(projectionCoverCount δ W:ℝ):=by
  let U:=Q.image (fun p=> gridIndex δ (coordinateProjection θ p))
  have hA:∀u:Actual.Lattice k,∃p:Param (k+m),u∈U→p∈Q∧gridIndex δ (coordinateProjection θ p)=u:=by
    intro u
    by_cases hu:u∈U
    · obtain ⟨p,hp,hEq⟩:=Finset.mem_image.mp hu
      exact ⟨p,fun _=> ⟨hp,hEq⟩⟩
    · exact ⟨0,fun h=> (hu h).elim⟩
  choose p0 hp0 using hA
  let F:=fun u:Actual.Lattice k=> (fiberCode P θ (p0 u) δ 1).image (fun v=> (u,v))
  let S:=U.biUnion F
  let T:=W.image (gridIndex δ)
  let K:ℤ:=(m:ℤ)+3
  let G:=fun t:Actual.Lattice (k+m)=> 
    (gridNeighbors K (gridIndex δ (coordinateProjection θ (gridCenter δ t)))).image
      (fun u=> (u,fun i:Fin m=> t (Fin.natAdd k i)))
  have hSub:S⊆T.biUnion G:=by
    intro z hz
    obtain ⟨u,hu,hz⟩:=Finset.mem_biUnion.mp hz
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hv
    let t:=gridIndex δ q
    have ht:t∈T:=Finset.mem_image_of_mem _ (hW _ (hp0 u hu).1 hq)
    have hQ:=fiberCandidate_mem.mp hq
    have hNear:dist (coordinateProjection θ (p0 u)) (coordinateProjection θ (gridCenter δ t)) ≤ ((m+2:ℕ):ℝ)*δ:=by
      have H1:=dist_triangle (coordinateProjection θ (p0 u)) (coordinateProjection θ q) (coordinateProjection θ (gridCenter δ t))
      have H2:=signed_projection_dist θ hθ q (gridCenter δ t)
      have hD:dist q (gridCenter δ t) ≤ δ:=grid_dist_center hδ ((gridCell_iff hδ _ _).mpr rfl)
      have H3:=H2.trans (mul_le_mul_of_nonneg_left hD (by positivity))
      have H4:dist (coordinateProjection θ (p0 u)) (coordinateProjection θ q)≤δ:=by rw [dist_comm];exact hQ.2.1
      push_cast
      linarith only [H1,H3,H4]
    have hCode:=gridIndex_near hδ _ _ (m+2) hNear
    rw [(hp0 u hu).2] at hCode
    have hU:u∈gridNeighbors K (gridIndex δ (coordinateProjection θ (gridCenter δ t))):=by
      apply gridNeighbors_mem
      intro i
      simpa [K] using hCode i
    exact Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_image.mpr ⟨u,hU,rfl⟩⟩
  have hS: S.card=∑u∈U,fiberCount P θ (p0 u) δ 1:=by
    unfold S
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro u hu
      unfold F fiberCount
      exact Finset.card_image_of_injective _ (fun a b h=> congrArg Prod.snd h)
    · intro u hu u' hu' hne
      change Disjoint (F u) (F u')
      rw [Finset.disjoint_left]
      intro z hz hz'
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hz
      obtain ⟨v',hv',h⟩:=Finset.mem_image.mp hz'
      exact hne (congrArg Prod.fst h).symm
  have hCount:∀t∈T,(G t).card ≤ (2*m+7)^k:=by
    intro t ht
    refine Finset.card_image_le.trans_eq ?_
    rw [gridNeighbors_card (by unfold K;positivity)]
    congr 1
  have hUpper:S.card ≤ T.card*(2*m+7)^k:=by
    calc
      _ ≤ (T.biUnion G).card:=Finset.card_le_card hSub
      _ ≤ ∑t∈T,(G t).card:=Finset.card_biUnion_le
      _ ≤ ∑_t∈T,(2*m+7)^k:=Finset.sum_le_sum hCount
      _=_:=by simp
  have hL:M*(U.card:ℝ) ≤ S.card:=by
    rw [hS,Nat.cast_sum]
    calc
      _=∑u∈U,M:=by simp;ring
      _ ≤ _:=Finset.sum_le_sum fun u hu=> hHigh _ (hp0 u hu).1
  rw [projection_cover_code]
  exact hL.trans ((by exact_mod_cast hUpper : (S.card:ℝ) ≤ (T.card:ℝ)*((2*m+7:ℕ):ℝ)^k).trans_eq (by unfold T projectionCoverCount;ring))

end
end R339.CSWZ
