import R339.CSWZTranslateNormalize
import R339.CSWZFurstGridGeometry
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 4000000

/-- Actual bounded chart extraction, valid with negative coordinates
as needed after anisotropic slablet normalization. -/
theorem largest_bounded_unit_cell {d:ℕ}(R:ℕ){P:Finset (Param d)}(hP:P.Nonempty)
    (hBox:∀p∈P,∀i,|p i| ≤ (R:ℝ)):
    ∃u:Lattice d,P.card ≤ (2*R+3)^d*(P.filter fun p=>p∈gridCell 1 u).card:=by
  let A:=latticeBox d (R+1:ℕ)
  let f:=fun u:Lattice d=>(P.filter fun p=>p∈gridCell 1 u).card
  have hMap:∀p∈P,gridIndex 1 p∈A:=by
    intro p hp
    exact gridIndex_mem_box (by norm_num) (by positivity) (fun i=>(hBox p hp i).trans (by push_cast;linarith))
  obtain ⟨p,hp⟩:=hP
  have hA:A.Nonempty:=⟨_,hMap p hp⟩
  obtain ⟨u,hu,hMax⟩:=Finset.exists_max_image A f hA
  refine ⟨u,?_⟩
  have H:P.card=∑v∈A,f v:=by
    rw [Finset.card_eq_sum_card_fiberwise hMap]
    apply Finset.sum_congr rfl
    intro v hv
    unfold f
    simp_rw [gridCell_iff (by norm_num:0 < (1:ℝ))]
  have hCard:A.card=(2*R+3)^d:=by
    unfold A
    rw [latticeBox_card (by positivity)]
    congr 1 <;> omega
  calc
    _=∑v∈A,f v:=H
    _ ≤ ∑v∈A,f u:=Finset.sum_le_sum hMax
    _=A.card*f u:=by simp
    _=_:=by rw [hCard]

/-- True integer chart normalization, with identical fine lattice
cells and all coarser dyadic-cell counts. -/
theorem actual_bounded_unit_normalize {d J:ℕ}(R:ℕ){P:Finset (Param d)}
    (hP:P.Nonempty)(hPg:GridPoints (dyScale J) P)(hBox:∀p∈P,∀i,|p i| ≤ (R:ℝ)):
    ∃u:Lattice d,let Q:=(P.filter fun p=>p∈gridCell 1 u).image (fun p=>p-unitOrigin u)
      Q.Nonempty∧(∀q∈Q,∀i,0 ≤ q i∧q i < 1)∧GridPoints (dyScale J) Q∧
      (P.card:ℝ) ≤ ((2*R+3:ℕ):ℝ)^d*Q.card∧(Q.card ≤ P.card)∧(∀q∈Q,q+unitOrigin u∈P)∧
      (∀i ≤ J,∀v:Lattice d,
        (projectionCoverCount (dyScale J) (Q.filter fun p=>p∈gridCell (dyScale i) v):ℝ)≤
        (projectionCoverCount (dyScale J) (P.filter fun p=>p∈gridCell (dyScale i) (v+unitShiftCode i u)):ℝ)):=by
  obtain ⟨u,hu⟩:=largest_bounded_unit_cell R hP hBox
  let W:=P.filter fun p=>p∈gridCell 1 u
  let Q:=W.image (fun p=>p-unitOrigin u)
  have hInj:Function.Injective (fun p:Param d=>p-unitOrigin u):=fun a b h=>by
    have H:=congrArg (fun z:Param d=>z+unitOrigin u) h
    simpa only [sub_add_cancel] using H
  have hCard:Q.card=W.card:=Finset.card_image_of_injective _ hInj
  have hCardP:(P.card:ℝ) ≤ ((2*R+3:ℕ):ℝ)^d*Q.card:=by rw [hCard];exact_mod_cast hu
  have hQN:Q.Nonempty:=by
    apply Finset.card_pos.mp
    by_contra! H
    rw [show Q.card=0 by omega,Nat.cast_zero,mul_zero] at hCardP
    exact (not_le_of_gt (show 0 < (P.card:ℝ) by exact_mod_cast hP.card_pos)) hCardP
  have hQG:GridPoints (dyScale J) Q:=by
    intro q hq
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    exact unitShift_gridPoint J u (hPg p (Finset.mem_filter.mp hp).1)
  refine ⟨u,hQN,?_,hQG,hCardP,hCard.trans_le (Finset.card_le_card (Finset.filter_subset _ _)),?_,?_⟩
  · intro q hq
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    exact unitShift_half u (Finset.mem_filter.mp hp).2
  · intro q hq
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
    rw [sub_add_cancel]
    exact (Finset.mem_filter.mp hp).1
  · intro i hi v
    have HSub:Q.filter (fun x=>x∈gridCell (dyScale i) v)⊆
        (P.filter (fun x=>x∈gridCell (dyScale i) (v+unitShiftCode i u))).image (fun p=>p-unitOrigin u):=by
      intro q hq
      obtain ⟨hqQ,hqC⟩:=Finset.mem_filter.mp hq
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hqQ
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,(unitShift_grid_iff i u v p).mp hqC⟩,rfl⟩
    rw [gridPoint_card (dyScale_pos J) (gridPoint_subset hPg (Finset.filter_subset _ _)),
      gridPoint_card (dyScale_pos J) (gridPoint_subset hQG (Finset.filter_subset _ _))]
    exact_mod_cast (Finset.card_le_card HSub).trans_eq (Finset.card_image_of_injective _ hInj)

/-- Positive affine-grid family under actual integer translation.
One original affine cell pays at most 5^k translated cells; incidence
point representatives and direction labels are not changed. -/
theorem actual_positive_unit_translate_count {k m J:ℕ}
    (P Q:Finset (Param (k+m)))(u:Lattice (k+m))
    (S:Param (k+m)→Finset (Lattice (k*m)))
    (hQ:∀q∈Q,q+unitOrigin u∈P):
    (affineGridFamily J Q (fun q=>S (q+unitOrigin u))).card ≤ (5:ℕ)^k*(affineGridFamily J P S).card:=by
  let δ:=dyScale J
  let A:=affineGridFamily J P S
  let N:=fun c:AffineGridCode k m=>affineCoarseNeighbors 2
    (c.1,gridIndex δ (gridCenter δ c.2-coordinateProjection (gridCenter δ c.1) (unitOrigin u)))
  have hδ:=dyScale_pos J
  have hSub:affineGridFamily J Q (fun q=>S (q+unitOrigin u))⊆A.biUnion N:=by
    intro c hc
    obtain ⟨q,hq,g,hg,rfl⟩:=affineGridFamily_mem.mp hc
    let p:=q+unitOrigin u
    let c:=affinePairCode J p g
    have hc:c∈A:=affineGridFamily_mem.mpr ⟨p,hQ q hq,g,hg,rfl⟩
    refine Finset.mem_biUnion.mpr ⟨c,hc,?_⟩
    unfold N affineCoarseNeighbors
    refine Finset.mem_image.mpr ⟨_,gridNeighbors_mem ?_,rfl⟩
    intro i
    let θ:=gridCenter δ g
    have hE:coordinateProjection θ q=coordinateProjection θ p-coordinateProjection θ (unitOrigin u):=by
      unfold p
      rw [coordinateProjection_add,add_sub_cancel_right]
    have hD:dist (coordinateProjection θ q)
        (gridCenter δ (gridIndex δ (coordinateProjection θ p))-coordinateProjection θ (unitOrigin u)) ≤ (1:ℕ)*δ:=by
      rw [hE,dist_sub_right]
      simpa using snap_dist hδ (coordinateProjection θ p)
    exact_mod_cast gridIndex_near hδ _ _ 1 hD i
  have hN:∀c∈A,(N c).card=5^k:=fun c _=>by rw [affineCoarseNeighbors_card (by norm_num)];rfl
  calc
    _ ≤ ∑c∈A,(N c).card:=(Finset.card_le_card hSub).trans Finset.card_biUnion_le
    _=∑_c∈A,5^k:=Finset.sum_congr rfl hN
    _=_:=by simp;ring
end
end R339.CSWZ
