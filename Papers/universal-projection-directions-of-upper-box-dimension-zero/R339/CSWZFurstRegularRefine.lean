import R339.CSWZFurstCommonDirections
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

lemma zoomMap_dist {d:ℕ}(n:ℕ)(q x y:Param d):
    dist (zoomMap n q x) (zoomMap n q y)=(dyScale n)⁻¹*dist x y:=by
  unfold zoomMap
  rw [dist_eq_norm,←smul_sub,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (dyScale_pos n).le),←dist_eq_norm,dist_sub_right]

lemma zoom_cover_bound {d:ℕ}(n:ℕ)(q:Param d)(W:Finset (Param d)){r:ℝ}(hr:0<r):
    projectionCoverCount r (zoomPoints n q W)≤5^d*projectionCoverCount (dyScale n*r) W:=by
  let Δ:=dyScale n
  let T:=W.image (gridIndex (Δ*r))
  let f:=fun u:Lattice d=>gridIndex r (zoomMap n q (gridCenter (Δ*r) u))
  have hΔ:=dyScale_pos n
  have hR:0<Δ*r:=mul_pos hΔ hr
  have hSub:((zoomPoints n q W).image (gridIndex r))⊆gridExpand 2 (T.image f):=by
    intro z hz
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hp
    let u:=gridIndex (Δ*r) w
    have H:=grid_dist_center hR ((gridCell_iff hR w u).mpr rfl)
    have H1:dist (zoomMap n q w) (zoomMap n q (gridCenter (Δ*r) u))≤(1:ℕ)*r:=by
      rw [zoomMap_dist]
      have H2:=mul_le_mul_of_nonneg_left H (inv_nonneg.mpr hΔ.le)
      norm_num
      exact H2.trans_eq (by rw [←mul_assoc,inv_mul_cancel₀ hΔ.ne',one_mul])
    exact Finset.mem_biUnion.mpr ⟨f u,Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hw),gridNeighbors_mem (fun i=>by exact_mod_cast gridIndex_near hr _ _ 1 H1 i)⟩
  refine (Finset.card_le_card hSub).trans ((gridExpand_card (by norm_num:0≤(2:ℤ)) (T.image f)).trans ?_)
  exact (Nat.mul_le_mul_right _ Finset.card_image_le).trans_eq (by unfold T projectionCoverCount Δ;rw [show (2*(2:ℤ)+1).toNat=5 by rfl];ring)

lemma zoom_closedPart_cover {d j n:ℕ}(hn:n≤j)(q:Param d)(P W:Finset (Param d))(hW:W⊆P)(t C:ℝ)
    (hReg:RegularGridSupport j P t C):
    ∀ (x:Param d) (r R:ℝ), dyScale (j-n) ≤ r → r ≤ R → (projectionCoverCount r (closedPart (zoomPoints n q W) x R):ℝ) ≤ 5^d*C*(R/r)^t:=by
  intro x r R hr hR
  let Δ:=dyScale n
  let x0:=q+Δ • x
  have hΔ:=dyScale_pos n
  have hr0:0<r:=(dyScale_pos _).trans_le hr
  have hE:dyScale j=Δ*dyScale (j-n):=by unfold Δ; rw [←dyScale_mul,Nat.add_sub_of_le hn]
  let W0:=closedPart W x0 (Δ*R)
  have hSub:closedPart (zoomPoints n q W) x R⊆zoomPoints n q W0:=by
    intro z hz
    obtain ⟨hz,hzR⟩:=closedPart_mem.mp hz
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hz
    have hE1:zoomMap n q x0=x:=by unfold zoomMap x0;rw [add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hΔ.ne',one_smul]
    have H:=zoomMap_dist n q p x0
    rw [hE1] at H
    have H':dist p x0≤Δ*R:=by
      have H1:(Δ⁻¹)*dist p x0≤R:=H ▸ hzR
      have H2:=mul_le_mul_of_nonneg_left H1 (show 0≤Δ from hΔ.le)
      rwa [←mul_assoc,mul_inv_cancel₀ (show Δ≠0 from hΔ.ne'),one_mul] at H2
    exact Finset.mem_image.mpr ⟨p,closedPart_mem.mpr ⟨hp,H'⟩,rfl⟩
  have hW0:W0⊆closedPart P x0 (Δ*R):=fun p hp=>closedPart_mem.mpr ⟨hW (closedPart_mem.mp hp).1,(closedPart_mem.mp hp).2⟩
  have hReg0:=hReg.2.2.2.2 x0 (Δ*r) (Δ*R) (hE ▸ mul_le_mul_of_nonneg_left hr hΔ.le) (mul_le_mul_of_nonneg_left hR hΔ.le)
  have H: (projectionCoverCount (Δ*r) W0:ℝ)≤C*(R/r)^t:=
    (by exact_mod_cast coverCount_mono (Δ*r) hW0 : (projectionCoverCount (Δ*r) W0:ℝ)≤projectionCoverCount (Δ*r) (closedPart P x0 (Δ*R))).trans (by rwa [mul_div_mul_left _ _ hΔ.ne'] at hReg0)
  exact (by exact_mod_cast (coverCount_mono r hSub).trans (zoom_cover_bound n q W0 hr0) :
    (projectionCoverCount r (closedPart (zoomPoints n q W) x R):ℝ)≤(5:ℝ)^d*projectionCoverCount (Δ*r) W0).trans ((mul_le_mul_of_nonneg_left H (by positivity)).trans_eq (by ring))

/-- Select an actual family of uniformly sized coarse point fibers,
retaining a logarithmic fraction of the total number of input
points. This is the spatial balancing needed for regularity,
rather than an assumption that every occupied input cube is large. -/
theorem select_point_fiber_mass {d:ℕ}(P:Finset (Param d))(hP:P.Nonempty)(n N:ℕ)(hN:P.card≤2^N):
    ∃P'⊆P,∃H:ℕ,0<H∧P.card≤(N+1)*P'.card∧
      (∀q∈coarsePoints n P',H≤(pointFiber n P' q).card∧(pointFiber n P' q).card<2*H):=by
  let B:=coarsePoints n P
  let f:=fun q=>(pointFiber n P q).card
  obtain ⟨a,ha,hRet⟩:=dyadic_weighted_bin B f (fun q=>(f q:ℝ)) N
    (fun q hq=>⟨(pointFiber_nonempty hq).card_pos,(Finset.card_le_card (Finset.filter_subset _ _)).trans hN⟩)
  let Q:=B.filter fun q=>Nat.log 2 (f q)=a
  let P':=P.filter fun p=>snap (dyScale n) p∈Q
  have hQ:Q⊆B:=Finset.filter_subset _ _
  have hP':P'⊆P:=Finset.filter_subset _ _
  have hEq:coarsePoints n P'=Q:=by
    ext q
    constructor
    · intro hq
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hq
      exact (Finset.mem_filter.mp hp).2
    · intro hq
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp (hQ hq)
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp,hq⟩)
  have hSame:∀q∈Q,pointFiber n P' q=pointFiber n P q:=by
    intro q hq
    ext p
    simp [pointFiber,P',hq]
    aesop
  have hSize:P'.card=∑q∈Q,f q:=by
    rw [←pointFiber_card_sum P',hEq]
    exact Finset.sum_congr rfl fun q hq=>congrArg Finset.card (hSame q hq)
  have hR:P.card≤(N+1)*P'.card:=by
    have H:(P.card:ℝ)≤((N:ℝ)+1)*P'.card:=by
      rw [←pointFiber_card_sum P,hSize,Nat.cast_sum,Nat.cast_sum]
      exact hRet
    exact_mod_cast H
  refine ⟨P',hP',2^a,by positivity,hR,?_⟩
  rw [hEq]
  intro q hq
  rw [hSame q hq]
  have H:2^a≤f q∧f q<2^(a+1):=(Nat.log_eq_iff (Or.inr ⟨by norm_num,(pointFiber_nonempty (hQ hq)).card_pos.ne'⟩)).mp (Finset.mem_filter.mp hq).2
  exact ⟨H.1,H.2.trans_le (by rw [pow_succ,Nat.mul_comm])⟩

end
end R339.CSWZ
