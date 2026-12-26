import R339.CSWZDescendantCounts
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 4500000

lemma descendants_eq_empty_of_notparent {d B i j:ℕ}(hij:i≤j)(P:Finset (Param d)){u:Param d}
    (hu:u∉cubeParent B i P):descendants B i j P u=∅:=by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hxP,hxu⟩:=Finset.mem_filter.mp hx
  apply hu
  have H:snap (baseScale B i) x∈cubeParent B i (cubeParent B j P):=Finset.mem_image_of_mem _ hxP
  rwa [cubeParent_nested hij,hxu] at H
lemma coarse_cell_fine_count {d B n i j:ℕ}(hij:i≤j)(hj:j≤n)
    {P:Finset (Param d)}(hPg:GridPoints (baseScale B n) P)(hU:CubeUniform B n P)(v:Lattice d):
    (((P.filter fun x=>snap (baseScale B i) x=gridCenter (baseScale B i) v).image (snap (baseScale B j))).card:ℝ)≤
      (cubeParent B j P).card/(cubeParent B i P).card:=by
  let u:=gridCenter (baseScale B i) v
  have hSub:(P.filter fun x=>snap (baseScale B i) x=u).image (snap (baseScale B j))⊆descendants B i j P u:=by
    intro y hy
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨hxP,hxu⟩:=Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hxP,by rw [snap_base_nested hij];exact hxu⟩
  have H:((descendants B i j P u).card:ℝ)≤(cubeParent B j P).card/(cubeParent B i P).card:=by
    by_cases hu:u∈cubeParent B i P
    · exact (descendant_ratio hPg hU hij hj hu).le
    · rw [descendants_eq_empty_of_notparent hij P hu,Finset.card_empty,Nat.cast_zero];positivity
  exact (show (((P.filter fun x=>snap (baseScale B i) x=u).image (snap (baseScale B j))).card:ℝ)≤_ by exact_mod_cast Finset.card_le_card hSub).trans H

lemma snap_coverCount {d:ℕ}{δ:ℝ}(hδ:0<δ)(P:Finset (Param d)):
    projectionCoverCount δ P=(P.image (snap δ)).card:=by
  unfold projectionCoverCount
  change (P.image (gridIndex δ)).card=(P.image (gridCenter δ∘gridIndex δ)).card
  rw [←Finset.image_image,Finset.card_image_of_injective _ (gridCenter_injective hδ)]
lemma snap_coverCount_nested {d i j:ℕ}(hij:i≤j)(P:Finset (Param d)):
    projectionCoverCount (dyScale i) P≤projectionCoverCount (dyScale j) P:=by
  rw [snap_coverCount (dyScale_pos i),snap_coverCount (dyScale_pos j)]
  have he:(P.image (snap (dyScale j))).image (snap (dyScale i))=P.image (snap (dyScale i)):=by rw [Finset.image_image];exact Finset.image_congr (fun x _=>snap_nested hij x)
  rw [←he]
  exact Finset.card_image_le

/-- Exact near-coarse-level cover bound for an actual cube-uniform
configuration. It yields literal local Katz–Tao regularity when the
coarse counts have the appropriate growth ratio. -/
theorem uniform_ball_cover_blocks {d B n i j:ℕ}(hij:i≤j)(hj:j≤n)
    {P:Finset (Param d)}(hPg:GridPoints (baseScale B n) P)(hU:CubeUniform B n P)(x:Param d):
    (projectionCoverCount (baseScale B j) (P.filter fun y=>y∈ball x (baseScale B i)):ℝ)≤
      (5:ℝ)^d*((cubeParent B j P).card/(cubeParent B i P).card):=by
  let r:=baseScale B i
  let δ:=baseScale B j
  let V:=gridNeighbors 2 (gridIndex r x)
  let Q:=P.filter fun y=>y∈ball x r
  have hSub:Q.image (snap δ)⊆ V.biUnion (fun v=>(P.filter fun z=>snap r z=gridCenter r v).image (snap δ)):=by
    intro y hy
    obtain ⟨z,hz,rfl⟩:=Finset.mem_image.mp hy
    obtain ⟨hzP,hzBall⟩:=Finset.mem_filter.mp hz
    have hN:gridIndex r z∈V:=gridNeighbors_mem (fun l=>by simpa using gridIndex_near (baseScale_pos B i) z x 1 (by simpa using hzBall.le) l)
    exact Finset.mem_biUnion.mpr ⟨_,hN,Finset.mem_image.mpr ⟨z,Finset.mem_filter.mpr ⟨hzP,rfl⟩,rfl⟩⟩
  have hCard:(Q.image (snap δ)).card≤∑v∈V,((P.filter fun z=>snap r z=gridCenter r v).image (snap δ)).card:=(Finset.card_le_card hSub).trans Finset.card_biUnion_le
  rw [snap_coverCount (baseScale_pos B j)]
  change ((Q.image (snap δ)).card:ℝ)≤_
  calc
    _≤∑v∈V,(((P.filter fun z=>snap r z=gridCenter r v).image (snap δ)).card:ℝ):=by exact_mod_cast hCard
    _≤∑v∈V,((cubeParent B j P).card/(cubeParent B i P).card:ℝ):=Finset.sum_le_sum fun v _=>coarse_cell_fine_count hij hj hPg hU v
    _=(V.card:ℝ)*((cubeParent B j P).card/(cubeParent B i P).card:ℝ):=by simp [nsmul_eq_mul]
    _=_:=by
      have he:V.card=5^d:=gridNeighbors_card (by norm_num:0≤(2:ℤ)) (gridIndex r x)
      rw [he];push_cast;rfl

/-- The actual regularity bound when the coarse counts stay near the
critical growth profile. This is the near-linear branching receiver
in CSWZ II §3.4, still at block scales; interpolation follows by the
monotonicity of the ball and dyadic covers. -/
theorem uniform_nearlinear_block_regular {d B n:ℕ}{P:Finset (Param d)}
    (hPg:GridPoints (baseScale B n) P)(hU:CubeUniform B n P)
    {t ξ:ℝ}(hξ:0≤ξ)
    (hNear:∀i≤n,(baseScale B n)^ξ*(baseScale B i)^(-t)≤(cubeParent B i P).card∧
      (cubeParent B i P).card≤(baseScale B n)^(-ξ)*(baseScale B i)^(-t)):
    ∀i j:ℕ,i≤j→j≤n→∀x:Param d,
      (projectionCoverCount (baseScale B j) (P.filter fun y=>y∈ball x (baseScale B i)):ℝ)≤
      (5:ℝ)^d*(baseScale B n)^(-2*ξ)*(baseScale B i/baseScale B j)^t:=by
  intro i j hij hj x
  let δ:=baseScale B n
  let r:=baseScale B i
  let s:=baseScale B j
  have hP:=cubeUniform_nonempty hU
  have hr:=baseScale_pos B i
  have hs:=baseScale_pos B j
  have hδ:=baseScale_pos B n
  have hCard:0<((cubeParent B i P).card:ℝ):=by exact_mod_cast parentCard_pos P hP (n:=i)
  have hi:=hij.trans hj
  have hRat:(cubeParent B j P).card/(cubeParent B i P).card≤δ^(-2*ξ)*(r/s)^t:=by
    have hA:0<δ^ξ*r^(-t):=mul_pos (Real.rpow_pos_of_pos hδ _) (Real.rpow_pos_of_pos hr _)
    calc
      _≤(δ^(-ξ)*s^(-t))/(δ^ξ*r^(-t)):=div_le_div₀ (by positivity) (hNear j hj).2 hA (hNear i hi).1
      _=_:=by
        rw [Real.rpow_neg hδ.le,Real.rpow_neg hs.le,Real.rpow_neg hr.le,show -2*ξ=(-ξ)+(-ξ) by ring,
          Real.rpow_add hδ,Real.rpow_neg hδ.le,Real.div_rpow hr.le hs.le]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hδ ξ),ne_of_gt (Real.rpow_pos_of_pos hr t),ne_of_gt (Real.rpow_pos_of_pos hs t)]
        <;> ring
  refine (uniform_ball_cover_blocks hij hj hPg hU x).trans ?_
  exact (mul_le_mul_of_nonneg_left hRat (by positivity:(0:ℝ)≤5^d)).trans_eq (by ring)
end
end R339.CSWZ
