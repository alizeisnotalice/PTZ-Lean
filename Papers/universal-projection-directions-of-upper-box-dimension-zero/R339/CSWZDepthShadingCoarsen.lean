import R339.CSWZDepthCoarsen
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

/-- Coarsen an arbitrary finite actual point/shading configuration
through the last finitely many dyadic levels. Point, direction and
affine-cell losses are all explicit; no balancing premise is
imposed on the original fine direction fibers. -/
theorem actual_depth_shading_coarsen {k m j n:ℕ}(hn:n ≤ j)
    (P:Finset (Param (k+m)))(hP:P.Nonempty)(hBox:∀p∈P,p∈unitCube (k+m))
    (M:ℕ)(hM:0 < M)(S:Param (k+m)→Finset (Lattice (k*m)))
    (γ C:ℝ)(hC:0 ≤ C)(hS:∀p∈P,(S p).card=M)
    (hDir:∀p∈P,∀g∈S p,StrictGridDirection j g)
    (hSp:∀p∈P,directionGridSpread j (S p) γ C):
    let Q:=P.image (snap (dyScale n))
    let K:ℝ:=depthFiberBound (k*m) j n
    ∃M':ℕ,0 < M'∧(M:ℝ) ≤ K*M'∧∃T:Param (k+m)→Finset (Lattice (k*m)),
      (∀q∈Q,(T q).card=M')∧(∀q∈Q,∀g∈T q,StrictGridDirection n g)∧
      (∀q∈Q,directionGridSpread n (T q) γ (K^2*C))∧
      (affineGridFamily n Q T).card ≤ (4*m+5)^k*(affineGridFamily j P S).card:=by
  let Q:=P.image (snap (dyScale n))
  let K:ℝ:=depthFiberBound (k*m) j n
  have hK:0 < K:=by unfold K;exact_mod_cast depthFiberBound_pos (k*m) j n
  let M':ℕ:=⌈(M:ℝ)/K⌉₊
  have hM0:0 < (M:ℝ):=by exact_mod_cast hM
  have hM'0:0 < M':=by exact_mod_cast (div_pos hM0 hK).trans_le (Nat.le_ceil _)
  have hMass:(M:ℝ) ≤ K*M':=by
    have H:=(div_le_iff₀ hK).mp (Nat.le_ceil ((M:ℝ)/K))
    simpa only [mul_comm] using H
  have hRep:∀q:Param (k+m),∃p,q∈Q→p∈P∧snap (dyScale n) p=q:=by
    intro q
    by_cases hq:q∈Q
    · obtain ⟨p,hp,he⟩:=Finset.mem_image.mp hq
      exact ⟨p,fun _=>⟨hp,he⟩⟩
    · exact ⟨0,fun H=>(hq H).elim⟩
  choose p0 hRep using hRep
  let V:=fun q=>(S (p0 q)).image (directionParent j n)
  have hChoose:∀q:Param (k+m),∃Tq:Finset (Lattice (k*m)),q∈Q→Tq⊆V q∧Tq.card=M':=by
    intro q
    by_cases hq:q∈Q
    · have H:=direction_depth_parent_card hn (S (p0 q))
      rw [hS _ (hRep q hq).1] at H
      have H1:(M:ℝ) ≤ K*(V q).card:=by unfold V K;exact_mod_cast H
      have H2:M' ≤ (V q).card:=Nat.ceil_le.mpr ((div_le_iff₀ hK).mpr (by simpa only [mul_comm] using H1))
      obtain ⟨Tq,hTq,hCard⟩:=Finset.exists_subset_card_eq H2
      exact ⟨Tq,fun _=>⟨hTq,hCard⟩⟩
    · exact ⟨∅,fun H=>(hq H).elim⟩
  choose T hT using hChoose
  have hTV:∀q∈Q,T q⊆V q:=fun q hq=>(hT q hq).1
  have hTcard:∀q∈Q,(T q).card=M':=fun q hq=>(hT q hq).2
  have hTdir:∀q∈Q,∀g∈T q,StrictGridDirection n g:=by
    intro q hq g hg
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp (hTV q hq hg)
    exact strictGridDirection_parent v (hDir _ (hRep q hq).1 v hv)
  have hTsp:∀q∈Q,directionGridSpread n (T q) γ (K^2*C):=by
    intro q hq
    have H:=actual_depth_direction_spread hn (S (p0 q)) hC (hSp _ (hRep q hq).1)
    have hVM:((V q).card:ℝ) ≤ M:=by
      unfold V
      rw [←hS _ (hRep q hq).1]
      exact_mod_cast Finset.card_image_le
    have hVCount:((V q).card:ℝ) ≤ K*(T q).card:=by rw [hTcard q hq];exact hVM.trans hMass
    have HH:=directionGridSpread_restrict (mul_nonneg hK.le hC) (hTV q hq) K hK.le hVCount H
    simpa only [pow_two,mul_assoc] using HH
  refine ⟨M',hM'0,hMass,T,hTcard,hTdir,hTsp,?_⟩
  let A:=affineGridFamily j P S
  let U:=fun c:AffineGridCode k m=>affineCoarseNeighbors (2*m+2:ℕ) (affineCodeParent j n c)
  have hSub:affineGridFamily n Q T⊆A.biUnion U:=by
    intro c hc
    obtain ⟨q,hq,g,hg,rfl⟩:=affineGridFamily_mem.mp hc
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp (hTV q hq hg)
    let c:=affinePairCode j (p0 q) v
    have hc:c∈A:=affineGridFamily_mem.mpr ⟨p0 q,(hRep q hq).1,v,hv,rfl⟩
    have hθ:∀a,|gridCenter (dyScale j) v a| ≤ 1:=fun a=>by
      have H:=hDir _ (hRep q hq).1 v hv a
      exact abs_le.mpr ⟨by linarith only [H.1],H.2.le⟩
    have H:=affine_parent_near hn (p0 q) (hBox _ (hRep q hq).1) v hθ
    rw [(hRep q hq).2] at H
    exact Finset.mem_biUnion.mpr ⟨c,hc,affineCoarseNeighbors_symm H⟩
  have hCard:∀c∈A,(U c).card=(4*m+5)^k:=by
    intro c hc
    unfold U
    rw [affineCoarseNeighbors_card (by positivity)]
    have HE:(2*((2*m+2:ℕ):ℤ)+1).toNat=4*m+5:=by omega
    rw [HE]
  calc
    _ ≤ ∑c∈A,(U c).card:=(Finset.card_le_card hSub).trans Finset.card_biUnion_le
    _=∑_c∈A,(4*m+5)^k:=Finset.sum_congr rfl hCard
    _=_:=by simp;ring
end
end R339.CSWZ
