import R339.CSWZPackLabelTree
import R339.CSWZRankDeficitBudget
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 6000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

/-- Actual projection branch lower. A is the packing-label
uniform tree (B in Shmerkin's comparison); H carries actual
rank geometry. The log factor is exactly the actual cardinal
of H, not an approximate replacement by its formal dimension. -/
theorem actual_projection_branch_sum {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    (P H:Finset (Param d))(hPg:GridPoints (baseScale L n) P)(hHg:GridPoints (baseScale L n) H)
    (hHHalf:∀x∈H,∀i,0≤x i∧x i<1)
    (r m R S:ℕ→ℕ)(hP:packTreeData b L n P r m R)(hH:rankTreeData b L n H r S):
    Real.log 2*(∑i∈Finset.range n,(m i:ℝ))+Real.log H.card≤
      Real.log (P+H).card+(n:ℝ)*Real.log (sumPackConstant d):=by
  let c:=fun i:ℕ=>((2^(m i):ℕ):ℝ)*(S i:ℝ)/(sumPackConstant d:ℝ)
  have hC:0<(sumPackConstant d:ℝ):=by unfold sumPackConstant;positivity
  have hLocal:∀i<n,∀p∈sumPairLevels L i P H,
      ∃F⊆sumPairChildren L i P H p,c i≤F.card∧
        ∀x∈F,∀y∈F,x≠y→(4*(d:ℝ))*baseScale L (i+1)<‖sumPairPoint b x-sumPairPoint b y‖:=by
    intro i hi p hp
    obtain ⟨hp1,hp2⟩:=Finset.mem_product.mp hp
    let A:=cubeChildren L i (cubeParent L (i+1) P) p.1
    let B:=cubeChildren L i (cubeParent L (i+1) H) p.2
    let A':=A.image (framePoint b)
    let B':=B.image (framePoint b)
    let h:=baseScale L (i+1)
    let T:ℝ:=((2*d+1:ℕ):ℝ)
    have hA:A.card=R i:=(hP.1.2 i hi).2.2 p.1 hp1
    have hB:B.card=S i:=((hH.2 i hi).2.2.2.2 p.2 hp2).1
    have hBn:B.Nonempty:=Finset.card_pos.mp (hB.symm ▸ (hH.2 i hi).2.1)
    have hBg:GridPoints h B:=gridPoint_subset (cubeParent_grid L (i+1) H) (Finset.filter_subset _ _)
    obtain ⟨W,hW,u,hTube⟩:=((hH.2 i hi).2.2.2.2 p.2 hp2).2.1
    have hBTube:∀x∈B',∃z:W,‖x-(u+(z:E))‖≤T*h:=by
      intro x hx
      obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
      exact hTube y hy
    have hPack:2^(m i)≤packingSize A' (perpProjection W) ((2*T+4*d)*h):=by
      have H1:2^(m i)≤projectionPack A' (projectionRadius d*h) (r i):=((hP.2 i hi).2 p.1 hp1).1
      exact H1.trans (projectionPack_min A' _ _ W hW)
    obtain ⟨F,hF,hCard,hSep⟩:=local_projection_sum_pairs b (fun _=>0) (baseScale_pos L (i+1))
      A' B' (hBn.image _) (frame_gridCode_injOn b L (i+1) B hBg) W u T (by positivity) hBTube
    obtain ⟨G,hG,hGC,hMap⟩:=physical_sum_pair_pullback b A B F hF
    refine ⟨G,hG,?_,?_⟩
    · rw [hGC]
      refine le_trans ?_ hCard
      have hBCard:B'.card=S i:=by unfold B';rw [Finset.card_image_of_injective _ (framePoint_injective b),hB]
      rw [hBCard]
      unfold c
      apply div_le_div_of_nonneg_right _ hC.le
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hPack) (Nat.cast_nonneg _)
    · intro x hx y hy hne
      exact hSep _ (hMap x hx) _ (hMap y hy) (fun H=>hne (framePair_injective b H))
  have hProd:=separated_sum_tree b P H (cubeUniform_nonempty hP.1.1) (cubeUniform_nonempty hH.1)
    hPg hHg c (fun i hi=>by unfold c;positivity) hLocal
  have hcp:∀i∈Finset.range n,0<c i:=by
    intro i hi
    have hS:0<(S i:ℝ):=by exact_mod_cast (hH.2 i (Finset.mem_range.mp hi)).2.1
    unfold c
    positivity
  have hLog:=Real.log_le_log (Finset.prod_pos hcp) hProd
  rw [Real.log_prod _ _ (fun i hi=>(hcp i hi).ne')] at hLog
  have hSum:∑i∈Finset.range n,Real.log (c i)=
      Real.log 2*(∑i∈Finset.range n,(m i:ℝ))+(∑i∈Finset.range n,Real.log (S i))-(n:ℝ)*Real.log (sumPackConstant d):=by
    have he:∀i∈Finset.range n,Real.log (c i)=(m i:ℝ)*Real.log 2+Real.log (S i)-Real.log (sumPackConstant d):=by
      intro i hi
      have hS:0<(S i:ℝ):=by exact_mod_cast (hH.2 i (Finset.mem_range.mp hi)).2.1
      unfold c
      rw [Real.log_div (by positivity) hC.ne',Real.log_mul (by positivity) hS.ne']
      push_cast
      rw [Real.log_pow]
    rw [Finset.sum_congr rfl he,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_mul,
      Finset.sum_const,nsmul_eq_mul,Finset.card_range,mul_comm _ (Real.log 2)]
  rw [hSum,←rankTree_log_card b hHg hHHalf hH] at hLog
  linarith

/-- A full-rank scale with a deficient A branch costs a positive
explicit log-sum increment. This true count controls the scales
where the final B needs to collapse. -/
theorem max_branch_bad_count {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    (P H:Finset (Param d))(hPg:GridPoints (baseScale L n) P)(hHg:GridPoints (baseScale L n) H)
    (hPHalf:∀x∈P,∀i,0≤x i∧x i<1)
    (r R S:ℕ→ℕ)(hP:branchData L n P R)(hH:rankTreeData b L n H r S)
    (ζ η:ℝ)(hη:η<ζ*d)(hL:0<L)
    (hHigh:∀i<n,((r i:ℝ)-η)*blockLog L≤Real.log (S i)):
    (((Finset.range n).filter (fun i=>r i=d ∧ Real.log (R i)<(1-ζ)*(d:ℝ)*blockLog L)).card:ℝ)*
        (ζ*d-η)*blockLog L≤Real.log (P+H).card-Real.log P.card+(n:ℝ)*Real.log (sumPackConstant d):=by
  let A:=(Finset.range n).filter (fun i=>r i=d ∧ Real.log (R i)<(1-ζ)*(d:ℝ)*blockLog L)
  let G:=fun i=>Real.log (max (R i) (S i):ℕ)-Real.log (R i)
  have hG:∀i<n,0≤G i:=by
    intro i hi
    apply sub_nonneg.mpr
    exact Real.log_le_log (by exact_mod_cast (hP.2 i hi).1) (by exact_mod_cast le_max_left (R i) (S i))
  have hBad:∀i∈A,(ζ*d-η)*blockLog L≤G i:=by
    intro i hi
    obtain ⟨hi',he,hR⟩:=Finset.mem_filter.mp hi
    have hHigh':=hHigh i (Finset.mem_range.mp hi')
    rw [he] at hHigh'
    have H:Real.log (S i)≤Real.log (max (R i) (S i):ℕ):=Real.log_le_log
      (by exact_mod_cast (hH.2 i (Finset.mem_range.mp hi')).2.1) (by exact_mod_cast le_max_right (R i) (S i))
    unfold G
    push_cast at hHigh'
    nlinarith
  have hLBound:(A.card:ℝ)*(ζ*d-η)*blockLog L≤∑i∈A,G i:=by
    calc
      _=∑i∈A,(ζ*d-η)*blockLog L:=by simp;ring
      _≤_:=Finset.sum_le_sum hBad
  refine hLBound.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i hi _=>hG i (Finset.mem_range.mp hi))).trans ?_)
  have H:=actual_max_branch_sum b P H hPg hHg R S hP (rankTree_branchData b hH)
  unfold G
  rw [Finset.sum_sub_distrib,←branchData_log_card hPg hPHalf hP]
  linarith

end
end R339.CSWZ
