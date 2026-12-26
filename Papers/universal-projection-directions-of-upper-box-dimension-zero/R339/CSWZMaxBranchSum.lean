import R339.CSWZLocalSumPacking
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

def branchData {d:ℕ}(L n:ℕ)(P:Finset (Param d))(R:ℕ→ℕ):Prop:=
  CubeUniform L n P∧∀i<n,0<R i∧R i≤(2^L)^d∧
    ∀u∈cubeParent L i P,(cubeChildren L i (cubeParent L (i+1) P) u).card=R i

lemma rankTree_branchData {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E){P:Finset (Param d)}{r R:ℕ→ℕ}
    (h:rankTreeData b L n P r R):branchData L n P R:=
  ⟨h.1,fun i hi=>⟨(h.2 i hi).2.1,(h.2 i hi).2.2.1,fun u hu=>((h.2 i hi).2.2.2.2 u hu).1⟩⟩

lemma branchData_exists {d L n:ℕ}{P:Finset (Param d)}(hPg:GridPoints (baseScale L n) P)
    (hHalf:∀x∈P,∀i,0≤x i∧x i<1)(h:CubeUniform L n P):
    ∃R:ℕ→ℕ,branchData L n P R:=by
  have H:∀i:ℕ,∃R:ℕ,i<n→0<R∧R≤(2^L)^d∧∀u∈cubeParent L i P,
      (cubeChildren L i (cubeParent L (i+1) P) u).card=R:=by
    intro i
    by_cases hi:i<n
    · obtain ⟨R,hR,H⟩:=(cubeUniform_levels hPg h).2 i hi
      obtain ⟨u,hu⟩:=(cubeUniform_nonempty h).image (snap (baseScale L i))
      have HC:=cubeChildren_count_bound (cubeParent_grid L (i+1) P) (cubeParent_half hHalf) u
        (by rwa [cubeParent_nested (Nat.le_succ i)])
      rw [H u hu] at HC
      exact ⟨R,fun _=>⟨hR,HC,H⟩⟩
    · exact ⟨1,fun H=>(hi H).elim⟩
  choose R hR using H
  exact ⟨R,h,fun i hi=>hR i hi⟩

lemma branchData_step_card {d L n:ℕ}{P:Finset (Param d)}{R:ℕ→ℕ}
    (h:branchData L n P R){i:ℕ}(hi:i<n):
    (cubeParent L (i+1) P).card=(cubeParent L i P).card*R i:=by
  rw [cubeChildren_card_sum L i,cubeParent_nested (Nat.le_succ i)]
  rw [Finset.sum_congr rfl (fun u hu=>(h.2 i hi).2.2 u hu)]
  simp

lemma branchData_log_card {d L n:ℕ}{P:Finset (Param d)}{R:ℕ→ℕ}(hPg:GridPoints (baseScale L n) P)
    (hHalf:∀x∈P,∀i,0≤x i∧x i<1)(h:branchData L n P R):
    Real.log P.card=∑i∈Finset.range n,Real.log (R i):=by
  have H:∀j≤n,(cubeParent L j P).card=∏i∈Finset.range j,R i:=by
    intro j hj
    induction j with
    |zero=>rw [cubeParent_zero_card (cubeUniform_nonempty h.1) hHalf];simp
    |succ j ih=>rw [branchData_step_card h (by omega:j<n),ih (by omega:j≤n),Finset.prod_range_succ]
  rw [←cubeParent_id hPg,H n le_rfl,Nat.cast_prod,Real.log_prod]
  intro i hi
  exact_mod_cast (h.2 i (Finset.mem_range.mp hi)).1.ne'

lemma frame_gridCode_injOn {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L i:ℕ)(P:Finset (Param d))
    (hPg:GridPoints (baseScale L i) P):
    Set.InjOn (orthGridCode b (fun _=>0) (baseScale L i)) (P.image (framePoint b):Set E):=by
  intro x hx y hy he
  obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hy
  change rankCode b L i (framePoint b p)=rankCode b L i (framePoint b q) at he
  rw [rankCode_framePoint,rankCode_framePoint] at he
  congr 1
  calc
    p=snap (baseScale L i) p:=(snap_id_grid (baseScale_pos L i) p (hPg p hp)).symm
    _=snap (baseScale L i) q:=congrArg (gridCenter (baseScale L i)) he
    _=q:=snap_id_grid (baseScale_pos L i) q (hPg q hq)

lemma framePair_injective {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E):
    Function.Injective (fun p:Param d×Param d=>(framePoint b p.1,framePoint b p.2)):=by
  intro p q he
  exact Prod.ext (framePoint_injective b (congrArg Prod.fst he)) (framePoint_injective b (congrArg Prod.snd he))

lemma framePair_product {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(P Q:Finset (Param d)):
    (P×ˢQ).image (fun p=>(framePoint b p.1,framePoint b p.2))=
      P.image (framePoint b)×ˢQ.image (framePoint b):=by
  ext x
  constructor
  · intro hx
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_product.mp hp).1,Finset.mem_image_of_mem _ (Finset.mem_product.mp hp).2⟩
  · intro hx
    obtain ⟨h1,h2⟩:=Finset.mem_product.mp hx
    obtain ⟨p,hp,he1⟩:=Finset.mem_image.mp h1
    obtain ⟨q,hq,he2⟩:=Finset.mem_image.mp h2
    exact Finset.mem_image.mpr ⟨(p,q),Finset.mem_product.mpr ⟨hp,hq⟩,Prod.ext he1 he2⟩

theorem physical_sum_pair_pullback {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(P Q:Finset (Param d))
    (F:Finset (E×E))(hF:F⊆P.image (framePoint b)×ˢQ.image (framePoint b)):
    ∃G⊆P×ˢQ,G.card=F.card∧
      ∀p∈G,(framePoint b p.1,framePoint b p.2)∈F:=by
  let f:=fun p:Param d×Param d=>(framePoint b p.1,framePoint b p.2)
  let G:=(P×ˢQ).filter fun p=>f p∈F
  have hImage:G.image f=F:=by
    ext x
    constructor
    · intro hx
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hp).2
    · intro hx
      have hx':x∈(P×ˢQ).image f:=by rw [framePair_product b P Q];exact hF hx
      obtain ⟨p,hp,he⟩:=Finset.mem_image.mp hx'
      exact Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,he.symm ▸ hx⟩,he⟩
  exact ⟨G,Finset.filter_subset _ _,by rw [←hImage,Finset.card_image_of_injective _ (framePair_injective b)],fun p hp=>(Finset.mem_filter.mp hp).2⟩

/-- A uniform pair of actual trees gives the sumset lower bound
with the maximum branch at every scale. This specialized
full-rank comparison is enough for the A side of CSWZ I Thm3.4. -/
theorem actual_max_branch_sum {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    (P Q:Finset (Param d))(hPg:GridPoints (baseScale L n) P)(hQg:GridPoints (baseScale L n) Q)
    (R S:ℕ→ℕ)(hP:branchData L n P R)(hQ:branchData L n Q S):
    (∑i∈Finset.range n,Real.log (max (R i) (S i):ℕ))≤Real.log (P+Q).card+(n:ℝ)*Real.log (sumPackConstant d):=by
  let c:=fun i:ℕ=>((max (R i) (S i):ℕ):ℝ)/(sumPackConstant d:ℝ)
  have hC:0<(sumPackConstant d:ℝ):=by unfold sumPackConstant;positivity
  have H:=separated_sum_tree b P Q (cubeUniform_nonempty hP.1) (cubeUniform_nonempty hQ.1) hPg hQg c
    (fun i hi=>div_nonneg (Nat.cast_nonneg _) hC.le)
  have hLocal:∀i<n,∀p∈sumPairLevels L i P Q,
      ∃F⊆sumPairChildren L i P Q p,c i≤F.card∧
        ∀x∈F,∀y∈F,x≠y→(4*(d:ℝ))*baseScale L (i+1)<‖sumPairPoint b x-sumPairPoint b y‖:=by
    intro i hi p hp
    obtain ⟨hp1,hp2⟩:=Finset.mem_product.mp hp
    let A:=cubeChildren L i (cubeParent L (i+1) P) p.1
    let B:=cubeChildren L i (cubeParent L (i+1) Q) p.2
    have hA:A.card=R i:=(hP.2 i hi).2.2 p.1 hp1
    have hB:B.card=S i:=(hQ.2 i hi).2.2 p.2 hp2
    have hAn:A.Nonempty:=Finset.card_pos.mp (hA.symm ▸ (hP.2 i hi).1)
    have hBn:B.Nonempty:=Finset.card_pos.mp (hB.symm ▸ (hQ.2 i hi).1)
    have hAg:GridPoints (baseScale L (i+1)) A:=gridPoint_subset (cubeParent_grid L (i+1) P) (Finset.filter_subset _ _)
    have hBg:GridPoints (baseScale L (i+1)) B:=gridPoint_subset (cubeParent_grid L (i+1) Q) (Finset.filter_subset _ _)
    obtain ⟨F,hF,hCard,hSep⟩:=local_max_sum_pairs b (fun _=>0) (baseScale_pos L (i+1))
      (A.image (framePoint b)) (B.image (framePoint b)) (hAn.image _) (hBn.image _)
      (frame_gridCode_injOn b L (i+1) A hAg) (frame_gridCode_injOn b L (i+1) B hBg)
    obtain ⟨G,hG,hGC,hMap⟩:=physical_sum_pair_pullback b A B F hF
    refine ⟨G,hG,?_,?_⟩
    · rw [hGC]
      rw [Finset.card_image_of_injective _ (framePoint_injective b),Finset.card_image_of_injective _ (framePoint_injective b),hA,hB] at hCard
      exact hCard
    · intro x hx y hy hne
      exact hSep _ (hMap x hx) _ (hMap y hy) (fun H=>hne (framePair_injective b H))
  have hProd:=H hLocal
  have hc:∀i∈Finset.range n,0<c i:=by
    intro i hi
    apply div_pos _ hC
    exact_mod_cast (lt_of_lt_of_le (hP.2 i (Finset.mem_range.mp hi)).1 (le_max_left _ _))
  have hPos:0<∏i∈Finset.range n,c i:=Finset.prod_pos hc
  have hLog:=Real.log_le_log hPos hProd
  rw [Real.log_prod _ _ (fun i hi=>(hc i hi).ne')] at hLog
  have he: ∑i∈Finset.range n,Real.log (c i)=
      (∑i∈Finset.range n,Real.log (max (R i) (S i):ℕ))-(n:ℝ)*Real.log (sumPackConstant d):=by
    have H':∀i∈Finset.range n,Real.log (c i)=Real.log (max (R i) (S i):ℕ)-Real.log (sumPackConstant d):=by
      intro i hi
      unfold c
      rw [Real.log_div (by exact_mod_cast (lt_of_lt_of_le (hP.2 i (Finset.mem_range.mp hi)).1 (le_max_left _ _)).ne') hC.ne']
    rw [Finset.sum_congr rfl H',Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_range]
  rw [he] at hLog
  linarith

end
end R339.CSWZ
