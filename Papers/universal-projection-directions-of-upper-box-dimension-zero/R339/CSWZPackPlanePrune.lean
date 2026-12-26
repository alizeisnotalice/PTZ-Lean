import R339.CSWZExactHyperplanePruning
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 6000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma framePoint_preimage_subset {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(P:Finset (Param d))(F:Finset E)
    (hF:F⊆P.image (framePoint b)):
    ∃Q⊆P,Q.card=F.card∧Q.image (framePoint b)=F:=by
  let Q:=P.filter (fun x=>framePoint b x∈F)
  have he:Q.image (framePoint b)=F:=by
    ext x
    constructor
    · intro hx;obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx;exact (Finset.mem_filter.mp hy).2
    · intro hx
      obtain ⟨y,hy,he⟩:=Finset.mem_image.mp (hF hx)
      exact Finset.mem_image.mpr ⟨y,Finset.mem_filter.mpr ⟨hy,he.symm ▸ hx⟩,he⟩
  exact ⟨Q,Finset.filter_subset _ _,by rw [←he,Finset.card_image_of_injective _ (framePoint_injective b)],he⟩

def packPlaneLoss (d m:ℕ):ℕ:=2^(m+1)*planeShiftConstant d (8*d+2)
lemma packPlaneLoss_pos (d m:ℕ):0<packPlaneLoss d m:=by unfold packPlaneLoss planeShiftConstant;positivity

/-- Recover actual hyperplane-intersecting children from a
transverse pack label with a single dimension-only finite loss. -/
theorem pack_label_exact_plane {d:ℕ}(hd:Module.finrank ℝ E=d)(b:OrthonormalBasis (Fin d) ℝ E)
    {h:ℝ}(hh:0<h)(P:Finset (Param d))(hP:P.Nonempty)(r m:ℕ)(hr:r<d)
    (hPack:projectionPack (P.image (framePoint b)) (projectionRadius d*h) r<2^(m+1)):
    ∃Q⊆P,Q.Nonempty∧P.card≤packPlaneLoss d m*Q.card∧planeHitChildren b h Q:=by
  let P':=P.image (framePoint b)
  have hRad:0≤projectionRadius d*h:=by unfold projectionRadius;positivity
  obtain ⟨W,hW,c,F,hF,hFn,hFC,hTube⟩:=projectionPack_heavy_tube P' (hP.image _) hRad r
  obtain ⟨U,hU,hUC,hUE⟩:=framePoint_preimage_subset b P F hF
  have hUn:U.Nonempty:=Finset.card_pos.mp (hUC.symm ▸ hFn.card_pos)
  have hUT:∀x∈U,∃z:W,‖framePoint b x-(c+(z:E))‖≤((8*d+2:ℕ):ℝ)*h:=by
    intro x hx
    have H:framePoint b x∈F:=by rw [←hUE];exact Finset.mem_image_of_mem _ hx
    obtain ⟨z,hz⟩:=hTube _ H
    refine ⟨z,?_⟩
    unfold projectionRadius at hz
    push_cast at hz ⊢
    linarith
  obtain ⟨Q,hQ,hQn,hQC,hPlane⟩:=tube_to_exact_plane hd b hh U hUn W (hW.trans_lt hr) c (8*d+2) hUT
  have hPCard:P'.card=P.card:=Finset.card_image_of_injective _ (framePoint_injective b)
  rw [hPCard,←hUC] at hFC
  refine ⟨Q,hQ.trans hU,hQn,?_,hPlane⟩
  unfold packPlaneLoss
  exact (hFC.trans (Nat.mul_le_mul hPack.le hQC)).trans_eq (by ring)

lemma planeHit_singleton {d:ℕ}(hd:Module.finrank ℝ E=d)(hd0:0<d)(b:OrthonormalBasis (Fin d) ℝ E)
    {h:ℝ}(hh:0<h)(x:Param d):planeHitChildren b h {x}:=by
  obtain ⟨e,he,_⟩:=unit_normal_of_proper hd (⊥:Submodule ℝ E) (by simpa using hd0)
  refine ⟨e,he,inner ℝ e (framePoint b x),?_⟩
  intro y hy
  have H:y=x:=Finset.mem_singleton.mp hy
  subst y
  exact ⟨x,fun i=>⟨le_rfl,by linarith⟩,rfl⟩

def packPrunedBranch (d:ℕ)(A:Finset ℕ)(m R:ℕ→ℕ):ℕ→ℕ:=
  fun i=>if i∈A then 1 else ⌈(R i:ℝ)/(packPlaneLoss d (m i):ℝ)⌉₊

/-- Prune a packing-label uniform B tree. At scales in A
collapse to one actual child; when r<d retain actual
hyperplane-intersecting children. All costs are explicit:
sum of projection labels, one dimension constant per level,
and at most d*L log2 for each collapsed level. -/
theorem actual_pack_plane_prune {d L n:ℕ}(hd:Module.finrank ℝ E=d)(hd0:0<d)(b:OrthonormalBasis (Fin d) ℝ E)
    (P:Finset (Param d))(hPg:GridPoints (baseScale L n) P)(hHalf:∀x∈P,∀i,0≤x i∧x i<1)
    (r m R:ℕ→ℕ)(hP:packTreeData b L n P r m R)(A:Finset ℕ)(hA:A⊆Finset.range n):
    ∃Q⊆P,Q.Nonempty∧
      Real.log P.card-Real.log Q.card≤
        Real.log 2*(∑i∈Finset.range n,(m i:ℝ))+
        (n:ℝ)*(Real.log 2+Real.log (planeShiftConstant d (8*d+2)))+
        (A.card:ℝ)*(d:ℝ)*blockLog L∧
      ∀i<n,(i∈A∨r i<d)→∀u∈cubeParent L i Q,
        planeHitChildren b (baseScale L (i+1)) (cubeChildren L i (cubeParent L (i+1) Q) u):=by
  let R':=packPrunedBranch d A m R
  let Good:=fun (i:ℕ) (u:Param d) (F:Finset (Param d))=>(i∈A∨r i<d)→planeHitChildren b (baseScale L (i+1)) F
  have hR:∀i<n,0<R' i∧R' i≤R i:=by
    intro i hi
    have hRR:0<R i:=(hP.1.2 i hi).1
    by_cases hAi:i∈A
    · simp [R',packPrunedBranch,hAi]
      exact Nat.succ_le_of_lt hRR
    · simp only [R',packPrunedBranch,if_neg hAi]
      have hK:0<(packPlaneLoss d (m i):ℝ):=by exact_mod_cast packPlaneLoss_pos d (m i)
      have hk:1≤(packPlaneLoss d (m i):ℝ):=by exact_mod_cast Nat.succ_le_of_lt (packPlaneLoss_pos d (m i))
      have hRpos:0<(R i:ℝ):=by exact_mod_cast hRR
      exact ⟨Nat.ceil_pos.mpr (div_pos hRpos hK),Nat.ceil_le.mpr (div_le_self hRpos.le hk)⟩
  have hChoose:∀i<n,∀u∈cubeParent L i P,∃F⊆cubeChildren L i (cubeParent L (i+1) P) u,
      R' i≤F.card∧Good i u F:=by
    intro i hi u hu
    let S:=cubeChildren L i (cubeParent L (i+1) P) u
    have hSCard:S.card=R i:=(hP.1.2 i hi).2.2 u hu
    have hSn:S.Nonempty:=Finset.card_pos.mp (hSCard.symm ▸ (hP.1.2 i hi).1)
    by_cases hAi:i∈A
    · obtain ⟨x,hx⟩:=hSn
      refine ⟨{x},Finset.singleton_subset_iff.mpr hx,by simp [R',packPrunedBranch,hAi],?_⟩
      intro _
      exact planeHit_singleton hd hd0 b (baseScale_pos L (i+1)) x
    · by_cases hr:r i<d
      · have hPack:=((hP.2 i hi).2 u hu).2
        obtain ⟨F,hF,hFn,hC,hPlane⟩:=pack_label_exact_plane hd b (baseScale_pos L (i+1)) S hSn (r i) (m i) hr hPack
        refine ⟨F,hF,?_,fun _=>hPlane⟩
        simp only [R',packPrunedBranch,if_neg hAi]
        apply Nat.ceil_le.mpr
        apply (div_le_iff₀ (by exact_mod_cast packPlaneLoss_pos d (m i))).mpr
        rw [←hSCard]
        exact_mod_cast (by simpa [mul_comm] using hC : S.card≤F.card*packPlaneLoss d (m i))
      · exact ⟨S,Finset.Subset.refl _,hSCard.symm ▸ (hR i hi).2,fun H=>(H.elim hAi hr).elim⟩
  obtain ⟨Q,hQ,hQD,hGood⟩:=uniform_branch_prune hPg hP.1 Good
    (fun i u U V hUV hG H=>planeHitChildren_mono b _ hUV (hG H)) hR hChoose
  have hQn:=cubeUniform_nonempty hQD.1
  have hQg:=gridPoint_subset hPg hQ
  have hQHalf:∀x∈Q,∀i,0≤x i∧x i<1:=fun x hx=>hHalf x (hQ hx)
  refine ⟨Q,hQ,hQn,?_,fun i hi hBad u hu=>hGood i hi u hu hBad⟩
  have hLogP:=branchData_log_card hPg hHalf hP.1
  have hLogQ:=branchData_log_card hQg hQHalf hQD
  have hCost:∀i<n,Real.log (R i)-Real.log (R' i)≤
      (if i∈A then (d:ℝ)*blockLog L else 0)+
      ((m i:ℝ)+1)*Real.log 2+Real.log (planeShiftConstant d (8*d+2)):=by
    intro i hi
    have hRpos:0<(R i:ℝ):=by exact_mod_cast (hP.1.2 i hi).1
    have hR'pos:0<(R' i:ℝ):=by exact_mod_cast (hR i hi).1
    have hC:0<(planeShiftConstant d (8*d+2):ℝ):=by unfold planeShiftConstant;positivity
    have hC1:1≤(planeShiftConstant d (8*d+2):ℝ):=by exact_mod_cast Nat.succ_le_of_lt (show 0<planeShiftConstant d (8*d+2) by unfold planeShiftConstant;positivity)
    have hClog:=Real.log_nonneg hC1
    have hExtra:0≤((m i:ℝ)+1)*Real.log 2:=by positivity
    by_cases hAi:i∈A
    · simp only [if_pos hAi,R',packPrunedBranch,Nat.cast_one,Real.log_one,sub_zero]
      have H:=Real.log_le_log hRpos (by exact_mod_cast (hP.1.2 i hi).2.1 : (R i:ℝ)≤(((2^L)^d:ℕ):ℝ))
      have he:Real.log (((2^L)^d:ℕ):ℝ)=(d:ℝ)*blockLog L:=by rw [Nat.cast_pow,Real.log_pow];rfl
      rw [he] at H
      linarith
    · have hKpos:0<(packPlaneLoss d (m i):ℝ):=by exact_mod_cast packPlaneLoss_pos d (m i)
      have H:(R i:ℝ)/(packPlaneLoss d (m i):ℝ)≤R' i:=by
        unfold R' packPrunedBranch
        rw [if_neg hAi]
        exact Nat.le_ceil _
      have HH:=Real.log_le_log (div_pos hRpos hKpos) H
      rw [Real.log_div hRpos.ne' hKpos.ne'] at HH
      have he:Real.log (packPlaneLoss d (m i))=((m i:ℝ)+1)*Real.log 2+Real.log (planeShiftConstant d (8*d+2)):=by
        unfold packPlaneLoss
        rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) hC.ne',Real.log_pow,Nat.cast_add,Nat.cast_one]
        norm_num
      rw [he] at HH
      rw [if_neg hAi]
      linarith
  have Hsum:=Finset.sum_le_sum (fun i hi=>hCost i (Finset.mem_range.mp hi))
  rw [Finset.sum_sub_distrib,←hLogP,←hLogQ,Finset.sum_add_distrib,Finset.sum_add_distrib,
    ←Finset.sum_mul,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,
    Finset.card_range] at Hsum
  have hI:(∑i∈Finset.range n,if i∈A then (d:ℝ)*blockLog L else 0)=(A.card:ℝ)*(d:ℝ)*blockLog L:=by
    rw [←Finset.sum_filter,show (Finset.range n).filter (fun i=>i∈A)=A from by ext i;simp only [Finset.mem_filter];exact ⟨And.right,fun hi=>⟨hA hi,hi⟩⟩,
      Finset.sum_const,nsmul_eq_mul]
    ring
  rw [hI] at Hsum
  linarith

end
end R339.CSWZ
