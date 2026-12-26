import R339.CSWZRankTreeEntropyInput
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

def rankExtractLoss (d L:ℕ):ℕ:=2*(L*d+1)*(d+1)

/-- Actual labelled rank-uniform extraction of a finite dyadic
unit-cube set, with the source logarithmic per-level loss. -/
theorem rank_tree_extract {d L:ℕ}(hd:Module.finrank ℝ E=d)(b:OrthonormalBasis (Fin d) ℝ E)(n:ℕ)
    (P:Finset (Param d))(hP:P.Nonempty)(hPg:GridPoints (baseScale L n) P)(hHalf:∀x∈P,∀i,0≤x i∧x i<1):
    ∃Q⊆P,∃r R:ℕ→ℕ,rankTreeData b L n Q r R∧
      P.card≤(rankExtractLoss d L)^n*Q.card:=by
  let W:Finset (TreeWords (CubeAlphabet L d) n):=Finset.univ.filter fun w=>cubePoint n w∈P
  have hW:W.image (cubePoint n)=P:=by
    ext x
    constructor
    · intro hx
      obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp hw).2
    · intro hx
      obtain ⟨w,hw⟩:=cubePoint_surj n x (hPg x hx) (hHalf x hx)
      exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw ▸ hx⟩,hw⟩
  have hWn:W.Nonempty:=by apply Finset.Nonempty.of_image (f:=cubePoint n);rwa [hW]
  have hWcard:W.card=P.card:=by rw [←hW,Finset.card_image_of_injective _ (cubePoint_inj n)]
  obtain ⟨V,hV,hVunif,hVcard⟩:=label_uniform_tree_extract (digitRankLabel hd b L) n W hWn
  let Q:=V.image (cubePoint n)
  obtain ⟨r,R,hRank⟩:=rankTree_of_labelUniform hd b V hVunif
  refine ⟨Q,?_ ,r,R,hRank,?_⟩
  · rw [←hW]
    exact Finset.image_subset_image hV
  · have hAlphabet:Fintype.card (CubeAlphabet L d)=(2:ℕ)^(L*d):=by simp [CubeAlphabet,Fintype.card_fun,←pow_mul]
    have hConst:Nat.log 2 (Fintype.card (CubeAlphabet L d))=L*d:=by rw [hAlphabet,Nat.log_pow (by norm_num)]
    rw [hWcard,hConst,Fintype.card_fin] at hVcard
    change P.card≤(rankExtractLoss d L)^n*(V.image (cubePoint n)).card
    rwa [Finset.card_image_of_injective _ (cubePoint_inj n)]

lemma rankTree_card_product {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    {P:Finset (Param d)}{r R:ℕ→ℕ}(hPg:GridPoints (baseScale L n) P)
    (hHalf:∀x∈P,∀i,0≤x i∧x i<1)(h:rankTreeData b L n P r R):
    P.card=∏i∈Finset.range n,R i:=by
  have H:∀j≤n,(cubeParent L j P).card=∏i∈Finset.range j,R i:=by
    intro j hj
    induction j with
    |zero=>rw [cubeParent_zero_card (cubeUniform_nonempty h.1) hHalf];simp
    |succ j ih=>rw [cube_rankTree_step_card b h (by omega:j<n),ih (by omega:j≤n),Finset.prod_range_succ]
  rw [←cubeParent_id hPg]
  exact H n le_rfl

lemma rankTree_log_card {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    {P:Finset (Param d)}{r R:ℕ→ℕ}(hPg:GridPoints (baseScale L n) P)
    (hHalf:∀x∈P,∀i,0≤x i∧x i<1)(h:rankTreeData b L n P r R):
    Real.log P.card=∑i∈Finset.range n,Real.log (R i):=by
  rw [rankTree_card_product b hPg hHalf h,Nat.cast_prod,Real.log_prod]
  intro i hi
  exact_mod_cast (h.2 i (Finset.mem_range.mp hi)).2.1.ne'

lemma framePoint_zero {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E):framePoint b 0=0:=by
  unfold framePoint
  exact map_zero _

def frameAddHom {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E):Param d→+E where
  toFun:=framePoint b
  map_zero':=framePoint_zero b
  map_add':=framePoint_add b

lemma framePoint_sumset_card {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(P Q:Finset (Param d)):
    ((P.image (framePoint b))+(Q.image (framePoint b))).card=(P+Q).card:=by
  have H: (P+Q).image (framePoint b)=P.image (framePoint b)+Q.image (framePoint b):=
    Finset.image_add (frameAddHom b)
  rw [←H,Finset.card_image_of_injective _ (framePoint_injective b)]

lemma nsmul_finset_mono {A:Type*}[AddCommMonoid A]{P Q:Finset A}(h:P⊆Q)(k:ℕ):k • P⊆k • Q:=by
  classical
  induction k with
  |zero=>rfl
  |succ k ih=>rw [succ_nsmul,succ_nsmul];exact Finset.add_subset_add ih h


end
end R339.CSWZ
