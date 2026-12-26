import R339.CSWZMaxBranchSum
import R339.CSWZProjectionTransport
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 5000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

def projectionRadius (d:ℕ):ℝ:=2*((2*d+1:ℕ):ℝ)+4*d

def digitPack {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L r:ℕ)(S:Finset (CubeAlphabet L d)):ℕ:=
  projectionPack (S.image (digitPoint b L)) (projectionRadius d*dyScale L) r

lemma digitPack_le {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L r:ℕ)(S:Finset (CubeAlphabet L d)):
    digitPack b L r S≤(2^L)^d:=by
  unfold digitPack
  refine (projectionPack_le _ _ _).trans (Finset.card_image_le.trans ?_)
  simpa [CubeAlphabet,Fintype.card_fun] using Finset.card_le_univ S
lemma digitPack_pos {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L r:ℕ)(S:Finset (CubeAlphabet L d))(hS:S.Nonempty):
    0<digitPack b L r S:=projectionPack_pos _ (hS.image _) _ _

def digitPackLabel {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)(r:ℕ→ℕ)(i:ℕ)(S:Finset (CubeAlphabet L d)):Fin (L*d+1):=
  ⟨Nat.log 2 (digitPack b L (r i) S),by
    have H:Nat.log 2 (digitPack b L (r i) S)≤L*d:=by
      have hEq:Nat.log 2 ((2:ℕ)^(L*d))=L*d:=by rw [Nat.log_pow (by norm_num)]
      rw [←hEq]
      apply Nat.log_monotone
      rw [pow_mul]
      exact digitPack_le b L _ S
    omega⟩

lemma digitPackLabel_lower {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)(r:ℕ→ℕ)(i:ℕ)
    (S:Finset (CubeAlphabet L d))(hS:S.Nonempty):
    2^(digitPackLabel b L r i S).val≤digitPack b L (r i) S:=
  Nat.pow_log_le_self 2 (digitPack_pos b L _ S hS).ne'
lemma digitPackLabel_upper {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L:ℕ)(r:ℕ→ℕ)(i:ℕ)
    (S:Finset (CubeAlphabet L d)):
    digitPack b L (r i) S<2^((digitPackLabel b L r i S).val+1):=
  Nat.lt_pow_succ_log_self (by norm_num) _

lemma frame_child_digit_image {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    (P:Finset (TreeWords (CubeAlphabet L d) (n+1)))(v:TreeWords (CubeAlphabet L d) n):
    (cubeChildren L n (P.image (cubePoint (n+1))) (cubePoint n v)).image (framePoint b)=
    (((wordFiber P v).image (fun w=>w (Fin.last n))).image (digitPoint b L)).image
      (affineScalePoint (baseScale L n) (framePoint b (cubePoint n v))):=by
  rw [cubeChildren_image_eq,Finset.image_image,Finset.image_image,Finset.image_image]
  apply Finset.image_congr
  intro w hw
  simp only [Function.comp_def,affineScalePoint]
  rw [framePoint_cube_succ,(Finset.mem_filter.mp hw).2]

lemma frame_child_digitPack {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    (P:Finset (TreeWords (CubeAlphabet L d) (n+1)))(v:TreeWords (CubeAlphabet L d) n)(r:ℕ):
    projectionPack ((cubeChildren L n (P.image (cubePoint (n+1))) (cubePoint n v)).image (framePoint b))
      (projectionRadius d*baseScale L (n+1)) r=
      digitPack b L r ((wordFiber P v).image (fun w=>w (Fin.last n))):=by
  rw [frame_child_digit_image]
  have hScale:baseScale L (n+1)=baseScale L n*dyScale L:=by unfold baseScale;rw [Nat.mul_succ,dyScale_mul]
  rw [hScale,show projectionRadius d*(baseScale L n*dyScale L)=baseScale L n*(projectionRadius d*dyScale L) by ring,
    projectionPack_affine _ _ _ (baseScale_pos L n)]
  rfl

def packTreeData {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L n:ℕ)(P:Finset (Param d))(r m R:ℕ→ℕ):Prop:=
  branchData L n P R∧∀i<n,m i≤L*d∧∀u∈cubeParent L i P,
    let K:=projectionPack ((cubeChildren L i (cubeParent L (i+1) P) u).image (framePoint b))
      (projectionRadius d*baseScale L (i+1)) (r i)
    2^(m i)≤K∧K<2^(m i+1)

theorem packTree_of_labelUniform {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(r:ℕ→ℕ)
    (P:Finset (TreeWords (CubeAlphabet L d) n))(h:LabelUniformTree (digitPackLabel b L r) n P):
    ∃m R:ℕ→ℕ,packTreeData b L n (P.image (cubePoint n)) r m R:=by
  have hU:=cubeUniform_of_uniformTree (labelUniformTree_uniform _ h)
  have hPg:GridPoints (baseScale L n) (P.image (cubePoint n)):=by
    intro x hx;obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx;exact cubePoint_grid _ w
  have hHalf:∀x∈P.image (cubePoint n),∀i,0≤x i∧x i<1:=by
    intro x hx;obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx;exact cubePoint_half _ w
  obtain ⟨R,hR⟩:=branchData_exists hPg hHalf hU
  have H:∃m:ℕ→ℕ,∀i<n,m i≤L*d∧∀u∈cubeParent L i (P.image (cubePoint n)),
    let K:=projectionPack ((cubeChildren L i (cubeParent L (i+1) (P.image (cubePoint n))) u).image (framePoint b))
      (projectionRadius d*baseScale L (i+1)) (r i)
    2^(m i)≤K∧K<2^(m i+1):=by
    clear R hR hU hPg hHalf
    induction n with
    |zero=>exact ⟨fun _=>0,by simp⟩
    |succ n ih=>
      obtain ⟨R0,hR0,z,hPar,hFib,hLab⟩:=h
      obtain ⟨m,hm⟩:=ih (parentWords P) hPar
      let m':ℕ→ℕ:=fun i=>if i=n then z.val else m i
      refine ⟨m',?_⟩
      intro i hi
      by_cases he:i=n
      · subst i
        simp only [m',↓reduceIte]
        refine ⟨Nat.le_of_lt_succ z.isLt,?_⟩
        intro u hu
        rw [cubeParent_image_eq] at hu
        obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hu
        have hg:GridPoints (baseScale L (n+1)) (P.image (cubePoint (n+1))):=by
          intro x hx;obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx;exact cubePoint_grid _ w
        rw [cubeParent_id hg,frame_child_digitPack]
        let D:=(wordFiber P v).image (fun w=>w (Fin.last n))
        have hD:D.Nonempty:=(wordFiber_nonempty hv).image _
        have heq:(digitPackLabel b L r n D).val=z.val:=congrArg Fin.val (hLab v hv)
        exact ⟨by rw [←heq];exact digitPackLabel_lower b L r n D hD,by rw [←heq];exact digitPackLabel_upper b L r n D⟩
      · have hi':i<n:=by omega
        simp only [m',if_neg he]
        have H:=hm i hi'
        rw [←cubeParent_image_eq P,cubeParent_nested hi'.le] at H
        refine ⟨H.1,?_⟩
        intro u hu
        have H':=H.2 u hu
        rwa [cubeParent_nested (by omega:i+1≤n)] at H'
  obtain ⟨m,hm⟩:=H
  exact ⟨m,R,hR,hm⟩

theorem pack_tree_extract {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(r:ℕ→ℕ)(P:Finset (Param d))
    (hP:P.Nonempty)(hPg:GridPoints (baseScale L n) P)(hHalf:∀x∈P,∀i,0≤x i∧x i<1):
    ∃Q⊆P,∃m R:ℕ→ℕ,packTreeData b L n Q r m R∧P.card≤(2*(L*d+1)^2)^n*Q.card:=by
  let W:Finset (TreeWords (CubeAlphabet L d) n):=Finset.univ.filter fun w=>cubePoint n w∈P
  have hW:W.image (cubePoint n)=P:=by
    ext x
    constructor
    · intro hx;obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx;exact (Finset.mem_filter.mp hw).2
    · intro hx
      obtain ⟨w,hw⟩:=cubePoint_surj n x (hPg x hx) (hHalf x hx)
      exact Finset.mem_image.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hw ▸ hx⟩,hw⟩
  have hWn:W.Nonempty:=by apply Finset.Nonempty.of_image (f:=cubePoint n);rwa [hW]
  have hWcard:W.card=P.card:=by rw [←hW,Finset.card_image_of_injective _ (cubePoint_inj n)]
  obtain ⟨V,hV,hLabel,hLoss⟩:=label_uniform_tree_extract (digitPackLabel b L r) n W hWn
  obtain ⟨m,R,hD⟩:=packTree_of_labelUniform b r V hLabel
  refine ⟨V.image (cubePoint n),?_,m,R,hD,?_⟩
  · rw [←hW]
    exact Finset.image_subset_image hV
  · have hAlphabet:Fintype.card (CubeAlphabet L d)=(2:ℕ)^(L*d):=by simp [CubeAlphabet,Fintype.card_fun,←pow_mul]
    have hConst:Nat.log 2 (Fintype.card (CubeAlphabet L d))=L*d:=by rw [hAlphabet,Nat.log_pow (by norm_num)]
    rw [hWcard,hConst,Fintype.card_fin] at hLoss
    rw [Finset.card_image_of_injective _ (cubePoint_inj n)]
    simpa [pow_two,mul_assoc] using hLoss

end
end R339.CSWZ
