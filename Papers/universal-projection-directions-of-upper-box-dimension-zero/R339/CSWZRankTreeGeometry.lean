import R339.CSWZDigitRank
import R339.CSWZDescendantCounts
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 5000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma framePoint_cube_succ {d L:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(n:ℕ)
    (w:TreeWords (CubeAlphabet L d) (n+1)):
    framePoint b (cubePoint (n+1) w)=framePoint b (cubePoint n (Fin.init w))+
      baseScale L n • digitPoint b L (w (Fin.last n)):=by
  apply b.repr.injective
  ext i
  have H:baseScale L (n+1)=baseScale L n*dyScale L:=by unfold baseScale;rw [Nat.mul_succ,dyScale_mul]
  have H':(2:ℝ)^L*baseScale L (n+1)=baseScale L n:=baseScale_succ_mul L n
  simp only [←basisCoord_repr]
  rw [map_add,map_smul,smul_eq_mul,framePoint_coord,framePoint_coord,digitCoord]
  unfold cubePoint
  rw [cubeAddress]
  push_cast
  nlinarith

lemma norm_affine_scale {s:ℝ}(hs:0<s)(u x c:E)(z:E):
    ‖(u+s•x)-(u+s•c+s•z)‖=s*‖x-(c+z)‖:=by
  rw [show (u+s•x)-(u+s•c+s•z)=s•(x-(c+z)) by rw [smul_sub,smul_add];abel,norm_smul,Real.norm_of_nonneg hs.le]

lemma wordFiber_digits_card {L d n:ℕ}(P:Finset (TreeWords (CubeAlphabet L d) (n+1)))(v:TreeWords (CubeAlphabet L d) n):
    ((wordFiber P v).image (fun w=>w (Fin.last n))).card=(wordFiber P v).card:=by
  apply Finset.card_image_of_injOn
  intro w hw z hz h
  have he:Fin.init w=Fin.init z:=((Finset.mem_filter.mp hw).2).trans (Finset.mem_filter.mp hz).2.symm
  change w (Fin.last n)=z (Fin.last n) at h
  rw [←Fin.snoc_init_self w,←Fin.snoc_init_self z,he,h]

def rankChildGeometry {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L i:ℕ)(P:Finset (Param d))(u:Param d)(r:ℕ):Prop:=
  (∃W:Submodule ℝ E,Module.finrank ℝ W≤r∧∃c:E,
    ∀x∈cubeChildren L i (cubeParent L (i+1) P) u,∃z:W,
      ‖framePoint b x-(c+(z:E))‖≤((2*d+1:ℕ):ℝ)*baseScale L (i+1))∧
  (∀W:Submodule ℝ E,Module.finrank ℝ W<r→∀c:E,
    ∃x∈cubeChildren L i (cubeParent L (i+1) P) u,∀z:W,
      ((2*d+1:ℕ):ℝ)*baseScale L (i+1)<‖framePoint b x-(c+(z:E))‖)

def rankTreeData {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L n:ℕ)(P:Finset (Param d))(r R:ℕ→ℕ):Prop:=
  CubeUniform L n P∧∀i<n,r i≤d∧0<R i∧R i≤(2^L)^d∧R i≤digitRankConstant d*(2^L)^(r i)∧
    ∀u∈cubeParent L i P,(cubeChildren L i (cubeParent L (i+1) P) u).card=R i∧rankChildGeometry b L i P u (r i)

lemma rankChild_last {d L:ℕ}(hd:Module.finrank ℝ E=d)(b:OrthonormalBasis (Fin d) ℝ E)(n:ℕ)
    (P:Finset (TreeWords (CubeAlphabet L d) (n+1)))(v:TreeWords (CubeAlphabet L d) n):
    rankChildGeometry b L n (P.image (cubePoint (n+1))) (cubePoint n v)
      (digitRank hd b L ((wordFiber P v).image (fun w=>w (Fin.last n)))):=by
  let S:=(wordFiber P v).image (fun w=>w (Fin.last n))
  let s:=baseScale L n
  let r:=digitRank hd b L S
  have hs:0<s:=baseScale_pos L n
  have hScale:baseScale L (n+1)=s*dyScale L:=by unfold s baseScale;rw [Nat.mul_succ,dyScale_mul]
  have hPgrid:GridPoints (baseScale L (n+1)) (P.image (cubePoint (n+1))):=by
    intro x hx
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx
    exact cubePoint_grid _ w
  unfold rankChildGeometry
  rw [cubeParent_id hPgrid,cubeChildren_image_eq]
  change (∃W:Submodule ℝ E,Module.finrank ℝ W≤r∧_)∧_
  constructor
  · obtain ⟨W,hW,c,hTube⟩:=digitRank_tube hd b L S
    refine ⟨W,hW,framePoint b (cubePoint n v)+s•c,?_⟩
    intro x hx
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx
    have hDigit:w (Fin.last n)∈S:=Finset.mem_image_of_mem _ hw
    obtain ⟨z,hz⟩:=hTube (w (Fin.last n)) hDigit
    refine ⟨s•z,?_⟩
    have hV:Fin.init w=v:=(Finset.mem_filter.mp hw).2
    rw [framePoint_cube_succ,hV]
    change ‖(framePoint b (cubePoint n v)+s•digitPoint b L (w (Fin.last n)))-(framePoint b (cubePoint n v)+s•c+s•(z:E))‖≤_
    rw [norm_affine_scale hs,hScale,←mul_assoc]
    nlinarith [mul_le_mul_of_nonneg_left hz hs.le]
  · intro W hW c
    let u:=framePoint b (cubePoint n v)
    let c':=s⁻¹•(c-u)
    obtain ⟨x,hx,hFar⟩:=digitRank_far hd b L S W hW c'
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx
    refine ⟨cubePoint (n+1) w,Finset.mem_image_of_mem _ hw,?_⟩
    intro z
    have hV:Fin.init w=v:=(Finset.mem_filter.mp hw).2
    have hF:=hFar (s⁻¹•z)
    have he:u+s•c'=c:=by unfold c';rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul];abel
    have hz:s•((s⁻¹•z:W):E)=(z:E):=by change s•(s⁻¹•(z:E))=(z:E);rw [smul_smul,mul_inv_cancel₀ hs.ne',one_smul]
    rw [framePoint_cube_succ,hV]
    change _<‖(u+s•digitPoint b L (w (Fin.last n)))-(c+(z:E))‖
    rw [←he,←hz, norm_affine_scale hs,hScale]
    nlinarith [mul_lt_mul_of_pos_left hF hs]

/-- Actual rank geometry of every retained level of a labelled
uniform digit tree. Includes both genuine tube containment and
the strict witness outside all lower-dimensional affine planes. -/
theorem rankTree_of_labelUniform {d L n:ℕ}(hd:Module.finrank ℝ E=d)(b:OrthonormalBasis (Fin d) ℝ E)
    (P:Finset (TreeWords (CubeAlphabet L d) n))(h:LabelUniformTree (digitRankLabel hd b L) n P):
    ∃r R:ℕ→ℕ,rankTreeData b L n (P.image (cubePoint n)) r R:=by
  have hUniform:=cubeUniform_of_uniformTree (labelUniformTree_uniform _ h)
  induction n with
  |zero=>exact ⟨fun _=>0,fun _=>0,hUniform,by simp⟩
  |succ n ih=>
    obtain ⟨R0,hR0,z,hPar,hFib,hLab⟩:=h
    have hUP:=cubeUniform_of_uniformTree (labelUniformTree_uniform _ hPar)
    obtain ⟨r,R,hData⟩:=ih (parentWords P) hPar hUP
    let r':ℕ→ℕ:=fun i=>if i=n then z.val else r i
    let R':ℕ→ℕ:=fun i=>if i=n then R0 else R i
    refine ⟨r',R',hUniform,?_⟩
    intro i hi
    by_cases he:i=n
    · subst i
      simp only [r',R',↓reduceIte]
      have hPgrid:GridPoints (baseScale L (n+1)) (P.image (cubePoint (n+1))):=by
        intro x hx
        obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hx
        exact cubePoint_grid _ w
      have hB:∀v∈parentWords P,R0≤(2^L)^d∧R0≤digitRankConstant d*(2^L)^z.val:=by
        intro v hv
        have heq:digitRank hd b L ((wordFiber P v).image (fun w=>w (Fin.last n)))=z.val:=congrArg Fin.val (hLab v hv)
        have H:=digitRank_card_upper hd b L ((wordFiber P v).image (fun w=>w (Fin.last n)))
        rw [wordFiber_digits_card,hFib v hv,heq] at H
        have H':(wordFiber P v).card≤Fintype.card (CubeAlphabet L d):=wordFiber_card_le P v
        rw [hFib v hv] at H'
        have hA:Fintype.card (CubeAlphabet L d)=(2^L)^d:=by simp [CubeAlphabet,Fintype.card_fun]
        exact ⟨by rwa [hA] at H',H⟩
      obtain ⟨v,hv⟩:=uniformTree_nonempty (labelUniformTree_uniform _ hPar)
      refine ⟨Nat.le_of_lt_succ z.isLt,hR0,(hB v hv).1,(hB v hv).2,?_⟩
      intro u hu
      rw [cubeParent_image_eq] at hu
      obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hu
      refine ⟨?_,?_⟩
      · rw [cubeParent_id hPgrid,cubeChildren_image_eq,Finset.card_image_of_injective _ (cubePoint_inj _),hFib w hw]
      · have H:=rankChild_last hd b n P w
        have heq:digitRank hd b L ((wordFiber P w).image (fun w=>w (Fin.last n)))=z.val:=congrArg Fin.val (hLab w hw)
        rwa [heq] at H
    · have hi':i<n:=by omega
      simp only [r',R',if_neg he]
      obtain ⟨hr,Hp,hBound,hBound',H⟩:=hData.2 i hi'
      refine ⟨hr,Hp,hBound,hBound',?_⟩
      have hParEq:cubeParent L n (P.image (cubePoint (n+1)))=(parentWords P).image (cubePoint n):=cubeParent_image_eq P
      rw [←hParEq,cubeParent_nested hi'.le] at H
      intro u hu
      have H':=H u hu
      rw [cubeParent_nested (by omega:i+1≤n)] at H'
      refine ⟨H'.1,?_⟩
      unfold rankChildGeometry at H' ⊢
      rw [cubeParent_nested (by omega:i+1≤n)] at H'
      exact H'.2

end
end R339.CSWZ
