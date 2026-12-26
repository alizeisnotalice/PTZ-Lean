import R339.CSWZRankTreeGeometry
namespace R339.CSWZ
open R339.Actual MeasureTheory Finset Set
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 6000000
local instance (priority:=2000) {d:ℕ}:DecidableEq (Lattice d):=Classical.decEq _
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma rankCode_framePoint {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L i:ℕ)(x:Param d):
    rankCode b L i (framePoint b x)=gridIndex (baseScale L i) x:=by
  funext j
  unfold rankCode orthGridCode baseScale gridIndex
  rw [framePoint_coord,sub_zero]

lemma framePoint_filter_rankCode {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L i:ℕ)(P:Finset (Param d))(z:Lattice d):
    (P.image (framePoint b)).filter (fun x=>rankCode b L i x=z)=
    (P.filter (fun x=>gridIndex (baseScale L i) x=z)).image (framePoint b):=by
  ext x
  simp only [Finset.mem_filter,Finset.mem_image]
  constructor
  · rintro ⟨⟨y,hy,rfl⟩,hz⟩
    exact ⟨y,⟨hy,(rankCode_framePoint b L i y).symm.trans hz⟩,rfl⟩
  · rintro ⟨y,⟨hy,hz⟩,rfl⟩
    exact ⟨⟨y,hy,rfl⟩,(rankCode_framePoint b L i y).trans hz⟩

lemma rankCode_occupied {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L i:ℕ)(P:Finset (Param d))(z:Lattice d)
    (hz:z∈(P.image (framePoint b)).image (rankCode b L i)):
    gridCenter (baseScale L i) z∈cubeParent L i P:=by
  obtain ⟨x,hx,hz⟩:=Finset.mem_image.mp hz
  obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
  rw [rankCode_framePoint] at hz
  exact Finset.mem_image.mpr ⟨y,hy,congrArg (gridCenter (baseScale L i)) hz⟩

lemma rankCode_frame_fiber_card {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(i:ℕ)(P:Finset (Param d))
    (hPg:GridPoints (baseScale L n) P)(z:Lattice d):
    ((P.image (framePoint b)).filter (fun x=>rankCode b L i x=z)).card=
      (descendants L i n P (gridCenter (baseScale L i) z)).card:=by
  rw [framePoint_filter_rankCode,Finset.card_image_of_injective _ (framePoint_injective b),
    desc_eq_filter_grid,cubeParent_id hPg]
  congr 1
  ext x
  simp only [Finset.mem_filter]
  exact and_congr_right fun _=>(gridCell_iff (baseScale_pos L i) x z).symm

lemma rankCode_parent {d:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)(L i:ℕ)(x:E):
    rankCode b L i x=codeGridParent (2^L) (rankCode b L (i+1) x):=by
  unfold rankCode
  rw [←dyadic_fine_ratio L i]
  exact orthGrid_parent_code b (fun _=>0) (dyScale_pos _) (2^L) (by positivity) x

lemma cube_rankTree_step_card {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    {P:Finset (Param d)}{r R:ℕ→ℕ}(h:rankTreeData b L n P r R){i:ℕ}(hi:i<n):
    (cubeParent L (i+1) P).card=(cubeParent L i P).card*R i:=by
  rw [cubeChildren_card_sum L i,cubeParent_nested (Nat.le_succ i)]
  rw [Finset.sum_congr rfl (fun u hu=>((h.2 i hi).2.2.2.2 u hu).1)]
  simp

theorem rankTree_mass_input {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    {P:Finset (Param d)}{r R:ℕ→ℕ}(hPg:GridPoints (baseScale L n) P)(h:rankTreeData b L n P r R):
    ∀i<n,∀z∈(P.image (framePoint b)).image (rankCode b L i),
    ∀x∈(P.image (framePoint b)).filter (fun y=>rankCode b L i y=z),
      (dyScale L)^d≤pushWeight (uniformSlice (P.image (framePoint b)) (rankCode b L i) z).points
        (uniformSlice (P.image (framePoint b)) (rankCode b L i) z).weights (rankCode b L (i+1)) (rankCode b L (i+1) x):=by
  intro i hi z hz x hx
  let S:=P.image (framePoint b)
  let y:=rankCode b L (i+1) x
  have hX:x∈S:=(Finset.mem_filter.mp hx).1
  have hXZ:rankCode b L i x=z:=(Finset.mem_filter.mp hx).2
  have hY:y∈S.image (rankCode b L (i+1)):=Finset.mem_image_of_mem _ hX
  have hzP:=rankCode_occupied b L i P z hz
  have hyP:=rankCode_occupied b L (i+1) P y hY
  have hNested:(S.filter (fun w=>rankCode b L i w=z)).filter (fun w=>rankCode b L (i+1) w=y)=
      S.filter (fun w=>rankCode b L (i+1) w=y):=by
    ext w
    simp only [Finset.mem_filter,and_assoc,and_congr_right_iff]
    intro hw
    refine ⟨And.right,fun H=>⟨?_,H⟩⟩
    rw [rankCode_parent b L i w,H,show y=rankCode b L (i+1) x from rfl,←rankCode_parent b L i x]
    exact hXZ
  rw [uniformSlice_child_mass hz]
  change _≤(((S.filter (fun w=>rankCode b L i w=z)).filter (fun w=>rankCode b L (i+1) w=y)).card:ℝ)/
    (S.filter (fun w=>rankCode b L i w=z)).card
  rw [hNested,rankCode_frame_fiber_card b (i+1) P hPg,rankCode_frame_fiber_card b i P hPg]
  rw [descendant_ratio hPg h.1 (by omega:i+1≤n) le_rfl hyP,descendant_ratio hPg h.1 hi.le le_rfl hzP]
  have hStep:=cube_rankTree_step_card b h hi
  have hP:=cubeUniform_nonempty h.1
  have hc:0<((cubeParent L i P).card:ℝ):=by exact_mod_cast parentCard_pos P hP (n:=i)
  have hc':0<((cubeParent L (i+1) P).card:ℝ):=by exact_mod_cast parentCard_pos P hP (n:=i+1)
  have hd:0<((cubeParent L n P).card:ℝ):=by exact_mod_cast parentCard_pos P hP (n:=n)
  have hR:0<(R i:ℝ):=by exact_mod_cast (h.2 i hi).2.1
  have H:((cubeParent L (i+1) P).card:ℝ)=(cubeParent L i P).card*(R i:ℝ):=by exact_mod_cast hStep
  rw [H]
  have he:(((cubeParent L n P).card:ℝ)/((cubeParent L i P).card*(R i:ℝ)))/(((cubeParent L n P).card:ℝ)/(cubeParent L i P).card)=(R i:ℝ)⁻¹:=by field_simp <;> ring
  rw [he]
  have hBase:((2^L:ℕ):ℝ)*dyScale L=1:=by push_cast;unfold dyScale;rw [←mul_pow];norm_num
  have hPow:((((2^L:ℕ)^d:ℕ):ℝ))*(dyScale L)^d=1:=by
    push_cast at hBase ⊢
    rw [←mul_pow,hBase,one_pow]
  have hPow':(dyScale L)^d=((((2^L:ℕ)^d:ℕ):ℝ))⁻¹:=by
    field_simp
    push_cast at hPow
    simpa [mul_comm] using hPow
  rw [hPow']
  exact (inv_le_inv₀ (by positivity) hR).mpr (by exact_mod_cast (h.2 i hi).2.2.1)

theorem rankTree_far_input {d L n:ℕ}(b:OrthonormalBasis (Fin d) ℝ E)
    {P:Finset (Param d)}{r R:ℕ→ℕ}(h:rankTreeData b L n P r R):
    ∀i<n,∀z∈(P.image (framePoint b)).image (rankCode b L i),
    ∀W:Submodule ℝ E,Module.finrank ℝ W<r i→∀c:E,
      ∃x∈(P.image (framePoint b)).filter (fun y=>rankCode b L i y=z),∀v∈W,
        ((d:ℝ)+1)*dyScale (L*(i+1))≤‖x-(c+v)‖:=by
  intro i hi z hz W hW c
  let u:=gridCenter (baseScale L i) z
  have hu:u∈cubeParent L i P:=rankCode_occupied b L i P z hz
  obtain ⟨x,hx,hFar⟩:=((h.2 i hi).2.2.2.2 u hu).2.2 W hW c
  have hxI:x∈cubeParent L (i+1) P:=(Finset.mem_filter.mp hx).1
  have hxU:snap (baseScale L i) x=u:=(Finset.mem_filter.mp hx).2
  obtain ⟨y,hy,hyX⟩:=Finset.mem_image.mp hxI
  have hyU:snap (baseScale L i) y=u:=by rw [←snap_base_nested (Nat.le_succ i) y,hyX,hxU]
  have hyCode:gridIndex (baseScale L i) y=z:=gridCenter_injective (baseScale_pos L i) hyU
  refine ⟨framePoint b y,Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hy,(rankCode_framePoint b L i y).trans hyCode⟩,?_⟩
  intro v hv
  have hFine:gridIndex (baseScale L (i+1)) x=gridIndex (baseScale L (i+1)) y:=by
    rw [←hyX]
    unfold snap
    exact R339.Frostman.gridIndex_center (baseScale_pos L (i+1)) _
  have hNorm:=orthGrid_same_cell_norm b (fun _=>0) (baseScale_pos L (i+1)) (framePoint b x) (framePoint b y)
    (by exact (rankCode_framePoint b L (i+1) x).trans (hFine.trans (rankCode_framePoint b L (i+1) y).symm))
  have hTriangle:‖framePoint b x-(c+v)‖≤‖framePoint b x-framePoint b y‖+‖framePoint b y-(c+v)‖:=by
    simpa [dist_eq_norm] using dist_triangle (framePoint b x) (framePoint b y) (c+v)
  have H:=hFar (⟨v,hv⟩:W)
  change ((2*d+1:ℕ):ℝ)*baseScale L (i+1)<‖framePoint b x-(c+v)‖ at H
  change ((d:ℝ)+1)*baseScale L (i+1)≤‖framePoint b y-(c+v)‖
  push_cast at H
  linarith

end
end R339.CSWZ
