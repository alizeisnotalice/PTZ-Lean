import R339.CSWZJointTreeRegularization
namespace R339.CSWZ
open Finset Filter
open scoped Classical BigOperators Topology
noncomputable section
set_option maxHeartbeats 5000000

lemma fiberSet_comp_inj {I A B:Type*}(J:Finset I)(f:I→A)(e:A→B)(he:Function.Injective e)(a:A):
    fiberSet J (e∘f) (e a)=fiberSet J f a:=by
  ext x
  simp only [fiberSet,Finset.mem_filter,Function.comp_apply]
  exact and_congr_right fun _=>he.eq_iff

lemma protected_comp_extract {I A B:Type*}(J T:Finset I)(f:I→A)(e:A→B)(he:Function.Injective e)(κ:ℝ)
    (h:Protected J T (e∘f) κ):
    Protected J T f κ:=by
  intro a ha
  have HE:e a∈T.image (e∘f):=by
    obtain ⟨x,hx,hxa⟩:=Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨x,hx,congrArg e hxa⟩
  simpa only [fiberSet_comp_inj J f e he a,fiberSet_comp_inj T f e he a] using h (e a) HE

lemma comparable_comp_extract {I A B:Type*}(J:Finset I)(f:I→A)(e:A→B)(he:Function.Injective e)(K:ℝ)
    (h:∀a∈J.image (e∘f),∀b∈J.image (e∘f),(fiberSet J (e∘f) a).card≤K*(fiberSet J (e∘f) b).card):
    ∀a∈J.image f,∀b∈J.image f,(fiberSet J f a).card≤K*(fiberSet J f b).card:=by
  intro a ha b hb
  obtain ⟨x,hx,hxa⟩:=Finset.mem_image.mp ha
  obtain ⟨y,hy,hyb⟩:=Finset.mem_image.mp hb
  have HA:e a∈J.image (e∘f):=Finset.mem_image.mpr ⟨x,hx,congrArg e hxa⟩
  have HB:e b∈J.image (e∘f):=Finset.mem_image.mpr ⟨y,hy,congrArg e hyb⟩
  simpa only [fiberSet_comp_inj J f e he a,fiberSet_comp_inj J f e he b] using h (e a) HA (e b) HB

lemma descSet_comp_card {I A B:Type*}(J:Finset I)(Z:ℕ→I→A)(e:A→B)(he:Function.Injective e)
    (h j:ℕ)(a:A):
    (descSet J (fun i=>e∘Z i) h j (e a)).card=(descSet J Z h j a).card:=by
  unfold descSet
  rw [fiberSet_comp_inj J (Z h) e he a,←Finset.image_image,Finset.card_image_of_injective _ he]

lemma branching_comp_extract {I A B:Type*}(J:Finset I)(Z:ℕ→I→A)(e:A→B)(he:Function.Injective e)
    (n:ℕ)(L E:ℝ)(g:ℕ→ℝ)
    (h:∀i j:ℕ,i≤j→j≤n→∀a∈J.image (e∘Z i),
      |Real.log ((descSet J (fun r=>e∘Z r) i j a).card:ℝ)/Real.log L-(g j-g i)|≤E):
    ∀i j:ℕ,i≤j→j≤n→∀a∈J.image (Z i),
      |Real.log ((descSet J Z i j a).card:ℝ)/Real.log L-(g j-g i)|≤E:=by
  intro i j hij hj a ha
  obtain ⟨x,hx,hxa⟩:=Finset.mem_image.mp ha
  have HA:e a∈J.image (e∘Z i):=Finset.mem_image.mpr ⟨x,hx,congrArg e hxa⟩
  simpa only [descSet_comp_card J Z e he i j a] using h i j hij hj (e a) HA

def jointHeterogeneousMap {I A B C:Type*}(X:ℕ→I→A)(Y:ℕ→I→B)(Z:I→C)
    (r:Fin 3)(i:ℕ)(x:I):A⊕(B⊕C):=
  if r.val=0 then Sum.inl (X i x) else
    if r.val=1 then Sum.inr (Sum.inl (Y i x)) else Sum.inr (Sum.inr (Z x))

lemma jointHeterogeneousMap_nested {I A B C:Type*}{X:ℕ→I→A}{Y:ℕ→I→B}(Z:I→C)
    (hX:NestedMaps X)(hY:NestedMaps Y)(r:Fin 3):
    NestedMaps (jointHeterogeneousMap X Y Z r):=by
  intro i j hij x y he
  unfold jointHeterogeneousMap at he ⊢
  by_cases h0:r.val=0
  · simp only [h0,if_true,Sum.inl.injEq] at he ⊢
    exact hX i j hij x y he
  · by_cases h1:r.val=1
    · simp only [h0,h1,one_ne_zero,if_false,if_true,Sum.inr.injEq,Sum.inl.injEq] at he ⊢
      exact hY i j hij x y he
    · simpa only [h0,h1,if_false] using he

/-- Actual simultaneous regularization of two heterogeneous nested
trees, plus an additional protected map, with no restriction on the
codomain types. Each original fiber and descendant set is counted
exactly (tagged embeddings are injective). -/
theorem actual_two_tree_protected_refinement {I A B C:Type*}
    (J:Finset I)(hJ:J.Nonempty)(X:ℕ→I→A)(Y:ℕ→I→B)(Z:I→C)
    (hX:NestedMaps X)(hY:NestedMaps Y)(n:ℕ){L:ℝ}(hL:1<L):
    let H:ℝ:=(Nat.log 2 J.card+1:ℕ)
    let κ:ℝ:=1/(2*((3*(n+1):ℕ):ℝ)*H^(3*(n+1)))
    let E:ℝ:=2*Real.log (2/κ)/Real.log L
    ∃U⊆J,U.Nonempty∧(J.card:ℝ)/(2*H^(3*(n+1)))≤U.card∧
      Protected J U Z κ∧
      (∀i≤n,Protected J U (X i) κ)∧(∀i≤n,Protected J U (Y i) κ)∧
      (∀a∈U.image Z,∀b∈U.image Z,(fiberSet U Z a).card≤(2/κ)*(fiberSet U Z b).card)∧
      (∀i≤n,∀a∈U.image (X i),∀b∈U.image (X i),(fiberSet U (X i) a).card≤(2/κ)*(fiberSet U (X i) b).card)∧
      (∀i≤n,∀a∈U.image (Y i),∀b∈U.image (Y i),(fiberSet U (Y i) a).card≤(2/κ)*(fiberSet U (Y i) b).card)∧
      (∃g:ℕ→ℝ,Monotone g∧g 0=0∧∀i j:ℕ,i≤j→j≤n→∀a∈U.image (X i),
        |Real.log ((descSet U X i j a).card:ℝ)/Real.log L-(g j-g i)|≤E)∧
      (∃g:ℕ→ℝ,Monotone g∧g 0=0∧∀i j:ℕ,i≤j→j≤n→∀a∈U.image (Y i),
        |Real.log ((descSet U Y i j a).card:ℝ)/Real.log L-(g j-g i)|≤E):=by
  let f:=jointHeterogeneousMap X Y Z
  let eX:A→A⊕(B⊕C):=Sum.inl
  let eY:B→A⊕(B⊕C):=Sum.inr∘Sum.inl
  let eZ:C→A⊕(B⊕C):=Sum.inr∘Sum.inr
  have heX:Function.Injective eX:=Sum.inl_injective
  have heY:Function.Injective eY:=Sum.inr_injective.comp Sum.inl_injective
  have heZ:Function.Injective eZ:=Sum.inr_injective.comp Sum.inr_injective
  have hfX:f (0:Fin 3)=fun i=>eX∘X i:=rfl
  have hfY:f (1:Fin 3)=fun i=>eY∘Y i:=rfl
  have hfZ:f (2:Fin 3)=fun _=>eZ∘Z:=rfl
  obtain ⟨U,hUJ,hUN,hRet,hProt,hComp,hBranch⟩:=
    joint_tree_regularize (R:=3) (by norm_num) J hJ f (jointHeterogeneousMap_nested Z hX hY) n hL
  dsimp only at hRet hProt hComp hBranch ⊢
  have hPX:=hProt (0:Fin 3)
  have hPY:=hProt (1:Fin 3)
  have hPZ:=hProt (2:Fin 3) 0 (Nat.zero_le n)
  have hCX:=hComp (0:Fin 3)
  have hCY:=hComp (1:Fin 3)
  have hCZ:=hComp (2:Fin 3) 0 (Nat.zero_le n)
  obtain ⟨g,hg,hg0,hgA⟩:=hBranch (0:Fin 3)
  obtain ⟨gy,hgy,hgy0,hgyA⟩:=hBranch (1:Fin 3)
  rw [hfX] at hPX hCX hgA
  rw [hfY] at hPY hCY hgyA
  rw [hfZ] at hPZ hCZ
  refine ⟨U,hUJ,hUN,hRet,protected_comp_extract J U Z eZ heZ _ hPZ,
    (fun i hi=>protected_comp_extract J U (X i) eX heX _ (hPX i hi)),
    (fun i hi=>protected_comp_extract J U (Y i) eY heY _ (hPY i hi)),
    comparable_comp_extract U Z eZ heZ _ hCZ,
    (fun i hi=>comparable_comp_extract U (X i) eX heX _ (hCX i hi)),
    (fun i hi=>comparable_comp_extract U (Y i) eY heY _ (hCY i hi)),
    ⟨g,hg,hg0,branching_comp_extract U X eX heX n L _ g hgA⟩,
    ⟨gy,hgy,hgy0,branching_comp_extract U Y eY heY n L _ gy hgyA⟩⟩
end
end R339.CSWZ
