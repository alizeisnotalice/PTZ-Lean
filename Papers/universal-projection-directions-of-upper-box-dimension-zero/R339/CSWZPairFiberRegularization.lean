import R339.CSWZSlabletDoubleCount
import R339.CSWZJointFiberPigeonhole
import R339.CSWZJointHeterogeneousTrees
import R339.CSWZSlabletInitialRefine
namespace R339.CSWZ
open Finset Set
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 4000000

lemma pair_fiber_partition {I A B:Type*}[DecidableEq A][DecidableEq B]
    (T:Finset I)(X:I→A)(Y:I→B)(a:A):
    (fiberSet T X a).card=∑b∈actualFiberImage T X Y a,(fiberSet T (fun z=>(X z,Y z)) (a,b)).card:=by
  let W:=fiberSet T X a
  have hY:∀z∈W,Y z∈actualFiberImage T X Y a:=fun z hz=>
    actualFiberImage_mem.mpr ⟨z,(mem_fiberSet_actual.mp hz).1,(mem_fiberSet_actual.mp hz).2,rfl⟩
  rw [Finset.card_eq_sum_card_fiberwise hY]
  apply Finset.sum_congr rfl
  intro b hb
  have HE:W.filter (fun z=>Y z=b)=fiberSet T (fun z=>(X z,Y z)) (a,b):=by
    ext z
    simp only [W,fiberSet,Finset.mem_filter,Prod.mk.injEq]
    tauto
  rw [HE]

/-- Count actual distinct Y labels per X fiber using comparison of
the original X and joint (X,Y) incidence multiplicities. The proof
uses exact double counting rather than an independence premise. -/
theorem actual_pair_fiber_comparable {I A B:Type*}[DecidableEq A][DecidableEq B]
    (T:Finset I)(X:I→A)(Y:I→B){K L:ℝ}(hK:0 ≤ K)(hL:0 ≤ L)
    (hX:∀a∈T.image X,∀a'∈T.image X,(fiberSet T X a).card ≤ K*(fiberSet T X a').card)
    (hXY:∀v∈T.image (fun z=>(X z,Y z)),∀w∈T.image (fun z=>(X z,Y z)),
      (fiberSet T (fun z=>(X z,Y z)) v).card ≤ L*(fiberSet T (fun z=>(X z,Y z)) w).card):
    ∀a∈T.image X,∀a'∈T.image X,
      ((actualFiberImage T X Y a).card:ℝ) ≤ K*L*(actualFiberImage T X Y a').card:=by
  intro a ha a' ha'
  let U:=actualFiberImage T X Y a
  let V:=actualFiberImage T X Y a'
  let m:=fun a=>((fiberSet T X a).card:ℝ)
  let w:=fun a b=>((fiberSet T (fun z=>(X z,Y z)) (a,b)).card:ℝ)
  have hPart:∀b,m b=∑v∈actualFiberImage T X Y b,w b v:=fun b=>by
    unfold m w
    exact_mod_cast pair_fiber_partition T X Y b
  have hDouble:(U.card:ℝ)*m a' ≤ L*(V.card:ℝ)*m a:=by
    rw [hPart a,hPart a']
    calc
      _=∑_u∈U,∑v∈V,w a' v:=by simp [nsmul_eq_mul,V]
      _ ≤ ∑u∈U,∑_v∈V,L*w a u:=by
        apply Finset.sum_le_sum
        intro u hu
        apply Finset.sum_le_sum
        intro v hv
        obtain ⟨x,hx,hXx,hYx⟩:=actualFiberImage_mem.mp hu
        obtain ⟨y,hy,hXy,hYy⟩:=actualFiberImage_mem.mp hv
        have hU:(a,u)∈T.image (fun z=>(X z,Y z)):=Finset.mem_image.mpr ⟨x,hx,Prod.ext hXx hYx⟩
        have hV:(a',v)∈T.image (fun z=>(X z,Y z)):=Finset.mem_image.mpr ⟨y,hy,Prod.ext hXy hYy⟩
        exact hXY _ hV _ hU
      _=_:=by simp [nsmul_eq_mul,Finset.mul_sum,mul_assoc,mul_comm,mul_left_comm,U,V]
  have hm:0 < m a':=by
    unfold m
    obtain ⟨z,hz,he⟩:=Finset.mem_image.mp ha'
    exact_mod_cast (Finset.card_pos.mpr ⟨z,mem_fiberSet_actual.mpr ⟨hz,he⟩⟩:0 < (fiberSet T X a').card)
  apply (mul_le_mul_right hm).mp
  exact hDouble.trans ((mul_le_mul_of_nonneg_left (hX a ha a' ha') (mul_nonneg hL (Nat.cast_nonneg _))).trans_eq (by ring))

/-- Simultaneous protected comparison for an arbitrary finite family
of heterogeneous original observation maps and ALL their pairs.
The two-variable fibers are actual images, counted exactly.
The fixed logarithmic cost depends only on the number of maps. -/
theorem actual_joint_pair_regularize {I:Type*}{R:ℕ}(hR:0 < R){A:Fin R→Type*}
    (J:Finset I)(hJ:J.Nonempty)(Z:(i:Fin R)→I→A i):
    let N:ℕ:=R+R*R
    let L:ℝ:=(Nat.log 2 J.card+1:ℕ)
    let κ:ℝ:=1/(2*(N:ℝ)*L^N)
    ∃T⊆J,T.Nonempty∧(J.card:ℝ)/(2*L^N) ≤ T.card∧
      (∀i,Protected J T (Z i) κ)∧
      (∀i j,Protected J T (fun z=>(Z i z,Z j z)) κ)∧
      (∀i,∀a∈T.image (Z i),∀b∈T.image (Z i),(fiberSet T (Z i) a).card ≤ (2/κ)*(fiberSet T (Z i) b).card)∧
      (∀i j,∀a∈T.image (fun z=>(Z i z,Z j z)),∀b∈T.image (fun z=>(Z i z,Z j z)),
        (fiberSet T (fun z=>(Z i z,Z j z)) a).card ≤ (2/κ)*(fiberSet T (fun z=>(Z i z,Z j z)) b).card)∧
      ∀i j,∀a∈T.image (Z i),∀b∈T.image (Z i),
        ((actualFiberImage T (Z i) (Z j) a).card:ℝ) ≤ (2/κ)^2*(actualFiberImage T (Z i) (Z j) b).card:=by
  let N:=R+R*R
  let L:ℝ:=(Nat.log 2 J.card+1:ℕ)
  let κ:ℝ:=1/(2*(N:ℝ)*L^N)
  let E:Fin N≃Fin R⊕(Fin R×Fin R):=finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv.symm)
  let U:=(Σ i:Fin R,A i)⊕(Σ ij:Fin R×Fin R,A ij.1×A ij.2)
  let e:=fun (i:Fin R) (x:A i)=>(Sum.inl (Sigma.mk i x):U)
  let f:=fun (i j:Fin R) (x:A i×A j)=>(Sum.inr (Sigma.mk (i,j) x):U)
  have he:∀i,Function.Injective (e i):=by
    intro i x y H
    injection H with H'
    exact eq_of_heq (Sigma.mk.inj_iff.mp H').2
  have hf:∀i j,Function.Injective (f i j):=by
    intro i j x y H
    injection H with H'
    exact eq_of_heq (Sigma.mk.inj_iff.mp H').2
  let W:Fin N→I→U:=fun r x=>
    match E r with
    | Sum.inl i => e i (Z i x)
    | Sum.inr (i,j) => f i j (Z i x,Z j x)
  have hN:0 < N:=by unfold N;omega
  have hκ:0 < κ:=by unfold κ L;positivity
  obtain ⟨T,hTJ,hT,hRet,hPro,hComp⟩:=joint_fiber_protect_uniform hN J hJ W
  have HSingle:∀i,W (E.symm (Sum.inl i))=e i∘Z i:=by
    intro i
    funext x
    simp [W]
  have HPair:∀i j,W (E.symm (Sum.inr (i,j)))=f i j∘(fun z=>(Z i z,Z j z)):=by
    intro i j
    funext x
    simp [W]
  have hP:∀i,Protected J T (Z i) κ:=by
    intro i
    have H:=hPro (E.symm (Sum.inl i))
    rw [HSingle i] at H
    exact protected_comp_extract J T (Z i) (e i) (he i) κ H
  have hPP:∀i j,Protected J T (fun z=>(Z i z,Z j z)) κ:=by
    intro i j
    have H:=hPro (E.symm (Sum.inr (i,j)))
    rw [HPair i j] at H
    exact protected_comp_extract J T _ (f i j) (hf i j) κ H
  have hC:∀i,∀a∈T.image (Z i),∀b∈T.image (Z i),(fiberSet T (Z i) a).card ≤ (2/κ)*(fiberSet T (Z i) b).card:=by
    intro i
    have H:=hComp (E.symm (Sum.inl i))
    rw [HSingle i] at H
    exact comparable_comp_extract T (Z i) (e i) (he i) (2/κ) H
  have hCC:∀i j,∀a∈T.image (fun z=>(Z i z,Z j z)),∀b∈T.image (fun z=>(Z i z,Z j z)),
      (fiberSet T (fun z=>(Z i z,Z j z)) a).card ≤ (2/κ)*(fiberSet T (fun z=>(Z i z,Z j z)) b).card:=by
    intro i j
    have H:=hComp (E.symm (Sum.inr (i,j)))
    rw [HPair i j] at H
    intro a ha b hb
    exact comparable_comp_extract T _ (f i j) (hf i j) (2/κ) H a (mem_image_actual.mpr (mem_image_actual.mp ha)) b (mem_image_actual.mpr (mem_image_actual.mp hb))
  refine ⟨T,hTJ,hT,hRet,hP,hPP,hC,hCC,?_⟩
  intro i j a ha b hb
  have H:=actual_pair_fiber_comparable T (Z i) (Z j) (K:=2/κ) (L:=2/κ) (by positivity) (by positivity) (hC i) (hCC i j) a ha b hb
  simpa only [pow_two] using H
end
end R339.CSWZ
