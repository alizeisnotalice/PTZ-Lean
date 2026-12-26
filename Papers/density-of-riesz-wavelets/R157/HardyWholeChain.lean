import R157.HardyChainTransfer
import R157.HardyBilateralInverse
import R157.LpFiberOperators
namespace R157
open Set Filter Function
open scoped Topology ENNReal lp
noncomputable section
set_option maxHeartbeats 1200000
variable {K E F:Type*}[Zero K]
variable [NormedAddCommGroup E][InnerProductSpace ℂ E][CompleteSpace E]
variable [NormedAddCommGroup F][InnerProductSpace ℂ F][CompleteSpace F]
variable (f:K→K)
local instance : DecidableEq K := Classical.decEq K

abbrev ChainLabel (f:K→K):=Option (ChainRoot f×ℤ)
def ChainTime (f:K→K):ChainLabel f→Type _
  | none =>ℤ
  | some _ =>ℕ

def chainSigmaEquiv: (Σ i:ChainLabel f,ChainTime f i)≃ChainCoordinates f where
  toFun u:=match u with
    | ⟨none,j⟩=>Sum.inl j
    | ⟨some r,j⟩=>Sum.inr (r.1,r.2,j)
  invFun u:=match u with
    | Sum.inl j=>⟨none,j⟩
    | Sum.inr (r,i,j)=>⟨some (r,i),j⟩
  left_inv u:=by rcases u with ⟨i,j⟩;cases i <;> rfl
  right_inv u:=by rcases u with j|⟨r,i,j⟩ <;> rfl

def chainFiberOps (U:HardySeq E→L[ℂ]HardySeq F)(B:ℓ²(ℤ,E)→L[ℂ]ℓ²(ℤ,F)):
    ∀i:ChainLabel f,ℓ²(ChainTime f i,E)→L[ℂ]ℓ²(ChainTime f i,F)
  | none =>B
  | some _ =>U
lemma chainFiberOps_bound (U:HardySeq E→L[ℂ]HardySeq F)(B:ℓ²(ℤ,E)→L[ℂ]ℓ²(ℤ,F))
    {C:ℝ}(hU:‖U‖ ≤ C)(hB:‖B‖ ≤ C):∀i,‖chainFiberOps f U B i‖ ≤ C:=by
  intro i
  cases i
  · exact hB
  · exact hU

/-- Actual all-chain bounded synthesis on the literal coefficient space
of the dilation orbit. The bilateral zero-translate branch is retained. -/
def actualWholeChainOperator (U:HardySeq E→L[ℂ]HardySeq F)(B:ℓ²(ℤ,E)→L[ℂ]ℓ²(ℤ,F))
    {C:ℝ}(hC:0 ≤ C)(hU:‖U‖ ≤ C)(hB:‖B‖ ≤ C):
    ℓ²(ChainCoordinates f,E)→L[ℂ]ℓ²(ChainCoordinates f,F):=
  (lpReindex (chainSigmaEquiv f)).symm.toLinearIsometry.toContinuousLinearMap.comp
    ((actualFiberOperator (chainFiberOps f U B) hC (chainFiberOps_bound f U B hU hB)).comp
      (lpReindex (chainSigmaEquiv f)).toLinearIsometry.toContinuousLinearMap)

lemma actualWholeChainOperator_norm (U:HardySeq E→L[ℂ]HardySeq F)(B:ℓ²(ℤ,E)→L[ℂ]ℓ²(ℤ,F))
    {C:ℝ}(hC:0 ≤ C)(hU:‖U‖ ≤ C)(hB:‖B‖ ≤ C):‖actualWholeChainOperator f U B hC hU hB‖ ≤ C:=by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro a
  change ‖(lpReindex (chainSigmaEquiv f)).symm (actualFiberOperator
    (chainFiberOps f U B) hC (chainFiberOps_bound f U B hU hB) ((lpReindex (chainSigmaEquiv f)) a))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  have H:=(actualFiberOperator (chainFiberOps f U B) hC (chainFiberOps_bound f U B hU hB)).le_opNorm
    ((lpReindex (chainSigmaEquiv f)) a)
  refine H.trans ?_
  rw [LinearIsometryEquiv.norm_map]
  exact mul_le_mul_of_nonneg_right (actualFiberOperator_bound _ hC _) (norm_nonneg _)

lemma actualWholeChainOperator_fiber (U:HardySeq E→L[ℂ]HardySeq F)(B:ℓ²(ℤ,E)→L[ℂ]ℓ²(ℤ,F))
    {C:ℝ}(hC:0 ≤ C)(hU:‖U‖ ≤ C)(hB:‖B‖ ≤ C)(a:ℓ²(ChainCoordinates f,E))
    (i:ChainLabel f)(k:ChainTime f i):
    actualWholeChainOperator f U B hC hU hB a (chainSigmaEquiv f ⟨i,k⟩)=
      chainFiberOps f U B i (lpFiber (lpReindex (chainSigmaEquiv f) a) i) k:=by
  change (lpReindex (chainSigmaEquiv f)).symm (actualFiberOperator (chainFiberOps f U B)
    hC (chainFiberOps_bound f U B hU hB) (lpReindex (chainSigmaEquiv f) a))
    (chainSigmaEquiv f ⟨i,k⟩)=_
  rw [show (lpReindex (chainSigmaEquiv f)).symm=lpReindex (chainSigmaEquiv f).symm by rfl,
    lpReindex_apply,Equiv.symm_apply_apply,←lpFiber_coord,actualFiberOperator_fiber]

lemma actualWholeChainOperator_right (U:HardySeq E→L[ℂ]HardySeq F)(B:ℓ²(ℤ,E)→L[ℂ]ℓ²(ℤ,F))
    (V:HardySeq F→L[ℂ]HardySeq E)(D:ℓ²(ℤ,F)→L[ℂ]ℓ²(ℤ,E))
    {C c:ℝ}(hC:0 ≤ C)(hc:0 ≤ c)(hU:‖U‖ ≤ C)(hB:‖B‖ ≤ C)(hV:‖V‖ ≤ c)(hD:‖D‖ ≤ c)
    (h1:U.comp V=1)(h2:B.comp D=1):
    (actualWholeChainOperator f U B hC hU hB).comp (actualWholeChainOperator f V D hc hV hD)=1:=by
  let W:=actualWholeChainOperator f U B hC hU hB
  let Z:=actualWholeChainOperator f V D hc hV hD
  have hAll:∀i,(chainFiberOps f U B i).comp (chainFiberOps f V D i)=1:=by
    intro i
    cases i
    · exact h2
    · exact h1
  have H:=actualFiberOperator_right (chainFiberOps f U B) (chainFiberOps f V D) hC hc
    (chainFiberOps_bound f U B hU hB) (chainFiberOps_bound f V D hV hD) hAll
  apply ContinuousLinearMap.ext
  intro a
  change W (Z a)=a
  apply (lpReindex (chainSigmaEquiv f)).injective
  change (lpReindex (chainSigmaEquiv f)) ((lpReindex (chainSigmaEquiv f)).symm
      (actualFiberOperator (chainFiberOps f U B) hC (chainFiberOps_bound f U B hU hB) (lpReindex (chainSigmaEquiv f)
        ((lpReindex (chainSigmaEquiv f)).symm (actualFiberOperator (chainFiberOps f V D) hc (chainFiberOps_bound f V D hV hD)
          (lpReindex (chainSigmaEquiv f) a))))))=_
  rw [LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply]
  exact DFunLike.congr_fun H _

lemma lpFiber_single_same {i:ChainLabel f}(k:ChainTime f i)(x:E):
    lpFiber (lp.single 2 (⟨i,k⟩:Σ j:ChainLabel f,ChainTime f j) x) i=lp.single 2 k x:=by
  classical
  change lpRestrict (fiberEmbedding i) (lp.single 2 ((fiberEmbedding i) k) x)=_
  rw [←lpInsert_single,lpRestrict_insert]
lemma lpFiber_single_ne {i j:ChainLabel f}(h:i ≠ j)(k:ChainTime f i)(x:E):
    lpFiber (lp.single 2 (⟨i,k⟩:Σ j:ChainLabel f,ChainTime f j) x) j=0:=by
  classical
  apply lp.ext;funext u
  rw [lpFiber_coord]
  rw [lp.single_apply_ne _ _ _ (fun he=>h ((congrArg Sigma.fst he).symm))]
  rfl

def chartToeplitzEntry (P:ℕ→E→L[ℂ]F)(u v:ChainCoordinates f)(x:E):F:=
  match u,v with
  | Sum.inl j,Sum.inl k=>if j ≤ k then P (k-j).toNat x else 0
  | Sum.inr (r,i,j),Sum.inr (r',i',k)=>
    if r=r' ∧ i=i' ∧ j ≤ k then P (k-j) x else 0
  | _, _ =>0

theorem actualWholeChainOperator_column (P:ℕ→E→L[ℂ]F)(U:HardySeq E→L[ℂ]HardySeq F)
    (hU:ToeplitzColumns P U){C:ℝ}(hC:0 ≤ C)(hNU:‖U‖ ≤ C)
    (u v:ChainCoordinates f)(x:E):
    actualWholeChainOperator f U (actualBilateralLift P U hU hC hNU) hC hNU
      (actualBilateralLift_bound P U hU hC hNU) (lp.single 2 u x) v=chartToeplitzEntry f P u v x:=by
  classical
  -- Every input belongs to exactly one chain fiber, and every output
  -- can be evaluated from the genuine fiber Toeplitz operator.
  let B:=actualBilateralLift P U hU hC hNU
  let e:=chainSigmaEquiv f
  let W:=actualWholeChainOperator f U B hC hNU (actualBilateralLift_bound P U hU hC hNU)
  have hCoord:∀(i:ChainLabel f)(k:ChainTime f i),
      W (lp.single 2 u x) (e ⟨i,k⟩)=
        chainFiberOps f U B i (lpFiber (lp.single 2 (e.symm u) x) i) k:=by
    intro i k
    rw [actualWholeChainOperator_fiber,lpReindex_single]
  rcases u with j|⟨r,i,j⟩ <;> rcases v with k|⟨r',i',k⟩
  · have H:=hCoord none k
    change W (lp.single 2 (Sum.inl j) x) (Sum.inl k)=
      B (lpFiber (lp.single 2 (⟨none,j⟩:Σ q:ChainLabel f,ChainTime f q) x) none) k at H
    refine H.trans ?_
    have Hs:=congrArg (fun a:ℓ²(ℤ,E)=>B a k) (lpFiber_single_same f (i:=none) j x)
    refine Hs.trans ?_
    have hE:(@lp.single (ChainTime f none) (fun _=>E) _ (Classical.decEq _) 2 j x)=lp.single 2 (α:=ℤ) j x:=by
      congr 1 <;> exact Subsingleton.elim _ _
    rw [hE]
    exact actualBilateralLift_column P U hU hC hNU j k x
  · have H:=hCoord (some (r',i')) k
    change W (lp.single 2 (Sum.inl j) x) (Sum.inr (r',i',k))=
      U (lpFiber (lp.single 2 (⟨none,j⟩:Σ q:ChainLabel f,ChainTime f q) x) (some (r',i'))) k at H
    refine H.trans ?_
    have Hs:=congrArg (fun a:HardySeq E=>U a k) (lpFiber_single_ne f (i:=none) (j:=some (r',i')) (by simp) j x)
    exact Hs.trans (by change U 0 k=0;rw [map_zero];rfl)
  · have H:=hCoord none k
    change W (lp.single 2 (Sum.inr (r,i,j)) x) (Sum.inl k)=
      B (lpFiber (lp.single 2 (⟨some (r,i),j⟩:Σ q:ChainLabel f,ChainTime f q) x) none) k at H
    refine H.trans ?_
    have Hs:=congrArg (fun a:ℓ²(ℤ,E)=>B a k) (lpFiber_single_ne f (i:=some (r,i)) (j:=none) (by simp) j x)
    exact Hs.trans (by change B 0 k=0;rw [map_zero];rfl)
  · have H:=hCoord (some (r',i')) k
    change W (lp.single 2 (Sum.inr (r,i,j)) x) (Sum.inr (r',i',k))=
      U (lpFiber (lp.single 2 (⟨some (r,i),j⟩:Σ q:ChainLabel f,ChainTime f q) x) (some (r',i'))) k at H
    refine H.trans ?_
    by_cases hr:r=r' ∧ i=i'
    · obtain ⟨rfl,rfl⟩:=hr
      have Hs:=congrArg (fun a:HardySeq E=>U a k) (lpFiber_single_same f (i:=some (r,i)) j x)
      refine Hs.trans ?_
      have hE:(@lp.single (ChainTime f (some (r,i))) (fun _=>E) _ (Classical.decEq _) 2 j x)=lp.single 2 (α:=ℕ) j x:=by
        congr 1 <;> exact Subsingleton.elim _ _
      rw [hE]
      exact (hU k j x).trans (by simp [chartToeplitzEntry])
    · have hn:(some (r,i):ChainLabel f) ≠ some (r',i'):=by
        intro he;exact hr (Prod.ext_iff.mp (Option.some.inj he))
      have Hs:=congrArg (fun a:HardySeq E=>U a k) (lpFiber_single_ne f hn j x)
      refine Hs.trans ?_
      change U 0 k=chartToeplitzEntry f P (Sum.inr (r,i,j)) (Sum.inr (r',i',k)) x
      rw [map_zero]
      simp only [chartToeplitzEntry]
      rw [if_neg (fun H=>hr ⟨H.1,H.2.1⟩)]
      rfl
end
end R157
