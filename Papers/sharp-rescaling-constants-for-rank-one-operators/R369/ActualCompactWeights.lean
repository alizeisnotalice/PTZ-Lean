import R369.ActualBasics
namespace R369.Actual
open Set Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace InnerProductSpace
noncomputable section
set_option maxHeartbeats 2500000

/-- True compact-product passage of finite positive weights. No diagonal
subsequence or convergence assumption is imposed. Arbitrary finite test
sets and arbitrary index type are allowed. -/
theorem positiveBox_selection {I X Y:Type*} (lo hi r:I→ℝ)
    (hlo:∀ i,0<lo i) (hbox:∀ i,lo i≤hi i)
    (P:I→X→ℝ) (Q:I→Y→ℝ) (M:ℝ) (hP0:∀ i x,0≤P i x) (hQ0:∀ i y,0≤Q i y)
    (hFinite:∀ F:Finset I,∃ t:↥F→ℝ,
      (∀ i,t i∈Icc (lo i.1) (hi i.1)) ∧
      (∀ x:X,∑ i:↥F,t i*P i.1 x≤M) ∧
      (∀ y:Y,∑ i:↥F,(r i.1)^2/t i*Q i.1 y≤M))
    :
    ∃ t:I→ℝ,(∀ i,t i∈Icc (lo i) (hi i)) ∧
      (∀ (F:Finset I) (x:X),∑ i∈F,t i*P i x≤M) ∧
      (∀ (F:Finset I) (y:Y),∑ i∈F,(r i)^2/t i*Q i y≤M):=by
  classical
  let T:=∀ i:I,Icc (lo i) (hi i)
  letI (i:I):CompactSpace (Icc (lo i) (hi i)):=isCompact_iff_compactSpace.mp isCompact_Icc
  let val:=fun (t:T) (i:I)=>(t i).1
  let E:=fun F:Finset I=>{t:T|(∀ x:X,∑ i∈F,val t i*P i x≤M) ∧
                                  (∀ y:Y,∑ i∈F,(r i)^2/val t i*Q i y≤M)}
  have hVal (i:I):Continuous (fun t:T=>val t i):=continuous_subtype_val.comp (continuous_apply i)
  have hPos (t:T) (i:I):0<val t i:=(hlo i).trans_le (t i).2.1
  have hClosed (F:Finset I):IsClosed (E F):=by
    let A:=fun x:X=>{t:T|∑ i∈F,val t i*P i x≤M}
    let B:=fun y:Y=>{t:T|∑ i∈F,(r i)^2/val t i*Q i y≤M}
    have hE:E F=(⋂ x,A x)∩(⋂ y,B y):=by ext t;simp [E,A,B,mem_iInter]
    rw [hE]
    apply IsClosed.inter
    · apply isClosed_iInter
      intro x
      have hc:Continuous (fun t:T=>∑ i∈F,val t i*P i x):=continuous_finset_sum _ (fun i _=>(hVal i).mul continuous_const)
      exact isClosed_Iic.preimage hc
    · apply isClosed_iInter
      intro y
      have hc:Continuous (fun t:T=>∑ i∈F,(r i)^2/val t i*Q i y):=continuous_finset_sum _
        (fun i _=>(continuous_const.div (hVal i) (fun t=>(hPos t i).ne')).mul continuous_const)
      exact isClosed_Iic.preimage hc
  have hNE (F:Finset I):(E F).Nonempty:=by
    obtain ⟨s,hs,hP,hQ⟩:=hFinite F
    let t:T:=fun i=>if h:i∈F then ⟨s ⟨i,h⟩,hs ⟨i,h⟩⟩ else ⟨lo i,le_rfl,hbox i⟩
    refine ⟨t,?_⟩
    change (∀ x:X,∑ i∈F,val t i*P i x≤M) ∧ (∀ y:Y,∑ i∈F,(r i)^2/val t i*Q i y≤M)
    have he (i:↥F):val t i.1=s i:=by simp [val,t,i.2]
    constructor
    · intro x
      rw [←sum_attach]
      simpa only [Finset.univ_eq_attach,he] using hP x
    · intro y
      rw [←sum_attach]
      simpa only [Finset.univ_eq_attach,he] using hQ y
  have hMono {F G:Finset I} (hFG:F⊆G):E G⊆E F:=by
    intro t ht
    change (∀ x:X,∑ i∈G,val t i*P i x≤M) ∧ (∀ y:Y,∑ i∈G,(r i)^2/val t i*Q i y≤M) at ht
    change (∀ x:X,∑ i∈F,val t i*P i x≤M) ∧ (∀ y:Y,∑ i∈F,(r i)^2/val t i*Q i y≤M)
    constructor
    · intro x
      exact (sum_le_sum_of_subset_of_nonneg hFG (fun i _ _=>mul_nonneg (hPos t i).le (hP0 i x))).trans (ht.1 x)
    · intro y
      exact (sum_le_sum_of_subset_of_nonneg hFG (fun i _ _=>mul_nonneg (div_nonneg (sq_nonneg _) (hPos t i).le) (hQ0 i y))).trans (ht.2 y)
  have hDirected:Directed (· ⊇ ·) E:=fun F G=>⟨F∪G,hMono subset_union_left,hMono subset_union_right⟩
  have hComp (F:Finset I):IsCompact (E F):=(hClosed F).isCompact
  obtain ⟨t,ht⟩:=IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed E hDirected hNE hComp hClosed
  refine ⟨val t,fun i=>(t i).2,?_,?_⟩
  · intro F x
    have H:t∈E F:=mem_iInter.mp ht F
    exact H.1 x
  · intro F y
    have H:t∈E F:=mem_iInter.mp ht F
    exact H.2 y

end
end R369.Actual
