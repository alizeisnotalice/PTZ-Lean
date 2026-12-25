import R411.CapacityProjection
namespace R411.Capacity
open Set Filter Metric
open scoped Classical RealInnerProductSpace BigOperators
noncomputable section
set_option maxHeartbeats 2000000

/-- Exact ordered projection ranks; no assumption that the label type
itself has a geometric ordering. -/
theorem sorted_ranks {Q:Type}[Fintype Q](f:Q→ℝ)(inj:Function.Injective f):
    ∃ E:Fin (Fintype.card Q)≃Q,StrictMono (f ∘ E):=by
  let S:=Finset.univ.image f
  have card:S.card=Fintype.card Q:=by rw [Finset.card_image_of_injective _ inj,Finset.card_univ]
  let t:Q≃S:=Equiv.ofBijective (fun q=>⟨f q,Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩⟩)
    ⟨fun r s eq=>inj (congrArg Subtype.val eq),by
      intro z;obtain ⟨q,_,eq⟩:=Finset.mem_image.mp z.property
      exact ⟨q,Subtype.ext eq⟩⟩
  let E:Fin (Fintype.card Q)≃Q:=(S.orderIsoOfFin card).toEquiv.trans t.symm
  refine ⟨E,?_⟩
  have he (i:Fin (Fintype.card Q)):f (E i)=S.orderEmbOfFin card i:=by
    have H:=t.apply_symm_apply (S.orderIsoOfFin card i)
    exact congrArg Subtype.val H
  intro i j hij
  simp only [Function.comp_apply,he]
  exact (S.orderEmbOfFin card).strictMono hij

/-- Integer group index of rank, using nonempty consecutive chunks.
The number of groups has no compulsory empty final group. -/
def groupCount (n K:ℕ):ℕ:=if n=0 then 0 else (n-1)/K+1
def groupIndex {n K:ℕ}(Kp:0<K)(i:Fin n):Fin (groupCount n K):=
  ⟨i.val/K,by
    have hi:=i.isLt
    have hn: n≠0:=by omega
    rw [groupCount,if_neg hn]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (show i.val≤n-1 by omega))⟩

lemma groupCount_le (n K:ℕ)(Kp:0<K):
    groupCount n K≤1+n/K:=by
  unfold groupCount
  split_ifs
  · exact Nat.zero_le _
  · have H:(n-1)/K≤n/K:=Nat.div_le_div_right (show n-1≤n by omega)
    omega

lemma groupCount_real_le (n K:ℕ)(Kp:0<K):
    (groupCount n K:ℝ)≤1+(n:ℝ)/K:=by
  have hp:(0:ℝ)<K:=by exact_mod_cast Kp
  have div:(n/K:ℕ) * K ≤ n:=Nat.div_mul_le_self n K
  have A:((n/K:ℕ):ℝ)≤(n:ℝ)/K:=(le_div_iff₀ hp).mpr (by exact_mod_cast div)
  have B: (groupCount n K:ℝ)≤1+((n/K:ℕ):ℝ):=by exact_mod_cast groupCount_le n K Kp
  linarith

lemma groupIndex_surjective {n K:ℕ}(Kp:0<K):Function.Surjective (@groupIndex n K Kp):=by
  intro j
  have jpos:0<groupCount n K:=Nat.zero_lt_of_lt j.isLt
  have hn:n≠0:=by intro hn;simp [groupCount,hn] at jpos
  have J:j.val≤(n-1)/K:=by
    have H:=j.isLt
    have gc:groupCount n K=(n-1)/K+1:=if_neg hn
    omega
  have Jn:j.val*K≤n-1:=(Nat.le_div_iff_mul_le Kp).mp J
  let i:Fin n:=⟨j.val*K,by omega⟩
  refine ⟨i,Fin.ext ?_⟩
  change (j.val*K)/K=j.val
  exact Nat.mul_div_cancel _ Kp

lemma groupIndex_lower {n K:ℕ}(Kp:0<K)(i:Fin n):
    K*(groupIndex Kp i).val ≤ i.val:=by
  change K*(i.val/K) ≤ i.val
  rw [mul_comm];exact Nat.div_mul_le_self _ _

lemma groupIndex_upper {n K:ℕ}(Kp:0<K)(i:Fin n):
    i.val<K*((groupIndex Kp i).val+1):=by
  change i.val<K*(i.val/K+1)
  have H:=Nat.mod_lt i.val Kp
  have E:=Nat.mod_add_div i.val K
  rw [mul_add,mul_one]
  omega

lemma groupIndex_card {n K:ℕ}(Kp:0<K)(j:Fin (groupCount n K)):
    Fintype.card {i:Fin n // groupIndex Kp i=j}≤K:=by
  let E:{i:Fin n // groupIndex Kp i=j}→Fin K:=fun i=>⟨i.val.val-K*j.val,by
    have H:=groupIndex_upper Kp i.val
    rw [i.property,mul_add,mul_one] at H
    omega⟩
  have inj:Function.Injective E:=by
    intro i h eq
    have ei:=groupIndex_lower Kp i.val;rw [i.property] at ei
    have eh:=groupIndex_lower Kp h.val;rw [h.property] at eh
    have V:=congrArg (fun x:Fin K=>x.val) eq
    change i.val.val-K*j.val=h.val.val-K*j.val at V
    exact Subtype.ext (Fin.ext (by omega))
  simpa using Fintype.card_le_of_injective E inj

end
end R411.Capacity
