import R210.ActualBlockPairSum
namespace R210.Actual
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

/-- Expand a product into disjoint coarse-pair classes and refine each
class by its own actual fine frequency partition. The identity uses no
orthogonality assumption and preserves complex signs exactly. -/
theorem partitioned_pair_expansion {I K M:Type*} [Fintype I] [Fintype K] [Fintype M]
    (q:M→I→K) (classify:K→K→M) (coarse:K→ℂ) (fine:M→I→ℂ)
    (hRef:∀ m k,(∑ i∈univ.filter (fun i=>q m i=k),fine m i)=coarse k):
    (∑ m,∑ ij:I×I,if classify (q m ij.1) (q m ij.2)=m then
        fine m ij.1*fine m ij.2 else 0)=(∑ k,coarse k)^2:=by
  have H:∀ m,(∑ ij:I×I,if classify (q m ij.1) (q m ij.2)=m then
        fine m ij.1*fine m ij.2 else 0)=
      ∑ kl:K×K,if classify kl.1 kl.2=m then coarse kl.1*coarse kl.2 else 0:=by
    intro m
    let r:I×I→K×K:=fun ij=>(q m ij.1,q m ij.2)
    rw [←sum_fiberwise (g:=r) (s:=univ) (f:=fun ij:I×I=>if classify (q m ij.1) (q m ij.2)=m then fine m ij.1*fine m ij.2 else 0)]
    apply sum_congr rfl
    intro kl hkl
    have HF:univ.filter (fun ij:I×I=>r ij=kl)=
        (univ.filter (fun i=>q m i=kl.1))×ˢ(univ.filter (fun j=>q m j=kl.2)):=by
      ext ij;cases kl;simp [r,Prod.mk.injEq]
    rw [HF]
    by_cases HC:classify kl.1 kl.2=m
    · rw [if_pos HC,←hRef m,←hRef m,sum_product,sum_mul]
      apply sum_congr rfl
      intro i hi
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [(mem_filter.mp hi).2,(mem_filter.mp hj).2,if_pos HC]
    · rw [if_neg HC]
      apply sum_eq_zero
      intro ij hij
      obtain ⟨hi,hj⟩:=mem_product.mp hij
      rw [(mem_filter.mp hi).2,(mem_filter.mp hj).2,if_neg HC]
  simp_rw [H]
  rw [sum_comm]
  have H1:∀ kl:K×K,(∑ m,if classify kl.1 kl.2=m then coarse kl.1*coarse kl.2 else 0)=coarse kl.1*coarse kl.2:=by
    intro kl
    simp [eq_comm]
  simp_rw [H1]
  rw [Fintype.sum_prod_type,pow_two,sum_mul]
  simp_rw [mul_sum]

end
end R210.Actual
