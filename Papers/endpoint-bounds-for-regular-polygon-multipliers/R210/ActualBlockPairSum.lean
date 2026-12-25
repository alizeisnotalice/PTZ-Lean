import R210.ActualSharpGrid
namespace R210.Actual
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

def blockMass {ι κ:Type*} [Fintype ι] [DecidableEq κ] (q:ι→κ) (a:ι→ℝ) (k:κ):ℝ:=
  ∑ j∈univ.filter (fun j=>q j=k),a j

/-- Elementary but actual finite pair regrouping, after geometric separation
has supplied the bounded number of neighboring blocks. -/
theorem finite_block_pair_sum {ι κ:Type*} [Fintype ι] [Fintype κ]
    (q:ι→κ) (a:ι→ℝ) (ha:∀ j,0≤a j) (near:κ→κ→Prop) [DecidableRel near]
    (hSym:∀ k l,near k l↔near l k) {B:ℝ}
    (hB:∀ k,((univ.filter (near k)).card:ℝ)≤B):
    (∑ ij:ι×ι,if near (q ij.1) (q ij.2) then a ij.1*a ij.2 else 0)≤
      B*∑ k,blockMass q a k^2:=by
  let A:=blockMass q a
  have hA:∀ k,0≤A k:=fun k=>sum_nonneg fun j _=>ha j
  have hE:(∑ kl:κ×κ,if near kl.1 kl.2 then A kl.1*A kl.2 else 0) =
      (∑ ij:ι×ι,if near (q ij.1) (q ij.2) then a ij.1*a ij.2 else 0):=by
    let r:ι×ι→κ×κ:=fun ij=>(q ij.1,q ij.2)
    rw [←sum_fiberwise (g:=r) (s:=univ) (f:=fun ij:ι×ι=>if near (q ij.1) (q ij.2) then a ij.1*a ij.2 else 0)]
    apply sum_congr rfl
    intro kl hkl
    have HF:univ.filter (fun ij:ι×ι=>r ij=kl)=(univ.filter (fun i=>q i=kl.1))×ˢ(univ.filter (fun j=>q j=kl.2)):=by
      ext ij;cases kl;simp [r,Prod.mk.injEq]
    rw [HF]
    by_cases H:near kl.1 kl.2
    · rw [if_pos H]
      unfold A blockMass
      rw [sum_product,sum_mul]
      apply sum_congr rfl
      intro i hi
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [(mem_filter.mp hi).2,(mem_filter.mp hj).2,if_pos H]
    · rw [if_neg H]
      symm
      apply sum_eq_zero
      intro ij hij
      obtain ⟨hi,hj⟩:=mem_product.mp hij
      rw [(mem_filter.mp hi).2,(mem_filter.mp hj).2,if_neg H]
  rw [←hE]
  have Hquad:∀ k l,A k*A l≤(A k^2+A l^2)/2:=by intro k l;nlinarith [sq_nonneg (A k-A l)]
  have HE:(∑ kl:κ×κ,if near kl.1 kl.2 then (A kl.1^2+A kl.2^2)/2 else 0)=
      ∑ k,(A k)^2*((univ.filter (near k)).card:ℝ):=by
    simp_rw [show ∀ kl:κ×κ, (if near kl.1 kl.2 then (A kl.1^2+A kl.2^2)/2 else 0)=
      ((if near kl.1 kl.2 then A kl.1^2 else 0)+(if near kl.1 kl.2 then A kl.2^2 else 0))/2 by intro kl;split_ifs <;> ring,←sum_div,sum_add_distrib]
    have H1:(∑ kl:κ×κ,if near kl.1 kl.2 then A kl.1^2 else 0)=∑ k,A k^2*((univ.filter (near k)).card:ℝ):=by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl;intro k hk
      change (∑ l,if near k l then A k^2 else 0)=_
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    have H2:(∑ kl:κ×κ,if near kl.1 kl.2 then A kl.2^2 else 0)=∑ k,A k^2*((univ.filter (near k)).card:ℝ):=by
      rw [Fintype.sum_prod_type,sum_comm]
      apply sum_congr rfl;intro l hl
      change (∑ k,if near k l then A l^2 else 0)=_
      simp_rw [hSym _ l]
      rw [←sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    rw [H1,H2];ring
  calc
    _≤∑ kl:κ×κ,if near kl.1 kl.2 then (A kl.1^2+A kl.2^2)/2 else 0:=by
      apply sum_le_sum;intro kl hkl;split_ifs;exact Hquad _ _;rfl
    _=∑ k,A k^2*((univ.filter (near k)).card:ℝ):=HE
    _≤_:=by rw [mul_sum];apply sum_le_sum;intro k hk;exact (mul_le_mul_of_nonneg_left (hB k) (sq_nonneg _)).trans_eq (mul_comm _ _)

end
end R210.Actual
