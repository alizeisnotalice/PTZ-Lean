import Mathlib
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 3500000

def shannon {I:Type*}(S:Finset I)(w:I→ℝ):ℝ:=∑x∈S,Real.negMulLog (w x)
def pushWeight {I J:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)(y:J):ℝ:=
  ∑x∈S.filter (fun x=>f x=y),w x

lemma pushWeight_nonneg {I J:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)
    (hw:∀x∈S,0≤w x)(y:J):0≤pushWeight S w f y:=
  Finset.sum_nonneg fun x hx=>hw x (Finset.mem_filter.mp hx).1
lemma pushWeight_sum {I J:Type*}(S:Finset I)(w:I→ℝ)(f:I→J):
    ∑y∈S.image f,pushWeight S w f y=∑x∈S,w x:=Finset.sum_fiberwise_of_maps_to (fun x hx=>Finset.mem_image_of_mem _ hx) w
lemma pushWeight_eq_zero_fiber {I J:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)
    (hw:∀x∈S,0≤w x){y:J}(h:pushWeight S w f y=0):
    ∀x∈S.filter (fun x=>f x=y),w x=0:=by
  intro x hx
  apply le_antisymm _ (hw x (Finset.mem_filter.mp hx).1)
  have H:=Finset.single_le_sum (f:=w) (fun a ha=>hw a (Finset.mem_filter.mp ha).1) hx
  exact H.trans_eq h

lemma shannon_nonneg {I:Type*}(S:Finset I)(w:I→ℝ)(hw:∀x∈S,0≤w x)(hs:∑x∈S,w x=1):0≤shannon S w:=by
  unfold shannon
  apply Finset.sum_nonneg
  intro x hx
  have H:w x≤1:=(Finset.single_le_sum hw hx).trans_eq hs
  exact Real.negMulLog_nonneg (hw x hx) H

lemma shannon_uniform {I:Type*}(S:Finset I)(hS:S.Nonempty):
    shannon S (fun _=>1/(S.card:ℝ))=Real.log S.card:=by
  have hC:0<(S.card:ℝ):=by exact_mod_cast hS.card_pos
  unfold shannon
  rw [Finset.sum_const,nsmul_eq_mul,Real.negMulLog_eq_neg]
  dsimp
  rw [Real.log_div (by norm_num: (1:ℝ)≠0) hC.ne',Real.log_one,zero_sub]
  field_simp

theorem shannon_support_bound {I:Type*}(S:Finset I)(hS:S.Nonempty)(w:I→ℝ)
    (hw:∀x∈S,0≤w x)(hs:∑x∈S,w x=1):
    shannon S w≤Real.log S.card:=by
  have hC:0<(S.card:ℝ):=by exact_mod_cast hS.card_pos
  have H:=Real.concaveOn_negMulLog.le_map_sum (t:=S) (w:=fun _=>1/(S.card:ℝ))
    (fun _ _=>by positivity) (by simp [nsmul_eq_mul,hC.ne']) (fun x hx=>hw x hx)
  have hSum:(∑x∈S,(1/(S.card:ℝ))*w x)=1/(S.card:ℝ):=by rw [←Finset.mul_sum,hs,mul_one]
  have hH: (1/(S.card:ℝ))*shannon S w≤Real.negMulLog (1/(S.card:ℝ)):=by
    unfold shannon
    rw [Finset.mul_sum]
    simpa only [smul_eq_mul,hSum] using H
  have hB:Real.negMulLog (1/(S.card:ℝ))=1/(S.card:ℝ)*Real.log S.card:=by
    rw [Real.negMulLog_eq_neg]
    dsimp
    rw [Real.log_div (by norm_num: (1:ℝ)≠0) hC.ne',Real.log_one,zero_sub]
    ring
  exact le_of_mul_le_mul_left (hH.trans_eq hB) (by positivity)

lemma finite_entropy_fiber {I J:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)
    (hw:∀x∈S,0≤w x)(y:J):
    shannon (S.filter fun x=>f x=y) w=
      Real.negMulLog (pushWeight S w f y)+pushWeight S w f y*
        shannon (S.filter fun x=>f x=y) (fun x=>w x/pushWeight S w f y):=by
  let T:=S.filter fun x=>f x=y
  let c:=pushWeight S w f y
  have hc:0≤c:=pushWeight_nonneg S w f hw y
  by_cases h:c=0
  · have hZero:∀x∈T,w x=0:=pushWeight_eq_zero_fiber S w f hw h
    change shannon T w=Real.negMulLog c+c*shannon T (fun x=>w x/c)
    rw [h]
    simp only [zero_mul,Real.negMulLog_zero,add_zero]
    unfold shannon
    exact Finset.sum_eq_zero fun x hx=>by simp [hZero x hx]
  · have hc':0<c:=lt_of_le_of_ne hc (Ne.symm h)
    have hSum:∑x∈T,w x/c=1:=by rw [←Finset.sum_div];change c/c=1;exact div_self h
    have hEq:∀x∈T,Real.negMulLog (w x)=(w x/c)*Real.negMulLog c+c*Real.negMulLog (w x/c):=by
      intro x hx
      rw [←Real.negMulLog_mul c (w x/c)]
      congr 1
      field_simp
    change ∑x∈T,Real.negMulLog (w x)=Real.negMulLog c+c*(∑x∈T,Real.negMulLog (w x/c))
    rw [Finset.sum_congr rfl hEq,Finset.sum_add_distrib,←Finset.sum_mul,←Finset.mul_sum,hSum,one_mul]

/-- Exact Shannon chain rule for finite actual pushforward weights,
including zero-mass fibers. No entropy monotonicity is assumed. -/
theorem shannon_chain {I J:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)(hw:∀x∈S,0≤w x):
    shannon S w=shannon (S.image f) (pushWeight S w f)+
      ∑y∈S.image f,pushWeight S w f y*shannon (S.filter fun x=>f x=y) (fun x=>w x/pushWeight S w f y):=by
  unfold shannon
  rw [←Finset.sum_fiberwise_of_maps_to (fun x hx=>Finset.mem_image_of_mem f hx)]
  simp_rw [show ∀y:J,(∑x∈S.filter (fun x=>f x=y),Real.negMulLog (w x))=Real.negMulLog (pushWeight S w f y)+pushWeight S w f y*∑x∈S.filter (fun x=>f x=y),Real.negMulLog (w x/pushWeight S w f y) from finite_entropy_fiber S w f hw,Finset.sum_add_distrib]

lemma shannon_conditional_nonneg {I J:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)(hw:∀x∈S,0≤w x)(y:J):
    0≤pushWeight S w f y*shannon (S.filter fun x=>f x=y) (fun x=>w x/pushWeight S w f y):=by
  let c:=pushWeight S w f y
  have hc:0≤c:=pushWeight_nonneg S w f hw y
  by_cases h:c=0
  · change 0≤c*_
    simp [h]
  · apply mul_nonneg hc
    apply shannon_nonneg
    · intro x hx
      exact div_nonneg (hw x (Finset.mem_filter.mp hx).1) hc
    · rw [←Finset.sum_div]
      exact div_self h

theorem shannon_push_le {I J:Type*}(S:Finset I)(w:I→ℝ)(f:I→J)(hw:∀x∈S,0≤w x):
    shannon (S.image f) (pushWeight S w f)≤shannon S w:=by
  rw [shannon_chain S w f hw]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun y _=>shannon_conditional_nonneg S w f hw y)

theorem shannon_mixture_concave {I J:Type*}(S:Finset I)(T:Finset J)(w:I→J→ℝ)(p:I→ℝ)
    (hp:∀i∈S,0≤p i)(hSum:∑i∈S,p i=1)(hw:∀i∈S,∀j∈T,0≤w i j):
    (∑i∈S,p i*shannon T (w i))≤shannon T (fun j=>∑i∈S,p i*w i j):=by
  unfold shannon
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j hj
  simpa only [smul_eq_mul] using Real.concaveOn_negMulLog.le_map_sum (t:=S) hp hSum (fun i hi=>hw i hi j hj)
end
end R339.CSWZ
