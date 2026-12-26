import R339.CSWZFiniteConvolution
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
set_option maxHeartbeats 4000000

lemma sumRep_card_exact {G:Type*}[AddCommGroup G](A B:Finset G)(z:G):
    ((A×ˢB).filter fun p=>p.1+p.2=z).card=(B.filter fun b=>z-b∈A).card:=by
  let S:=(A×ˢB).filter fun p=>p.1+p.2=z
  have h:S.image Prod.snd=B.filter fun b=>z-b∈A:=by
    ext b
    constructor
    · intro hb
      obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hb
      obtain ⟨hpAB,he⟩:=Finset.mem_filter.mp hp
      have H:z-p.2=p.1:=by rw [←he,add_sub_cancel_right]
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hpAB).2,H.symm ▸ (Finset.mem_product.mp hpAB).1⟩
    · intro hb
      obtain ⟨hbB,hbA⟩:=Finset.mem_filter.mp hb
      exact Finset.mem_image.mpr ⟨(z-b,b),Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hbA,hbB⟩,sub_add_cancel _ _⟩,rfl⟩
  have hI:Set.InjOn (Prod.snd:G×G→G) S:=by
    intro p hp q hq he
    refine Prod.ext ?_ he
    have h1:p.1+p.2=z:=(Finset.mem_filter.mp hp).2
    have h2:q.1+q.2=z:=(Finset.mem_filter.mp hq).2
    rw [he,←h2] at h1
    exact add_right_cancel h1
  rw [←h,Finset.card_image_of_injOn hI]
lemma indicator_conv_energy {G:Type*}[AddCommGroup G](A B:Finset G):
    finiteL2Square (A+B) (finiteConv A B (fun _=>1) (fun _=>1))=(Finset.addEnergy A B:ℝ):=by
  rw [Finset.addEnergy_eq_sum_sq',Nat.cast_sum]
  unfold finiteL2Square
  apply Finset.sum_congr rfl
  intro z hz
  rw [finiteConv_card_bound,sumRep_card_exact]
  push_cast
  rfl

lemma finiteL2Square_const_le {I:Type*}(A:Finset I)(u:I→ℝ){a:ℝ}(ha:0≤a)(hu:∀x∈A,a≤u x):
    a^2*(A.card:ℝ)≤finiteL2Square A u:=by
  unfold finiteL2Square
  calc
    _=∑x∈A,a^2:=by simp;ring
    _≤_:=Finset.sum_le_sum fun x hx=>pow_le_pow_left₀ ha (hu x hx) _
lemma finiteConv_weight_upper {G:Type*}[AddCommGroup G](A B:Finset G)(u v:G→ℝ){a b:ℝ}
    (ha:0≤a)(hb:0≤b)(hu:∀x∈A,0≤u x∧u x≤a)(hv:∀y∈B,0≤v y∧v y≤b):
    ∀z,finiteConv A B u v z≤a*b*finiteConv A B (fun _=>1) (fun _=>1) z:=by
  intro z
  unfold finiteConv
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y hy
  by_cases h:z-y∈A
  · simp [h]
    exact mul_le_mul (hu _ h).2 (hv y hy).2 (hv y hy).1 ha
  · simp [h]

/-- Actual comparison converts dyadically comparable density
convolution failure into the unweighted asymmetric energy lower
bound, keeping true BSG subsets rather than assuming equal masses. -/
theorem comparable_weight_energy {G:Type*}[AddCommGroup G](A B:Finset G)(u v:G→ℝ)
    {a b σ:ℝ}(ha:0<a)(hb:0<b)(hσ:0≤σ)
    (hu:∀x∈A,a≤u x∧u x≤2*a)(hv:∀y∈B,b≤v y∧v y≤2*b)
    (hLarge:σ*finiteL2 A u*(∑y∈B,v y)≤finiteL2 (A+B) (finiteConv A B u v)):
    σ^2/16*(A.card:ℝ)*(B.card:ℝ)^2≤Finset.addEnergy A B:=by
  have hU:a^2*A.card≤finiteL2Square A u:=finiteL2Square_const_le A u ha.le fun x hx=>(hu x hx).1
  have hU':a*Real.sqrt (A.card:ℝ)≤finiteL2 A u:=by
    apply (sq_le_sq₀ (by positivity) (finiteL2_nonneg _ _)).mp
    rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),finiteL2_sq]
    exact hU
  have hV:b*(B.card:ℝ)≤∑y∈B,v y:=by
    calc
      _=∑y∈B,b:=by simp;ring
      _≤_:=Finset.sum_le_sum fun y hy=>(hv y hy).1
  have hV0:0≤∑y∈B,v y:=Finset.sum_nonneg fun y hy=>hb.le.trans (hv y hy).1
  have hConv:=finiteConv_weight_upper A B u v (show 0≤2*a by positivity) (show 0≤2*b by positivity)
    (fun x hx=>⟨ha.le.trans (hu x hx).1,(hu x hx).2⟩) (fun y hy=>⟨hb.le.trans (hv y hy).1,(hv y hy).2⟩)
  have hL2:finiteL2 (A+B) (finiteConv A B u v)≤(2*a)*(2*b)*finiteL2 (A+B) (finiteConv A B (fun _=>1) (fun _=>1)):=by
    refine (finiteL2_mono_weight (A+B) _ _ (fun x _=>finiteConv_nonneg A B u v (fun x hx=>ha.le.trans (hu x hx).1) (fun y hy=>hb.le.trans (hv y hy).1) x) (fun x _=>hConv x)).trans_eq ?_
    exact finiteL2_const_mul _ _ _ (by positivity)
  have hLow:σ*(a*Real.sqrt (A.card:ℝ))*(b*(B.card:ℝ))≤finiteL2 (A+B) (finiteConv A B u v):=
    (mul_le_mul (mul_le_mul_of_nonneg_left hU' hσ) hV (by positivity) (mul_nonneg hσ (finiteL2_nonneg _ _))).trans hLarge
  have hSq:(σ*(a*Real.sqrt (A.card:ℝ))*(b*(B.card:ℝ)))^2≤((2*a)*(2*b)*finiteL2 (A+B) (finiteConv A B (fun _=>1) (fun _=>1)))^2:=pow_le_pow_left₀ (by positivity) (hLow.trans hL2) _
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at hSq
  rw [show ((2*a)*(2*b)*finiteL2 (A+B) (finiteConv A B (fun _=>1) (fun _=>1)))^2=((2*a)*(2*b))^2*(finiteL2 (A+B) (finiteConv A B (fun _=>1) (fun _=>1)))^2 by ring,finiteL2_sq,indicator_conv_energy] at hSq
  apply le_of_mul_le_mul_left _ (show 0<16*a^2*b^2 by positivity)
  nlinarith
end
end R339.CSWZ
