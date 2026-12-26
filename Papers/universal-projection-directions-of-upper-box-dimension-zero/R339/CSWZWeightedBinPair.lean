import R339.CSWZConvolutionEnergy
import R339.CSWZBSGAsymptotic
namespace R339.CSWZ
open R339.Actual Finset Set Filter
open scoped Classical BigOperators Pointwise
noncomputable section
set_option maxHeartbeats 6000000
local instance (priority:=2000) cswzBinNatDecidableEq:DecidableEq ℕ:=Classical.decEq _

lemma finiteL2_support_eq {I:Type*}{S T:Finset I}(h:S⊆T)(w:I→ℝ)(hz:∀x∈T,x∉S→w x=0):
    finiteL2 T w=finiteL2 S w:=by
  unfold finiteL2 finiteL2Square
  rw [←Finset.sum_subset h (fun x hx hn=>by rw [hz x hx hn];norm_num)]
lemma finiteL2_subset_le {I:Type*}{S T:Finset I}(h:S⊆T)(w:I→ℝ):
    finiteL2 S w≤finiteL2 T w:=by
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _=>sq_nonneg _)

lemma finiteConv_split_first {G I:Type*}[AddCommGroup G](A B:Finset G)(u v:G→ℝ)(T:Finset I)(f:G→I)
    (hf:∀x∈A,f x∈T)(z:G):
    (∑i∈T,finiteConv (A.filter (fun x=>f x=i)) B u v z)=finiteConv A B u v z:=by
  unfold finiteConv
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b hb
  simp only [Finset.mem_filter]
  by_cases h:z-b∈A
  · simp [h,Finset.sum_ite_eq',hf _ h]
  · simp [h]

lemma finiteConv_split_second {G I:Type*}[AddCommGroup G](A B:Finset G)(u v:G→ℝ)(T:Finset I)(f:G→I)
    (hf:∀x∈B,f x∈T)(z:G):
    (∑i∈T,finiteConv A (B.filter (fun x=>f x=i)) u v z)=finiteConv A B u v z:=by
  unfold finiteConv
  exact Finset.sum_fiberwise_of_maps_to hf _

lemma finiteConv_bin_sum_norm {G I J:Type*}[AddCommGroup G](A B:Finset G)(u v:G→ℝ)(T:Finset I)(S:Finset J)
    (f:G→I)(g:G→J)(hf:∀x∈A,f x∈T)(hg:∀x∈B,g x∈S):
    finiteL2 (A+B) (finiteConv A B u v)≤
      ∑p∈T×ˢS,finiteL2 ((A.filter fun x=>f x=p.1)+(B.filter fun y=>g y=p.2))
        (finiteConv (A.filter fun x=>f x=p.1) (B.filter fun y=>g y=p.2) u v):=by
  let W:=fun p:I×J=>finiteConv (A.filter fun x=>f x=p.1) (B.filter fun y=>g y=p.2) u v
  have he:finiteConv A B u v=fun z=>∑p∈T×ˢS,W p z:=by
    funext z
    rw [Finset.sum_product]
    calc
      _=∑i∈T,finiteConv (A.filter fun x=>f x=i) B u v z:=(finiteConv_split_first A B u v T f hf z).symm
      _=_:=by apply Finset.sum_congr rfl;intro i hi;exact (finiteConv_split_second _ _ _ _ _ _ hg z).symm
  rw [he]
  refine (finiteL2_sum (A+B) (T×ˢS) W).trans_eq ?_
  apply Finset.sum_congr rfl
  intro p hp
  exact finiteL2_support_eq (Finset.add_subset_add (Finset.filter_subset _ _) (Finset.filter_subset _ _)) _
    (fun z hz h=>finiteConv_unsupported _ _ _ _ h)

lemma finiteL2_mass_lower {I:Type*}(A:Finset I)(hA:A.Nonempty)(u:I→ℝ)(hMass:∑x∈A,u x=1):
    1≤Real.sqrt (A.card:ℝ)*finiteL2 A u:=by
  have H:=Finset.sum_mul_sq_le_sq_mul_sq A (fun _=>1) u
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,hMass] at H
  have hS:0≤Real.sqrt (A.card:ℝ)*finiteL2 A u:=mul_nonneg (Real.sqrt_nonneg _) (finiteL2_nonneg _ _)
  apply (sq_le_sq₀ (by norm_num:0≤(1:ℝ)) hS).mp
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),finiteL2_sq]
  simpa [finiteL2Square] using H

def massBucketIndex (K:ℕ)(w:ℝ):ℕ:=
  (insert 0 ((Finset.range (K+1)).filter fun i=>w≤dyScale i)).max' (by simp)
lemma massBucketIndex_le (K:ℕ)(w:ℝ):massBucketIndex K w≤K:=by
  unfold massBucketIndex
  have H:=Finset.max'_mem (insert 0 ((Finset.range (K+1)).filter fun i=>w≤dyScale i)) (by simp)
  rcases Finset.mem_insert.mp H with h|h
  · omega
  · exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp h).1)
lemma massBucketIndex_upper (K:ℕ)(w:ℝ)(hw:w≤1):w≤dyScale (massBucketIndex K w):=by
  unfold massBucketIndex
  have H:=Finset.max'_mem (insert 0 ((Finset.range (K+1)).filter fun i=>w≤dyScale i)) (by simp)
  rcases Finset.mem_insert.mp H with h|h
  · rw [h]
    simpa [dyScale] using hw
  · exact (Finset.mem_filter.mp h).2
lemma massBucketIndex_lower (K:ℕ)(w:ℝ)(hi:massBucketIndex K w<K):
    dyScale (massBucketIndex K w+1)<w:=by
  by_contra! H
  have hMem:massBucketIndex K w+1∈insert 0 ((Finset.range (K+1)).filter fun i=>w≤dyScale i):=
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),H⟩)
  have HH:=Finset.le_max' _ _ hMem
  change massBucketIndex K w + 1 ≤ massBucketIndex K w at HH
  omega

lemma finiteL2_tail_bound {I:Type*}(A:Finset I)(u:I→ℝ)(hU:∀x∈A,0≤u x)(hMass:∑x∈A,u x=1)
    (S:Finset I)(hS:S⊆A)(a:ℝ)(ha:0≤a)(hTail:∀x∈S,u x≤a):
    finiteL2 S u≤Real.sqrt a:=by
  have hSum:∑x∈S,u x≤1:=(Finset.sum_le_sum_of_subset_of_nonneg hS (fun x hx _=>hU x hx)).trans_eq hMass
  apply Real.sqrt_le_sqrt
  unfold finiteL2Square
  calc
    _≤∑x∈S,a*u x:=Finset.sum_le_sum fun x hx=>by rw [pow_two];exact mul_le_mul_of_nonneg_right (hTail x hx) (hU x (hS hx))
    _=a*(∑x∈S,u x):=by rw [Finset.mul_sum]
    _≤a:=by simpa using mul_le_mul_of_nonneg_left hSum ha

/-- True finite weighted bin extraction. A large convolution
cannot be supplied by small-weight tails. On the retained true
dyadic bins, weights are mutually factor-two comparable and
B mass is explicitly controlled. -/
theorem finite_weighted_bin_pair {G:Type*}[AddCommGroup G](A B:Finset G)(hA:A.Nonempty)(hB:B.Nonempty)
    (u v:G→ℝ)(hu:∀x∈A,0≤u x)(hv:∀y∈B,0≤v y)(hm:∑x∈A,u x=1)(hn:∑y∈B,v y=1)
    (K:ℕ)(τ:ℝ)(hτ:0<τ)
    (hLarge:τ*finiteL2 A u≤finiteL2 (A+B) (finiteConv A B u v))
    (hTailA:Real.sqrt (dyScale K)*Real.sqrt (A.card:ℝ)<τ/((K+1:ℕ):ℝ)^2)
    (hTailB:(B.card:ℝ)*dyScale K<τ/((K+1:ℕ):ℝ)^2):
    ∃A'⊆A,∃B'⊆B, A'.Nonempty∧B'.Nonempty∧∃a b:ℝ,0<a∧0<b∧
      (∀x∈A',a≤u x∧u x≤2*a)∧(∀y∈B',b≤v y∧v y≤2*b)∧
      τ/((K+1:ℕ):ℝ)^2≤∑y∈B',v y∧
      (τ/((K+1:ℕ):ℝ)^2)*finiteL2 A' u*(∑y∈B',v y)≤finiteL2 (A'+B') (finiteConv A' B' u v):=by
  let f:=fun x:G=>massBucketIndex K (u x)
  let g:=fun y:G=>massBucketIndex K (v y)
  let T:=Finset.range (K+1)
  let A0:=fun i=>A.filter (fun x=>f x=i)
  let B0:=fun j=>B.filter (fun y=>g y=j)
  let V:=fun p:ℕ×ℕ=>finiteL2 (A0 p.1+B0 p.2) (finiteConv (A0 p.1) (B0 p.2) u v)
  let r:=τ/((K+1:ℕ):ℝ)^2
  have hr:0<r:=by unfold r;positivity
  have hT:T.Nonempty:=⟨0,Finset.mem_range.mpr (by omega)⟩
  have hTT:(T×ˢT).Nonempty:=hT.product hT
  obtain ⟨p,hp,hMax⟩:=Finset.exists_max_image (T×ˢT) V hTT
  have hSum:=finiteConv_bin_sum_norm A B u v T T f g
    (fun x hx=>Finset.mem_range.mpr (Nat.lt_succ_of_le (massBucketIndex_le K _)))
    (fun y hy=>Finset.mem_range.mpr (Nat.lt_succ_of_le (massBucketIndex_le K _)))
  have hPair:r*finiteL2 A u≤V p:=by
    have HH:τ*finiteL2 A u≤((K+1:ℕ):ℝ)^2*V p:=by
      refine hLarge.trans (hSum.trans ?_)
      change (∑p∈T×ˢT,V p)≤_
      calc
        _≤∑q∈T×ˢT,V p:=Finset.sum_le_sum fun q hq=>hMax q hq
        _=_:=by simp [T,Finset.card_product,pow_two]
    unfold r
    have hD:0<((K+1:ℕ):ℝ)^2:=by positivity
    apply le_of_mul_le_mul_right _ hD
    have he:τ/((K+1:ℕ):ℝ)^2*finiteL2 A u*((K+1:ℕ):ℝ)^2=τ*finiteL2 A u:=by field_simp
    rw [he]
    linarith
  have hA0:A0 p.1⊆A:=Finset.filter_subset _ _
  have hB0:B0 p.2⊆B:=Finset.filter_subset _ _
  have hAL2:finiteL2 (A0 p.1) u≤finiteL2 A u:=finiteL2_subset_le hA0 u
  have hBmass:∑y∈B0 p.2,v y≤1:=(Finset.sum_le_sum_of_subset_of_nonneg hB0 (fun y hy _=>hv y hy)).trans_eq hn
  have hBN:0≤∑y∈B0 p.2,v y:=Finset.sum_nonneg fun y hy=>hv y (hB0 hy)
  have hY:=finite_young_21 (A0 p.1) (B0 p.2) u v (fun y hy=>hv y (hB0 hy))
  have hMassLow:=finiteL2_mass_lower A hA u hm
  have huPos:0<finiteL2 A u:=by
    apply lt_of_not_ge
    intro H
    have HH:=mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg (A.card:ℝ)) H
    linarith
  have hBA:r≤∑y∈B0 p.2,v y:=by
    apply le_of_mul_le_mul_right _ huPos
    exact hPair.trans (hY.trans ((mul_le_mul_of_nonneg_right hAL2 hBN).trans_eq (mul_comm _ _)))
  have hApos:0<finiteL2 (A0 p.1) u:=by
    have HH:0<V p:=(mul_pos hr huPos).trans_le hPair
    have H0:0<finiteL2 (A0 p.1) u*(∑y∈B0 p.2,v y):=HH.trans_le hY
    exact pos_of_mul_pos_left H0 hBN
  have hAn:(A0 p.1).Nonempty:=by
    apply Finset.card_pos.mp
    apply Nat.pos_of_ne_zero
    intro H
    rw [Finset.card_eq_zero.mp H] at hApos
    simp [finiteL2,finiteL2Square] at hApos
  have hBn:(B0 p.2).Nonempty:=by
    apply Finset.card_pos.mp
    apply Nat.pos_of_ne_zero
    intro H
    rw [Finset.card_eq_zero.mp H,Finset.sum_empty] at hBA
    linarith
  have hu1:∀x∈A,u x≤1:=fun x hx=>(Finset.single_le_sum hu hx).trans_eq hm
  have hv1:∀x∈B,v x≤1:=fun x hx=>(Finset.single_le_sum hv hx).trans_eq hn
  have hp1 : p.1 < K := by
    have hLe:p.1≤K:=Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hp).1)
    apply lt_of_not_ge
    intro hGE
    have he:p.1=K:=by omega
    have hTail:∀x∈A0 p.1,u x≤dyScale K:=by
      intro x hx
      have heq:f x=K:=(Finset.mem_filter.mp hx).2.trans he
      have HH:=massBucketIndex_upper K (u x) (hu1 x (hA0 hx))
      change u x≤dyScale (f x) at HH
      rwa [heq] at HH
    have hL2:=finiteL2_tail_bound A u hu hm (A0 p.1) hA0 (dyScale K) (dyScale_pos K).le hTail
    have hV:V p≤Real.sqrt (dyScale K):=hY.trans ((mul_le_mul hL2 hBmass hBN (Real.sqrt_nonneg _)).trans_eq (mul_one _))
    have H1:r*finiteL2 A u*Real.sqrt (A.card:ℝ)≤Real.sqrt (dyScale K)*Real.sqrt (A.card:ℝ):=
      mul_le_mul_of_nonneg_right (hPair.trans hV) (Real.sqrt_nonneg _)
    have H2:r≤r*finiteL2 A u*Real.sqrt (A.card:ℝ):=by nlinarith [mul_le_mul_of_nonneg_left hMassLow hr.le]
    exact (not_lt_of_ge (H2.trans H1)) hTailA
  have hp2 : p.2 < K := by
    have hLe:p.2≤K:=Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_product.mp hp).2)
    apply lt_of_not_ge
    intro hGE
    have he:p.2=K:=by omega
    have hTail:∀y∈B0 p.2,v y≤dyScale K:=by
      intro y hy
      have heq:g y=K:=(Finset.mem_filter.mp hy).2.trans he
      have HH:=massBucketIndex_upper K (v y) (hv1 y (hB0 hy))
      change v y≤dyScale (g y) at HH
      rwa [heq] at HH
    have H':∑y∈B0 p.2,v y≤(B.card:ℝ)*dyScale K:=by
      calc
        _≤∑y∈B0 p.2,dyScale K:=Finset.sum_le_sum hTail
        _=((B0 p.2).card:ℝ)*dyScale K:=by simp
        _≤_:=mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hB0) (dyScale_pos K).le
    exact (not_lt_of_ge (hBA.trans H')) hTailB
  let a:=dyScale (p.1+1)
  let b:=dyScale (p.2+1)
  refine ⟨A0 p.1,hA0,B0 p.2,hB0,hAn,hBn,a,b,dyScale_pos _,dyScale_pos _,?_,?_,hBA,?_⟩
  · intro x hx
    have he:f x=p.1:=(Finset.mem_filter.mp hx).2
    have H1:=massBucketIndex_lower K (u x) (by change f x<K;rw [he];exact hp1)
    have H2:=massBucketIndex_upper K (u x) (hu1 x (hA0 hx))
    change dyScale (f x+1)<u x at H1
    change u x≤dyScale (f x) at H2
    rw [he] at H1 H2
    exact ⟨H1.le,by rwa [dyScale_succ_eq] at H2⟩
  · intro y hy
    have he:g y=p.2:=(Finset.mem_filter.mp hy).2
    have H1:=massBucketIndex_lower K (v y) (by change g y<K;rw [he];exact hp2)
    have H2:=massBucketIndex_upper K (v y) (hv1 y (hB0 hy))
    change dyScale (g y+1)<v y at H1
    change v y≤dyScale (g y) at H2
    rw [he] at H1 H2
    exact ⟨H1.le,by rwa [dyScale_succ_eq] at H2⟩
  · exact (mul_le_mul (mul_le_mul_of_nonneg_left hAL2 hr.le) hBmass hBN (mul_nonneg hr.le (finiteL2_nonneg _ _))).trans (by simpa using hPair)

end
end R339.CSWZ
