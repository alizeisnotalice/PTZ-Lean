import R339.CSWZWeightedBinPair
namespace R339.CSWZ
open R339.Actual Finset Filter
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 5000000

lemma dyScale_mul_nat (a j:ℕ):dyScale (a*j)=(dyScale j)^a:=by
  unfold dyScale
  rw [Nat.mul_comm,pow_mul]

/-- Actual dyadic probability flattening: at a slightly
smaller loss exponent, large L² convolution supplies an
unweighted asymmetric additive energy input on comparable
weight bins, with genuine positive B mass. -/
theorem weighted_dyadic_energy_extract (d:ℕ)(ε:ℝ)(hε:0<ε)(hεSmall:ε<1/4):
    ∃J0:ℕ,∀j≥J0,∀{G:Type*}[AddCommGroup G],∀A B:Finset G,
    A.Nonempty→B.Nonempty→(A.card:ℝ)≤dyScale j^(-(d:ℝ))→(B.card:ℝ)≤dyScale j^(-(d:ℝ))→
    ∀u v:G→ℝ,(∀x∈A,0≤u x)→(∀y∈B,0≤v y)→(∑x∈A,u x=1)→(∑y∈B,v y=1)→
    dyScale j^ε*finiteL2 A u≤finiteL2 (A+B) (finiteConv A B u v)→
    ∃A'⊆A,∃B'⊆B,A'.Nonempty∧B'.Nonempty∧∃a b:ℝ,0<a∧0<b∧
      (∀x∈A',a≤u x∧u x≤2*a)∧(∀y∈B',b≤v y∧v y≤2*b)∧
      dyScale j^(2*ε)≤∑y∈B',v y∧
      dyScale j^(5*ε)*(A'.card:ℝ)*(B'.card:ℝ)^2≤Finset.addEnergy A' B':=by
  have hL:∀ᶠ j:ℕ in atTop,2*(2*((d:ℝ)+1)*(j:ℝ)+1)*dyScale j^(ε/2)<1:=
    (dyScale_linear_decay d (show 0<ε/2 by linarith)).eventually (gt_mem_nhds (by norm_num:0<(1:ℝ)))
  have hSm:∀ᶠ j:ℕ in atTop,dyScale j^ε<1/16:=(dyScale_pos_power_zero hε).eventually (gt_mem_nhds (by norm_num:0<(1/16:ℝ)))
  obtain ⟨J,hJ⟩:=eventually_atTop.mp (hL.and hSm)
  refine ⟨max J 1,?_⟩
  intro j hj G _ A B hA hB hAc hBc u v hu hv hm hn hLarge
  have hj1:0<j:=(show 0 < max J 1 from by omega).trans_le hj
  have hJj:J≤j:=(le_max_left _ _).trans hj
  let δ:=dyScale j
  let K:=2*(d+1)*j
  let τ:=δ^ε
  let r:=τ/((K+1:ℕ):ℝ)^2
  have hδ:0<δ:=dyScale_pos _
  have hδ1:δ<1:=by unfold δ dyScale;exact pow_lt_one₀ (by norm_num) (by norm_num) hj1.ne'
  have hτ:0<τ:=Real.rpow_pos_of_pos hδ _
  have hD:0<((K+1:ℕ):ℝ)^2:=by positivity
  have hSmall' : ((K+1:ℕ):ℝ)*δ^(ε/2)≤1:=by
    have H:2*((K+1:ℕ):ℝ)*δ^(ε/2)<1:=by
      unfold K δ
      push_cast
      exact (hJ j hJj).1
    linarith
  have hSmall:((K+1:ℕ):ℝ)^2*δ^ε≤1:=by
    have H:=pow_le_pow_left₀ (by positivity:0≤((K+1:ℕ):ℝ)*δ^(ε/2)) hSmall' 2
    rw [mul_pow,←Real.rpow_mul_natCast hδ.le] at H
    norm_num only [Nat.cast_ofNat,one_pow] at H
    rwa [show ε/2*2=ε by ring] at H
  have hr:δ^(2*ε)≤r:=by
    unfold r τ
    apply (le_div_iff₀ hD).mpr
    rw [show 2*ε=ε+ε by ring,Real.rpow_add hδ]
    nlinarith [mul_le_mul_of_nonneg_left hSmall (Real.rpow_nonneg hδ.le ε)]
  have hStrict0:δ<δ^(2*ε):=by
    conv_lhs=>rw [←Real.rpow_one δ]
    exact Real.rpow_lt_rpow_of_exponent_gt hδ hδ1 (by linarith : 2*ε<1)
  have hStrict:δ<r:=hStrict0.trans_le hr
  have hK:dyScale K=δ^((2*(d+1):ℕ):ℝ):=by
    unfold K δ
    rw [dyScale_mul_nat,Real.rpow_natCast]
  have hTail (C:ℕ)(hC:(C:ℝ)≤δ^(-(d:ℝ))):dyScale K*(C:ℝ)≤δ^2:=by
    rw [hK]
    calc
      _≤δ^((2*(d+1):ℕ):ℝ)*δ^(-(d:ℝ)):=mul_le_mul_of_nonneg_left hC (Real.rpow_nonneg hδ.le _)
      _=δ^(((2*(d+1):ℕ):ℝ)-(d:ℝ)):=by rw [←Real.rpow_add hδ];congr 1 <;> ring
      _≤δ^(2:ℝ):=Real.rpow_le_rpow_of_exponent_ge hδ hδ1.le (by push_cast;linarith [show 0≤(d:ℝ) by positivity])
      _=δ^2:=Real.rpow_natCast δ 2
  have hTailA:Real.sqrt (dyScale K)*Real.sqrt (A.card:ℝ)<r:=by
    refine lt_of_le_of_lt ?_ hStrict
    apply (sq_le_sq₀ (by positivity) hδ.le).mp
    rw [mul_pow,Real.sq_sqrt (dyScale_pos K).le,Real.sq_sqrt (Nat.cast_nonneg _)]
    exact hTail A.card hAc
  have hTailB:(B.card:ℝ)*dyScale K<r:=by
    rw [mul_comm]
    have H:δ^2≤δ:=by nlinarith
    exact (hTail B.card hBc).trans_lt (H.trans_lt hStrict)
  obtain ⟨A',hA',B',hB',hAn,hBn,a,b,ha,hb,hua,hvb,hMass,hConv⟩:=
    finite_weighted_bin_pair A B hA hB u v hu hv hm hn K τ hτ hLarge hTailA hTailB
  have hE:=comparable_weight_energy A' B' u v ha hb (show 0≤r by unfold r;positivity) hua hvb hConv
  have hLow:δ^(5*ε)≤r^2/16:=by
    have H:=pow_le_pow_left₀ (Real.rpow_nonneg hδ.le _) hr 2
    rw [←Real.rpow_mul_natCast hδ.le] at H
    have hSm':δ^ε≤(1/16:ℝ):=(hJ j hJj).2.le
    have HH:δ^(5*ε)=δ^(2*ε*2)*δ^ε:=by rw [←Real.rpow_add hδ];congr 1 <;> ring
    rw [HH]
    norm_num only [Nat.cast_ofNat] at H
    exact (mul_le_mul H hSm' (Real.rpow_nonneg hδ.le ε) (sq_nonneg _)).trans_eq (by ring)
  exact ⟨A',hA',B',hB',hAn,hBn,a,b,ha,hb,hua,hvb,hr.trans hMass,
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hLow (Nat.cast_nonneg _)) (sq_nonneg _)).trans hE⟩

end
end R339.CSWZ
