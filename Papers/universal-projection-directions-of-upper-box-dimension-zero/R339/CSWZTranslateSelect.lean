import R339.CSWZTranslateGrid
namespace R339.CSWZ
open Set Finset
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 4500000

lemma collision_bad_card {G J:Type*}[AddCommGroup G][DecidableEq G][Fintype J][DecidableEq J][Nonempty J]
    {P:Finset G}(hP:P.Nonempty){m:ℕ}(hm:0 < m)(f:J→G)(hf:Function.Injective f):
    ((Finset.univ.filter (fun ω:Fin m→J=>((m*P.card:ℕ):ℝ)/2≤(translateCollisions P m f ω:ℝ))).card:ℝ)≤
      (Fintype.card J:ℝ)^m*(2*((m*P.card:ℕ):ℝ)/(Fintype.card J:ℝ)):=by
  let U:=Finset.univ.filter (fun ω:Fin m→J=>((m*P.card:ℕ):ℝ)/2≤(translateCollisions P m f ω:ℝ))
  let V:ℝ:=(m*P.card:ℕ)
  let q:ℝ:=Fintype.card J
  have hV:0<V:=by dsimp [V];exact_mod_cast Nat.mul_pos hm hP.card_pos
  have hq:0<q:=by dsimp [q];exact_mod_cast (Fintype.card_pos (α:=J))
  have H:(U.card:ℝ)*(V/2)≤∑ω:Fin m→J,(translateCollisions P m f ω:ℝ):=by
    rw [←nsmul_eq_mul,←Finset.sum_const]
    exact (Finset.sum_le_sum fun ω hω=>(Finset.mem_filter.mp hω).2).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ U) (fun _ _ _=>Nat.cast_nonneg _))
  have hTotal:(∑ω:Fin m→J,(translateCollisions P m f ω:ℝ))≤V^2*q^(m-1):=by
    dsimp [V,q]
    exact_mod_cast translate_total_collisions P m f hf
  have he:q^m*(2*V/q)*(V/2)=V^2*q^(m-1):=by
    conv_lhs=>rw [show m=m-1+1 by omega,pow_succ]
    field_simp [hq.ne']
    ring
  change (U.card:ℝ)≤q^m*(2*V/q)
  apply le_of_mul_le_mul_right _ (by positivity:0<V/2)
  exact (H.trans hTotal).trans_eq he.symm

/-- Simultaneous independent-shift selection with genuine collision
loss and a finite family of nonnegative bounded-sum tests. The total
failure probability is an exact elementary finite count bound. -/
theorem translate_select {G J I:Type*}[AddCommGroup G][DecidableEq G][Fintype J][DecidableEq J][Nonempty J][DecidableEq I]
    (P:Finset G)(hP:P.Nonempty)(m:ℕ)(hm:0 < m)(f:J→G)(hf:Function.Injective f)
    (T:Finset I)(X:I→J→ℝ)(L μ:I→ℝ)(H:ℝ)
    (hL:∀i∈T,0<L i)(hX:∀i∈T,∀j,0≤X i j∧X i j≤L i)
    (hμ:∀i∈T,∑j,X i j≤(Fintype.card J:ℝ)*μ i)
    (hMean:∀i∈T,(m:ℝ)*μ i/L i≤2)
    (hFail:2*((m*P.card:ℕ):ℝ)/(Fintype.card J:ℝ)+(T.card:ℝ)*Real.exp (2*(Real.exp 1-1)-H)<1):
    ∃ω:Fin m→J,((m*P.card:ℕ):ℝ)/2≤(translateUnion P m f ω).card∧∀i∈T,∑l,X i (ω l)<L i*H:=by
  let q:ℝ:=Fintype.card J
  let V:ℝ:=(m*P.card:ℕ)
  let C:=Finset.univ.filter (fun ω:Fin m→J=>V/2≤(translateCollisions P m f ω:ℝ))
  let E:=fun i:I=>Finset.univ.filter (fun ω:Fin m→J=>L i*H≤∑l,X i (ω l))
  let U:=C∪ T.biUnion E
  have hq:0<q:=by dsimp [q];exact_mod_cast (Fintype.card_pos (α:=J))
  have hE:∀i∈T,((E i).card:ℝ)≤q^m*Real.exp (2*(Real.exp 1-1)-H):=by
    intro i hi
    have hTail:=finite_chernoff_small_mean m (X i) (hL i hi) (hX i hi) (hμ i hi) (Y:=L i*H)
    have he:(Real.exp 1-1)*(m:ℝ)*μ i/L i-L i*H/L i≤2*(Real.exp 1-1)-H:=by
      have hA:0≤Real.exp 1-1:=sub_nonneg.mpr (Real.one_le_exp (by norm_num))
      have h1:=mul_le_mul_of_nonneg_left (hMean i hi) hA
      rw [show (Real.exp 1-1)*((m:ℝ)*μ i/L i)=(Real.exp 1-1)*(m:ℝ)*μ i/L i by ring] at h1
      rw [show L i*H/L i=H by field_simp [(hL i hi).ne']]
      linarith
    exact hTail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity))
  have hC: (C.card:ℝ)≤q^m*(2*V/q):=collision_bad_card hP hm f hf
  have hUnion:(U.card:ℝ)≤q^m*(2*V/q+(T.card:ℝ)*Real.exp (2*(Real.exp 1-1)-H)):=by
    calc
      _≤(C.card:ℝ)+∑i∈T,((E i).card:ℝ):=by exact_mod_cast (Finset.card_union_le C (T.biUnion E)).trans (Nat.add_le_add_left Finset.card_biUnion_le _)
      _≤q^m*(2*V/q)+∑i∈T,q^m*Real.exp (2*(Real.exp 1-1)-H):=add_le_add hC (Finset.sum_le_sum hE)
      _=_:=by simp [nsmul_eq_mul];ring
  have hUcard:U.card<Fintype.card (Fin m→J):=by
    have h1:0<q^m:=pow_pos hq _
    change 2*V/q+(T.card:ℝ)*Real.exp (2*(Real.exp 1-1)-H)<1 at hFail
    have H':(U.card:ℝ)<q^m:=hUnion.trans_lt (by simpa only [mul_one] using mul_lt_mul_of_pos_left hFail h1)
    exact_mod_cast (show (U.card:ℝ)<(Fintype.card (Fin m→J):ℝ) by simpa [q,Fintype.card_fun,Fintype.card_fin] using H')
  have hNon:(Finset.univ\U).Nonempty:=Finset.card_pos.mp (by rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ];omega)
  obtain ⟨ω,hω⟩:=hNon
  have hωU:ω∉U:=(Finset.mem_sdiff.mp hω).2
  have hNotC:ω∉C:=fun hc=>hωU (Finset.mem_union_left _ hc)
  have hCol:(translateCollisions P m f ω:ℝ)<V/2:=lt_of_not_ge (fun h=>hNotC (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
  have hLower:V≤(translateUnion P m f ω).card+(translateCollisions P m f ω:ℝ):=by dsimp [V];exact_mod_cast translateUnion_card_lower P m f ω
  refine ⟨ω,by linarith,?_⟩
  intro i hi
  apply lt_of_not_ge
  intro h
  exact hωU (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩))
end
end R339.CSWZ
