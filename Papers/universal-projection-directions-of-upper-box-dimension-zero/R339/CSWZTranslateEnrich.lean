import R339.CSWZTranslateAsymptotic
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 5000000

lemma translateUnion_box {d J R:ℕ}{P:Finset (Param d)}(hHalf:∀p∈P,∀i,0≤p i∧p i<1)
    (ω:Fin R→ShiftGrid d J):∀p∈translateUnion P R shiftPoint ω,∀i,0≤p i∧p i<2:=by
  intro x hx i
  obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hx
  have hp:=hHalf v.2.val v.2.property i
  have hz:=shiftPoint_half (ω v.1) i
  change 0≤v.2.val i+shiftPoint (ω v.1) i∧v.2.val i+shiftPoint (ω v.1) i<2
  exact ⟨add_nonneg hp.1 hz.1,by linarith [hp.2,hz.2]⟩
lemma translateUnion_grid {d J R:ℕ}{P:Finset (Param d)}(hPg:GridPoints (dyScale J) P)(ω:Fin R→ShiftGrid d J):
    GridPoints (dyScale J) (translateUnion P R shiftPoint ω):=by
  intro x hx
  obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hx
  obtain ⟨u,hu⟩:=hPg v.2.val v.2.property
  refine ⟨u+(fun i=>((ω v.1 i).val:ℤ)),?_⟩
  change v.2.val+shiftPoint (ω v.1)=_
  rw [hu]
  funext i
  simp [gridCenter,shiftPoint,add_mul]
lemma translate_box_cell_index {d J i:ℕ}(hi:i≤J){x:Param d}(hx:∀j,0≤x j∧x j<2)
    {u:Lattice d}(hu:x∈gridCell (dyScale i) u):u∈latticeBox d ((2:ℤ)*(2:ℤ)^J):=by
  rw [←(gridCell_iff (dyScale_pos i) _ _).mp hu]
  apply gridIndex_mem_box (dyScale_pos i) (by positivity)
  intro j
  have H:=hx j
  rw [abs_of_nonneg H.1]
  have he:((2:ℤ)*(2:ℤ)^J:ℝ)*dyScale J=2:=by
    push_cast
    have H':(2:ℝ)^J*dyScale J=1:=by unfold dyScale;rw [inv_pow,mul_inv_cancel₀ (by positivity)]
    nlinarith
  push_cast
  exact H.2.le.trans (he.symm.le.trans (mul_le_mul_of_nonneg_left (dyScale_le i J hi) (show 0≤(((2:ℤ)*(2:ℤ)^J):ℝ) by positivity)))

/-- Actual finite Katz–Tao translation enrichment (CSWZ II Lemma
3.2 probability part). Produces a concrete union of independent
shift choices, with true distinct-point lower bound, simultaneously
all dyadic cube local cardinality upper bounds, and the exact cost
of the number of shifts. -/
theorem katzTao_translate_enrich (d:ℕ){t ε:ℝ}(ht:0<t)(hε:0<ε)(hGap:0<(d:ℝ)-t-ε):
    ∃J0:ℕ,∀J≥J0,∀P:Finset (Param d),P.Nonempty→GridPoints (dyScale J) P→
      (∀p∈P,∀i,0≤p i∧p i<1)→LiteralGridKatzTao (dyScale J) t ((dyScale J)^(-ε)) J P→
      ∃R:ℕ,0<R∧∃ω:Fin R→ShiftGrid d J,
        (dyScale J)^(-t)≤((R*P.card:ℕ):ℝ)∧
        ((R*P.card:ℕ):ℝ)≤2*(dyScale J)^(-ε)*(dyScale J)^(-t)∧
        (dyScale J)^(-t)/2≤(translateUnion P R shiftPoint ω).card∧
        GridPoints (dyScale J) (translateUnion P R shiftPoint ω)∧
        (∀i≤J,∀u:Lattice d,(((translateUnion P R shiftPoint ω).filter fun p=>p∈gridCell (dyScale i) u).card:ℝ)≤
          (5:ℝ)^d*(dyScale J)^(-2*ε)*(dyScale i/dyScale J)^t):=by
  obtain ⟨J0,hTail⟩:=eventually_atTop.mp (translate_failure_eventually d hε hGap)
  refine ⟨J0,?_⟩
  intro J hJ P hP hPg hHalf hKT
  let δ:=dyScale J
  let C:=δ^(-ε)
  have hδ:=dyScale_pos J
  have hδ1:δ≤1:=by unfold δ dyScale;exact pow_le_one₀ (by norm_num) (by norm_num)
  have hC:0<C:=Real.rpow_pos_of_pos hδ _
  have hC1:1≤C:=by rw [show C=δ^(-ε) by rfl,←Real.rpow_zero δ]; exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hP0:0<(P.card:ℝ):=by exact_mod_cast hP.card_pos
  have hPupper:(P.card:ℝ)≤C*δ^(-t):=by
    have H:=hKT 0 (Nat.zero_le J) (0:Lattice d)
    have he:P.filter (fun x=>x∈gridCell (dyScale 0) (0:Lattice d))=P:=Finset.filter_true_of_mem fun p hp i=>by
      simpa [dyScale,gridCell,Pi.zero_apply] using hHalf p hp i
    rw [he,gridPoint_card hδ hPg] at H
    change (P.card:ℝ)≤C*(dyScale 0/δ)^t at H
    rw [show dyScale 0=1 by norm_num [dyScale],one_div,Real.inv_rpow hδ.le,←Real.rpow_neg hδ.le] at H
    exact H
  let R:=⌈δ^(-t)/(P.card:ℝ)⌉₊
  have hR0:0<R:=Nat.one_le_iff_ne_zero.mp (Nat.one_le_ceil_iff.mpr (div_pos (Real.rpow_pos_of_pos hδ _) hP0)) |> Nat.pos_of_ne_zero
  let V:ℝ:=(R*P.card:ℕ)
  have hVlow:δ^(-t)≤V:=by
    have H:=Nat.le_ceil (δ^(-t)/(P.card:ℝ))
    exact_mod_cast (div_le_iff₀ hP0).mp H
  have hVup:V≤2*C*δ^(-t):=by
    have H:(R:ℝ)<δ^(-t)/(P.card:ℝ)+1:=Nat.ceil_lt_add_one (div_nonneg (Real.rpow_nonneg hδ.le (-t)) hP0.le)
    have H':(R:ℝ)*(P.card:ℝ)<δ^(-t)+(P.card:ℝ):=by
      have H'':=(mul_lt_mul_of_pos_right H hP0)
      rw [add_mul,div_mul_cancel₀ _ hP0.ne',one_mul] at H''
      exact H''
    dsimp [V];push_cast
    linarith [mul_le_mul_of_nonneg_right hC1 (Real.rpow_nonneg hδ.le (-t))]
  let T:Finset (Fin (J+1)×Lattice d):=Finset.univ.product (latticeBox d (2*(2:ℤ)^J))
  let X:=fun p:Fin (J+1)×Lattice d=>fun z:ShiftGrid d J=>(occupancy P (dyScale p.1.val) p.2 z:ℝ)
  let L:=fun p:Fin (J+1)×Lattice d=>(5:ℝ)^d*C*(dyScale p.1.val/δ)^t
  let μ:=fun p:Fin (J+1)×Lattice d=>(5:ℝ)^d*(P.card:ℝ)*(dyScale p.1.val)^d
  let H:=δ^(-ε)
  have hL:∀i∈T,0<L i:=by intro i hi;unfold L;exact mul_pos (mul_pos (by positivity) hC) (Real.rpow_pos_of_pos (div_pos (dyScale_pos _) hδ) _)
  have hX:∀i∈T,∀z,0≤X i z∧X i z≤L i:=by
    intro i hi z
    exact ⟨Nat.cast_nonneg _,occupancy_KT_bound (Nat.le_of_lt_succ i.1.isLt) hPg hKT z i.2⟩
  have hμ:∀i∈T,∑z,X i z≤(Fintype.card (ShiftGrid d J):ℝ)*μ i:=by
    intro i hi
    exact (occupancy_mean_bound (Nat.le_of_lt_succ i.1.isLt) P i.2).trans_eq (by unfold μ;ring)
  have hMean:∀i∈T,(R:ℝ)*μ i/L i≤2:=by
    intro i hi
    have hr:=dyScale_pos i.1.val
    have hr1:dyScale i.1.val≤1:=by unfold dyScale;exact pow_le_one₀ (by norm_num) (by norm_num)
    have Hpow:(dyScale i.1.val)^d≤(dyScale i.1.val)^t:=by
      rw [←Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by linarith)
    apply (div_le_iff₀ (hL i hi)).mpr
    have hVR: (R:ℝ)*(P.card:ℝ)≤2*C*δ^(-t):=by exact_mod_cast hVup
    unfold μ L
    calc
      _=(5:ℝ)^d*((R:ℝ)*(P.card:ℝ))*(dyScale i.1.val)^d:=by ring
      _≤(5:ℝ)^d*(2*C*δ^(-t))*(dyScale i.1.val)^t:=mul_le_mul (mul_le_mul_of_nonneg_left hVR (by positivity)) Hpow (by positivity) (by positivity)
      _=_:=by rw [Real.div_rpow hr.le hδ.le,Real.rpow_neg hδ.le,div_eq_mul_inv];ring
  have hColl:2*V/(Fintype.card (ShiftGrid d J):ℝ)≤4*δ^((d:ℝ)-t-ε):=by
    rw [shiftGrid_card];push_cast
    rw [dyScale_nat_rpow J d,Real.rpow_neg hδ.le]
    have h1:0<δ^(d:ℝ):=Real.rpow_pos_of_pos hδ _
    rw [div_inv_eq_mul]
    calc
      _≤2*(2*C*δ^(-t))*δ^(d:ℝ):=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVup (by norm_num)) h1.le
      _=_:=by
        have he:δ^((d:ℝ)-t-ε)=δ^(-ε)*δ^(-t)*δ^(d:ℝ):=by rw [←Real.rpow_add hδ,←Real.rpow_add hδ];congr 1;ring
        rw [he];dsimp [C];ring
  have hFail:2*V/(Fintype.card (ShiftGrid d J):ℝ)+(T.card:ℝ)*Real.exp (2*(Real.exp 1-1)-H)<1:=
    (add_le_add hColl (mul_le_mul_of_nonneg_right (translate_test_card_bound d J) (Real.exp_pos _).le)).trans_lt (hTail J hJ)
  obtain ⟨ω,hω,hGood⟩:=translate_select P hP R hR0 shiftPoint shiftPoint_injective T X L μ H hL hX hμ hMean hFail
  refine ⟨R,hR0,ω,hVlow,hVup,(div_le_div_of_nonneg_right hVlow (by norm_num)).trans hω,translateUnion_grid hPg ω,?_⟩
  intro i hi u
  let X0:=translateUnion P R shiftPoint ω
  let Q:=X0.filter fun p=>p∈gridCell (dyScale i) u
  by_cases hQ:Q.Nonempty
  · obtain ⟨p,hp⟩:=hQ
    obtain ⟨hpX,hpC⟩:=Finset.mem_filter.mp hp
    have hu:u∈latticeBox d (2*(2:ℤ)^J):=translate_box_cell_index hi (translateUnion_box hHalf ω p hpX) hpC
    let z:Fin (J+1)×Lattice d:=(⟨i,Nat.lt_succ_of_le hi⟩,u)
    have hz:z∈T:=Finset.mem_product.mpr ⟨Finset.mem_univ _,hu⟩
    have Hgood:=hGood z hz
    have Hocc:=translateUnion_occupancy_le P (dyScale i) u ω
    refine (show (Q.card:ℝ)≤∑l:Fin R,X z (ω l) by dsimp [Q,X,z,X0];exact_mod_cast Hocc).trans (Hgood.le.trans_eq ?_)
    unfold L H C
    change (5:ℝ)^d*δ^(-ε)*(dyScale i/δ)^t*δ^(-ε)=_
    rw [show δ^(-2*ε)=δ^(-ε)*δ^(-ε) by rw [←Real.rpow_add hδ];congr 1;ring]
    ring
  · have he:Q=∅:=Finset.not_nonempty_iff_eq_empty.mp hQ
    change (Q.card:ℝ)≤_
    rw [he,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hδ.le _)) (Real.rpow_nonneg (div_nonneg (dyScale_pos i).le hδ.le) _)
end
end R339.CSWZ
