import R339.CSWZTranslateAsymptotic
import R339.CSWZTranslateEnrich
namespace R339.CSWZ
open R339.Actual Set Finset MeasureTheory Metric Filter
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 5000000

lemma tail_term_zero (d:ℕ){ε:ℝ}(he:0<ε):
    Tendsto (fun J:ℕ=>(5:ℝ)^d*(dyScale J)^(-((d:ℝ)+1))*Real.exp (2*(Real.exp 1-1)-(dyScale J)^(-ε))) atTop (𝓝 0):=by
  have h2:= (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (((d:ℝ)+1)/ε) 1 (by norm_num)).comp (dyScale_neg_power_atTop he)
  have h2':Tendsto (fun J:ℕ=>(5:ℝ)^d*Real.exp (2*(Real.exp 1-1))*(((dyScale J)^(-ε))^(((d:ℝ)+1)/ε)*Real.exp (-(1:ℝ)*(dyScale J)^(-ε)))) atTop (𝓝 0):=by simpa [Function.comp_def] using h2.const_mul ((5:ℝ)^d*Real.exp (2*(Real.exp 1-1)))
  have hEq:(fun J:ℕ=>(5:ℝ)^d*(dyScale J)^(-((d:ℝ)+1))*Real.exp (2*(Real.exp 1-1)-(dyScale J)^(-ε)))=
      (fun J:ℕ=>(5:ℝ)^d*Real.exp (2*(Real.exp 1-1))*(((dyScale J)^(-ε))^(((d:ℝ)+1)/ε)*Real.exp (-(1:ℝ)*(dyScale J)^(-ε)))):=by
    funext J
    have H:(-ε)*(((d:ℝ)+1)/ε)=-((d:ℝ)+1):=by field_simp [he.ne'];ring
    rw [←Real.rpow_mul (dyScale_pos J).le,H,Real.exp_sub,div_eq_mul_inv,←Real.exp_neg,neg_mul,one_mul]
    ring
  rwa [hEq]

/-- Genuine random thinning with replacement, controlled by actual
collisions rather than assuming independent distinct samples. For
arbitrary finite Frostman source sets (not uniform trees), select a
subset of size δ^{ε-t}/32 with a true all-dyadic-scale Katz–Tao bound.
This supplies the actual finite thinning step of CSWZ II Lemma 3.3. -/
theorem sample_frostman_to_KT (d:ℕ){t ε:ℝ}(ht:0<t)(he:0<ε)(het:ε<t):
    ∃J0:ℕ,∀J≥J0,∀P:Finset (Param d),P.Nonempty→GridPoints (dyScale J) P→
      (∀p∈P,p∈unitCube d)→LiteralGridFrostman (dyScale J) t ((dyScale J)^(-ε)) J P→
      ∃Q⊆P,(dyScale J)^(ε-t)/32≤(Q.card:ℝ)∧Q.Nonempty∧
        LiteralGridKatzTao (dyScale J) t ((dyScale J)^(-ε)) J Q:=by
  have hA:=dyScale_neg_power_atTop (show 0<t-ε by linarith)
  have hLarge:∀ᶠ J:ℕ in atTop,16≤(dyScale J)^(ε-t):=by
    have H:=hA.eventually (eventually_ge_atTop (16:ℝ))
    simpa [show -(t-ε)=ε-t by ring] using H
  obtain ⟨J1,hJ1⟩:=eventually_atTop.mp hLarge
  have hTail:= (tail_term_zero d he).eventually (gt_mem_nhds (by norm_num:0<(1/2:ℝ)))
  obtain ⟨J2,hJ2⟩:=eventually_atTop.mp hTail
  refine ⟨max J1 J2,?_⟩
  intro J hJ P hP hPg hCube hPF
  letI:Nonempty P:=⟨⟨hP.choose,hP.choose_spec⟩⟩
  let δ:=dyScale J
  let C:=δ^(-ε)
  have hδ:=dyScale_pos J
  have hδ1:δ≤1:=by unfold δ dyScale;exact pow_le_one₀ (by norm_num) (by norm_num)
  have hC:0<C:=Real.rpow_pos_of_pos hδ _
  have hP0:0<(P.card:ℝ):=by exact_mod_cast hP.card_pos
  have hPlo:δ^(ε-t)≤(P.card:ℝ):=by
    obtain ⟨p,hp⟩:=hP
    let u:=gridIndex δ p
    have hOne:1≤(P.filter fun x=>x∈gridCell δ u).card:=Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,(gridCell_iff hδ _ _).mpr rfl⟩⟩
    have H:=hPF J le_rfl u
    rw [gridPoint_card hδ (gridPoint_subset hPg (Finset.filter_subset _ _)),gridPoint_card hδ hPg] at H
    have H':(1:ℝ)≤C*δ^t*(P.card:ℝ):=(show (1:ℝ)≤((P.filter fun x=>x∈gridCell δ u).card:ℝ) by exact_mod_cast hOne).trans H
    have hCoeff:0<C*δ^t:=mul_pos hC (Real.rpow_pos_of_pos hδ _)
    have hE:δ^(ε-t)*(C*δ^t)=1:=by
      unfold C
      rw [←Real.rpow_add hδ,←Real.rpow_add hδ,show ε-t+(-ε+t)=0 by ring,Real.rpow_zero]
    apply le_of_mul_le_mul_right _ hCoeff
    rw [hE,mul_comm]
    exact H'
  let R:=⌊δ^(ε-t)/8⌋₊
  have hRupper:(R:ℝ)≤δ^(ε-t)/8:=Nat.floor_le (by positivity)
  have hRlower:δ^(ε-t)/16≤(R:ℝ):=by
    have H:=Nat.lt_floor_add_one (δ^(ε-t)/8)
    have H':16≤δ^(ε-t):=hJ1 J (by omega:J1≤J)
    change δ^(ε-t)/8<(R:ℝ)+1 at H
    linarith
  have hR:0<R:=by exact_mod_cast (div_pos (Real.rpow_pos_of_pos hδ _) (by norm_num:0<(16:ℝ))).trans_le hRlower
  let P0:Finset (Param d):={0}
  have hP0N:P0.Nonempty:=⟨0,Finset.mem_singleton_self _⟩
  let T:Finset (Fin (J+1)×Lattice d):=Finset.univ.product (latticeBox d (2*(2:ℤ)^J))
  let X:=fun v:Fin (J+1)×Lattice d=>fun p:P=>if p.val∈gridCell (dyScale v.1.val) v.2 then (1:ℝ) else 0
  let L:=fun v:Fin (J+1)×Lattice d=>(dyScale v.1.val/δ)^t
  let μ:=fun v:Fin (J+1)×Lattice d=>C*(dyScale v.1.val)^t
  have hL1:∀v:Fin (J+1)×Lattice d,1≤L v:=fun v=>Real.one_le_rpow ((le_div_iff₀ hδ).mpr (by simpa using dyScale_le v.1.val J (Nat.le_of_lt_succ v.1.isLt))) ht.le
  have hL:∀v∈T,0<L v:=fun v _=>zero_lt_one.trans_le (hL1 v)
  have hX:∀v∈T,∀p,0≤X v p∧X v p≤L v:=by
    intro v hv p
    unfold X
    split <;> constructor <;> try norm_num
    · exact hL1 v
    · exact (hL v hv).le
  have hμ:∀v∈T,∑p,X v p≤(Fintype.card P:ℝ)*μ v:=by
    intro v hv
    have H:=hPF v.1.val (Nat.le_of_lt_succ v.1.isLt) v.2
    rw [gridPoint_card hδ (gridPoint_subset hPg (Finset.filter_subset _ _)),gridPoint_card hδ hPg] at H
    have he:(∑p:P,X v p)=((P.filter fun x=>x∈gridCell (dyScale v.1.val) v.2).card:ℝ):=by
      unfold X
      rw [Finset.sum_boole]
      congr 1
      -- Count the subtype of P satisfying the cell predicate.
      have Hmap:((Finset.univ.filter (fun p:P=>p.val∈gridCell (dyScale v.1.val) v.2)).image Subtype.val)=(P.filter fun x=>x∈gridCell (dyScale v.1.val) v.2):=by
        ext x
        simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
        exact ⟨fun ⟨p,hp,he⟩=>⟨he ▸ p.property,he ▸ hp⟩,fun h=>⟨⟨x,h.1⟩,h.2,rfl⟩⟩
      rw [←Hmap,Finset.card_image_of_injective _ Subtype.val_injective]
    rw [he,Fintype.card_coe]
    exact H.trans_eq (mul_comm _ _)
  have hMean:∀v∈T,(R:ℝ)*μ v/L v≤2:=by
    intro v hv
    apply (div_le_iff₀ (hL v hv)).mpr
    have hRmul:(R:ℝ)*C≤δ^(-t)/8:=by
      have H:=mul_le_mul_of_nonneg_right hRupper hC.le
      have hEq:δ^(ε-t)/8*C=δ^(-t)/8:=by unfold C;rw [div_mul_eq_mul_div,←Real.rpow_add hδ,show ε-t + -ε = -t by ring]
      exact H.trans_eq hEq
    unfold μ L
    have H:δ^(-t)/8*(dyScale v.1.val)^t≤2*(dyScale v.1.val/δ)^t:=by
      have hEq:(dyScale v.1.val/δ)^t=(dyScale v.1.val)^t*δ^(-t):=by rw [Real.div_rpow (dyScale_pos _).le hδ.le,Real.rpow_neg hδ.le,div_eq_mul_inv]
      rw [hEq,show δ^(-t)/8*(dyScale v.1.val)^t=(1/8:ℝ)*((dyScale v.1.val)^t*δ^(-t)) by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg (Real.rpow_nonneg (dyScale_pos _).le _) (Real.rpow_nonneg hδ.le _))
    exact (show _≤δ^(-t)/8*(dyScale v.1.val)^t by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right hRmul (Real.rpow_nonneg (dyScale_pos _).le _)).trans H
  have hColl:2*((R*P0.card:ℕ):ℝ)/(Fintype.card P:ℝ)≤1/4:=by
    simp [P0,Fintype.card_coe]
    apply (div_le_iff₀ hP0).mpr
    linarith
  have hFail:2*((R*P0.card:ℕ):ℝ)/(Fintype.card P:ℝ)+(T.card:ℝ)*Real.exp (2*(Real.exp 1-1)-C)<1:=by
    have H: (T.card:ℝ)*Real.exp (2*(Real.exp 1-1)-C)<1/2:=(mul_le_mul_of_nonneg_right (translate_test_card_bound d J) (Real.exp_pos _).le).trans_lt (hJ2 J (by omega:J2≤J))
    linarith
  obtain ⟨ω,hω,hGood⟩:=translate_select P0 hP0N R hR (Subtype.val (α:=Param d)) Subtype.val_injective T X L μ C hL hX hμ hMean hFail
  let Q:=translateUnion P0 R Subtype.val ω
  have hQP:Q⊆P:=by
    intro y hy
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hy
    have hZ:v.2.val=0:=Finset.mem_singleton.mp v.2.property
    simp [translatePosition,hZ,(ω v.1).property]
  have hQlow:δ^(ε-t)/32≤(Q.card:ℝ):=by
    have H:(R:ℝ)/2≤(Q.card:ℝ):=by simpa [P0,Q] using hω
    linarith
  have hQN:Q.Nonempty:=Finset.card_pos.mp (by exact_mod_cast (div_pos (Real.rpow_pos_of_pos hδ _) (by norm_num:0<(32:ℝ))).trans_le hQlow)
  refine ⟨Q,hQP,hQlow,hQN,?_⟩
  intro i hi u
  let A:=Q.filter fun x=>x∈gridCell (dyScale i) u
  rw [gridPoint_card hδ (gridPoint_subset hPg ((Finset.filter_subset _ _).trans hQP))]
  change (A.card:ℝ)≤_
  by_cases hA:A.Nonempty
  · obtain ⟨p,hp⟩:=hA
    obtain ⟨hpQ,hpC⟩:=Finset.mem_filter.mp hp
    have hu:u∈latticeBox d (2*(2:ℤ)^J):=translate_box_cell_index hi (fun l=>⟨(hCube p (hQP hpQ) l).1,by linarith [(hCube p (hQP hpQ) l).2]⟩) hpC
    let v:Fin (J+1)×Lattice d:=(⟨i,Nat.lt_succ_of_le hi⟩,u)
    have hv:v∈T:=Finset.mem_product.mpr ⟨Finset.mem_univ _,hu⟩
    have hg:=hGood v hv
    have hCount:(A.card:ℝ)≤∑l:Fin R,X v (ω l):=by
      have hSub:A⊆(Finset.univ.filter fun l:Fin R=>(ω l).val∈gridCell (dyScale i) u).image (fun l=>(ω l).val):=by
        intro y hy
        obtain ⟨hyQ,hyC⟩:=Finset.mem_filter.mp hy
        obtain ⟨rep,hrep,hrepEq⟩:=Finset.mem_image.mp hyQ
        have hZ:rep.2.val=0:=Finset.mem_singleton.mp rep.2.property
        have he:(ω rep.1).val=y:=by simpa [translatePosition,hZ] using hrepEq
        exact Finset.mem_image.mpr ⟨rep.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he ▸ hyC⟩,he⟩
      have hCard: A.card≤(Finset.univ.filter fun l:Fin R=>(ω l).val∈gridCell (dyScale i) u).card:=(Finset.card_le_card hSub).trans Finset.card_image_le
      simpa [X,v,Finset.sum_boole] using (show (A.card:ℝ)≤((Finset.univ.filter fun l:Fin R=>(ω l).val∈gridCell (dyScale i) u).card:ℝ) by exact_mod_cast hCard)
    exact hCount.trans (hg.le.trans_eq (by unfold L C;dsimp [v,δ];ring))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hA,Finset.card_empty,Nat.cast_zero]
    exact mul_nonneg (Real.rpow_nonneg hδ.le _) (Real.rpow_nonneg (div_nonneg (dyScale_pos i).le hδ.le) _)
end
end R339.CSWZ
