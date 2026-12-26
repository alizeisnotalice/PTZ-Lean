import R339.CSWZBSGLocalized
namespace R339.CSWZ
open R339.Actual Finset Filter
open scoped BigOperators Classical Pointwise Topology
noncomputable section
set_option maxHeartbeats 6000000
theorem asymmetric_BSG_localized_dyadic (d:ℕ)(η:ℝ)(hη:0<η):
    ∃ζ:ℝ,0<ζ∧∃J0:ℕ,∀j≥J0,∀{G:Type*}[AddCommGroup G],∀A B:Finset G,
      A.Nonempty → B.Nonempty → (A.card:ℝ) ≤ dyScale j^(-(d:ℝ)) → (B.card:ℝ) ≤ dyScale j^(-(d:ℝ)) → 
      (dyScale j)^ζ*(A.card:ℝ)*(B.card:ℝ)^2 ≤ Finset.addEnergy A B → 
      ∃H X:Finset G,H.Nonempty∧X.Nonempty∧
        (dyScale j)^η*A.card ≤ ((A∩(X+H)).card:ℝ)∧
        (dyScale j)^η*B.card ≤ ((B∩H).card:ℝ)∧
        ((H+H).card:ℝ) ≤ (dyScale j)^(-η)*H.card ∧
        (H.card:ℝ)*X.card ≤ (dyScale j)^(-η)*A.card ∧ ∃u:G,H⊆u+ᵥ((A-A)-(A-A)):=by
  let b:=min (η/1000) (1/4)
  have hb:0<b:=lt_min (by linarith) (by norm_num)
  have hb1:b ≤ 1/4:=min_le_right _ _
  have hbη:b ≤ η/1000:=min_le_left _ _
  obtain ⟨n',hn'⟩:=exists_nat_gt (((d:ℝ)+1)/b)
  let n:=n'+1
  have hn:0<n:=Nat.succ_pos _
  have hnb:(d:ℝ)+1 ≤ b*(n:ℝ):=by
    have H:((d:ℝ)+1)/b<(n:ℝ):=hn'.trans_le (by unfold n;push_cast;linarith)
    exact (div_lt_iff₀ hb).mp H |>.le.trans_eq (mul_comm _ _)
  let e:=b/((n:ℝ)+1)
  have he:0<e:=by unfold e;positivity
  have heb:e ≤ b:=div_le_self hb.le (by linarith : 1≤(n:ℝ)+1)
  have hen:e*((n:ℝ)+1)=b:=by unfold e;field_simp
  have he1:e ≤ 1:=heb.trans (by linarith)
  let ζ:=e/(3:ℝ)^(n+1)
  have hζ:0<ζ:=by unfold ζ;positivity
  have hζE:ζ*(3:ℝ)^(n+1)=e:=by unfold ζ;field_simp
  have hSmall1:∀ᶠ j:ℕ in atTop,dyScale j^ζ<1/2:=(dyScale_pos_power_zero hζ).eventually (gt_mem_nhds (by norm_num:0<(1/2:ℝ)))
  have hSmall2:∀ᶠ j:ℕ in atTop,2*(2*((d:ℝ)+1)*(j:ℝ)+1)*dyScale j^e<1:=(dyScale_linear_decay d he).eventually (gt_mem_nhds (by norm_num:0<(1:ℝ)))
  have hSmall3:∀ᶠ j:ℕ in atTop,(2:ℝ)^105*dyScale j^(η/2)<1:=((dyScale_pos_power_zero (show 0<η/2 by linarith)).const_mul ((2:ℝ)^105)).eventually (gt_mem_nhds (by norm_num:(2:ℝ)^105*0<1))
  have hSmall4:∀ᶠ j:ℕ in atTop,dyScale j^(η/2)<1/16:=(dyScale_pos_power_zero (show 0<η/2 by linarith)).eventually (gt_mem_nhds (by norm_num:0<(1/16:ℝ)))
  obtain ⟨J0,hJ0⟩:=eventually_atTop.mp (hSmall1.and (hSmall2.and (hSmall3.and hSmall4)))
  refine ⟨ζ,hζ,J0,?_⟩
  intro j hj G _ A B hA hB hAc hBc hE
  let δ:=dyScale j
  let τ:=fun i:ℕ=>δ^(ζ*(3:ℝ)^i)
  let τmin:=δ^e
  let M:=δ^(-((d:ℝ)+1))
  let c:=δ^(2*e)
  let K:=δ^(-b)
  have hδ:0<δ:=dyScale_pos j
  have hδ1:δ ≤ 1:=dyScale_le_one j
  have hτmin:0<τmin:=Real.rpow_pos_of_pos hδ _
  have hτ:∀i,0<τ i:=fun _=>Real.rpow_pos_of_pos hδ _
  have hτlo:∀i ≤ n+1,τmin ≤ τ i:=by
    intro i hi
    have H:ζ*(3:ℝ)^i ≤ e:=by rw [←hζE];exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hi) hζ.le
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 H
  have hTsmall:∀i,τ i ≤ 1/2:=by
    intro i
    have H:ζ ≤ ζ*(3:ℝ)^i:=by exact le_mul_of_one_le_right hζ.le (one_le_pow₀ (by norm_num))
    exact (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 H).trans (hJ0 j hj).1.le
  have hStep:∀i,1 ≤ i → τ (i+1) ≤ (τ i)^2/2:=by
    intro i hi
    have heq:τ (i+1)=(τ i)^3:=by
      unfold τ
      rw [←Real.rpow_mul_natCast hδ.le]
      congr 1
      rw [pow_succ]
      ring
    rw [heq,pow_succ,show (τ i)^2/2=(τ i)^2*(1/2:ℝ) by ring]
    exact mul_le_mul_of_nonneg_left (hTsmall i) (sq_nonneg _)
  have hAcap:(A.card:ℝ) ≤ τmin*M:=by
    refine hAc.trans ?_
    unfold τmin M
    rw [←Real.rpow_add hδ]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hBcap:(B.card:ℝ) ≤ M:=hBc.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  have hc:0<c:=Real.rpow_pos_of_pos hδ _
  have hc1:c ≤ 1:=Real.rpow_le_one hδ.le hδ1 (by linarith)
  have hcBound:∀X:Finset G,(X.card:ℝ) ≤ M → c ≤ τmin/(2*((Nat.log 2 (X.card^2)+1:ℕ):ℝ)):=by
    intro X hX
    have H:=log_card_dyadic_bound X d j hX
    have H':((Nat.log 2 (X.card^2)+1:ℕ):ℝ) ≤ 2*((d:ℝ)+1)*(j:ℝ)+1:=by exact_mod_cast H
    apply (le_div_iff₀ (by positivity)).mpr
    have H2:2*((Nat.log 2 (X.card^2)+1:ℕ):ℝ)*δ^e ≤ 1:=(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left H' (by norm_num)) hτmin.le).trans (hJ0 j hj).2.1.le
    unfold c τmin
    rw [show 2*e=e+e by ring,Real.rpow_add hδ]
    nlinarith [mul_le_mul_of_nonneg_right H2 hτmin.le]
  have hK:1 ≤ K:=Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (by linarith)
  have hKM:M ≤ K^n:=by
    unfold M K
    rw [←Real.rpow_mul_natCast hδ.le]
    exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  have hE':2*τ 1*(A.card:ℝ)*(B.card:ℝ)^2 ≤ Finset.addEnergy A B:=by
    refine le_trans ?_ hE
    have heq:τ 1=(δ^ζ)^3:=by unfold τ;rw [pow_one,←Real.rpow_mul_natCast hδ.le];congr 1 <;> ring
    have H:2*τ 1 ≤ δ^ζ:=by rw [heq];nlinarith [sq_nonneg (δ^ζ), (hJ0 j hj).1.le,Real.rpow_pos_of_pos hδ ζ]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H (Nat.cast_nonneg _)) (sq_nonneg _)
  obtain ⟨H,X,hHN,hXN,hAL,hBL,hSmall,hProd,hLoc⟩:=asym_BSG_structured_localized_finite A B hA hB n hn τ hτmin hτ hτlo hStep hAcap hBcap hc hc1 hcBound hK hKM hE'
  let θ:ℝ:=c^2/(2*K)
  let q:ℝ:=c^n*θ/4
  let K':ℝ:=65536*θ^(-10:ℤ)
  change τmin/2*(A.card:ℝ) ≤ ((A∩(X+H)).card:ℝ) at hAL
  change q*(B.card:ℝ) ≤ ((B∩H).card:ℝ) at hBL
  change ((H+H).card:ℝ) ≤ K'^4*(H.card:ℝ) at hSmall
  change (H.card:ℝ)*X.card≤2*K'/τmin*(A.card:ℝ) at hProd
  have hθ:θ=δ^(4*e+b)/2:=by
    unfold θ c K
    rw [←Real.rpow_mul_natCast hδ.le,Real.rpow_neg hδ.le]
    have H:δ^(2*e*2)*δ^b=δ^(4*e+b):=by rw [←Real.rpow_add hδ];congr 1;ring
    field_simp [show δ^b≠0 from (Real.rpow_pos_of_pos hδ _).ne']
    rw [←H] <;> ring
  have hq:q=δ^(2*e*(n:ℝ)+4*e+b)/8:=by
    unfold q c
    rw [hθ,←Real.rpow_mul_natCast hδ.le]
    rw [show δ^(2*e*(n:ℝ))*(δ^(4*e+b)/2)/4=δ^(2*e*(n:ℝ))*δ^(4*e+b)/8 by ring,←Real.rpow_add hδ]
    congr 1
    ring
  have hK':K'=(2:ℝ)^26*δ^(-(40*e+10*b)):=by
    unfold K'
    rw [hθ,zpow_neg,zpow_ofNat]
    change 65536*((δ^(4*e+b)/2)^10)⁻¹=2^26*δ^(-(40*e+10*b))
    rw [div_pow,inv_div,←Real.rpow_mul_natCast hδ.le,Real.rpow_neg hδ.le]
    have heq:(4*e+b)*(10:ℝ)=40*e+10*b:=by ring
    norm_num only [Nat.cast_ofNat]
    rw [heq]
    ring
  have hFrac:δ^η ≤ τmin/2*q:=by
    rw [hq]
    unfold τmin
    rw [show δ^e/2*(δ^(2*e*(n:ℝ)+4*e+b)/8)=δ^e*δ^(2*e*(n:ℝ)+4*e+b)/16 by ring,←Real.rpow_add hδ]
    have hExp:e+(2*e*(n:ℝ)+4*e+b) ≤ η/2:=by nlinarith [hen,heb,hbη]
    have hSmall:δ^(η/2) ≤ 1/16:=(hJ0 j hj).2.2.2.le
    have H:δ^(η/2)*δ^(η/2) ≤ δ^(e+(2*e*(n:ℝ)+4*e+b))/16:=by
      calc
        _ ≤ (1/16:ℝ)*δ^(η/2):=mul_le_mul_of_nonneg_right hSmall (Real.rpow_nonneg hδ.le _)
        _ ≤ (1/16:ℝ)*δ^(e+(2*e*(n:ℝ)+4*e+b)):=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 hExp) (by norm_num)
        _=_:=by ring
    rwa [←Real.rpow_add hδ,show η/2+η/2=η by ring] at H
  have hGain:2*K'^4/τmin ≤ δ^(-η):=by
    rw [hK']
    unfold τmin
    have heq:2*((2:ℝ)^26*δ^(-(40*e+10*b)))^4/δ^e=(2:ℝ)^105*δ^(-(161*e+40*b)):=by
      rw [mul_pow,←Real.rpow_mul_natCast hδ.le,div_eq_mul_inv,←Real.rpow_neg hδ.le]
      have H:δ^(-(40*e+10*b)*4)*δ^(-e)=δ^(-(161*e+40*b)):=by rw [←Real.rpow_add hδ];congr 1;ring
      calc
        _=2^105*(δ^(-(40*e+10*b)*4)*δ^(-e)):=by ring
        _=_:=by rw [H]
    rw [heq]
    have hExp:161*e+40*b ≤ η/2:=by linarith
    have hSm:(2:ℝ)^105*δ^(η/2) ≤ 1:=(hJ0 j hj).2.2.1.le
    have H:(2:ℝ)^105 ≤ δ^(-(η/2)):=by rw [Real.rpow_neg hδ.le,←one_div,le_div_iff₀ (Real.rpow_pos_of_pos hδ _)];exact hSm
    calc
      _ ≤ (2:ℝ)^105*δ^(-(η/2)):=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)) (by positivity)
      _ ≤ δ^(-(η/2))*δ^(-(η/2)):=mul_le_mul_of_nonneg_right H (Real.rpow_nonneg hδ.le _)
      _=_:=by rw [←Real.rpow_add hδ,show -(η/2)+ -(η/2)= -η by ring]
  have hτ1:τmin≤1:=Real.rpow_le_one hδ.le hδ1 he.le
  have hθpos:0<θ:=by unfold θ;positivity
  have hθ1:θ≤1:=by rw [hθ];have H:=Real.rpow_le_one hδ.le hδ1 (show 0≤4*e+b by positivity);linarith
  have hq1:q≤1:=by
    unfold q
    have HC:c^n≤1:=pow_le_one₀ hc.le hc1
    have H:=mul_le_mul HC hθ1 hθpos.le (by norm_num:0≤(1:ℝ))
    linarith
  have hK'1:1≤K':=by
    rw [hK']
    have H:=Real.one_le_rpow_of_pos_of_le_one_of_nonpos hδ hδ1 (show -(40*e+10*b)≤0 by linarith)
    nlinarith
  have hK'0:0≤K':=by linarith
  have hFr1:δ^η≤τmin/2:=hFrac.trans (by simpa using mul_le_mul_of_nonneg_left hq1 (show 0≤τmin/2 by positivity))
  have hFr2:δ^η≤q:=hFrac.trans (by simpa using mul_le_mul_of_nonneg_right (show τmin/2≤1 by linarith) (show 0≤q by unfold q;positivity))
  have hGain1:K'^4≤δ^(-η):=by
    refine le_trans ((le_div_iff₀ hτmin).mpr ?_) hGain
    calc
      _≤K'^4*1:=mul_le_mul_of_nonneg_left hτ1 (by positivity)
      _≤_:=by rw [mul_one];exact le_mul_of_one_le_left (by positivity) (by norm_num)
  have hGain2:2*K'/τmin≤δ^(-η):=by
    refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hτmin.le) hGain
    simpa using (pow_le_pow_right₀ hK'1 (show (1:ℕ)≤4 by omega))
  exact ⟨H,X,hHN,hXN,(mul_le_mul_of_nonneg_right hFr1 (Nat.cast_nonneg _)).trans hAL,(mul_le_mul_of_nonneg_right hFr2 (Nat.cast_nonneg _)).trans hBL,hSmall.trans (mul_le_mul_of_nonneg_right hGain1 (Nat.cast_nonneg _)),hProd.trans (mul_le_mul_of_nonneg_right hGain2 (Nat.cast_nonneg _)),hLoc⟩
end
end R339.CSWZ
