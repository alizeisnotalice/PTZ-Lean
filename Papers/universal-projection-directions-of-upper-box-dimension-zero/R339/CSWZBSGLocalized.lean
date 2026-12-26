import R339.CSWZBSGAsymptotic
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
set_option maxHeartbeats 6000000
theorem asym_BSG_structured_localized_finite {G:Type*}[AddCommGroup G](A B:Finset G)(hA:A.Nonempty)(hB:B.Nonempty)
    (n:ℕ)(hn:0<n)(τ:ℕ → ℝ){τmin M c K:ℝ}(hτmin:0<τmin)(hτ:∀i,0<τ i)
    (hτlo:∀i ≤ n+1,τmin ≤ τ i)(hStep:∀i,1 ≤ i → τ (i+1) ≤ (τ i)^2/2)
    (hAcap:(A.card:ℝ) ≤ τmin*M)(hBcap:(B.card:ℝ) ≤ M)
    (hc:0<c)(hc1:c ≤ 1)(hcBound:∀X:Finset G,(X.card:ℝ) ≤ M → c ≤ τmin/(2*((Nat.log 2 (X.card^2)+1:ℕ):ℝ)))
    (hK:1 ≤ K)(hKM:M ≤ K^n)
    (hE:2*τ 1*(A.card:ℝ)*(B.card:ℝ)^2 ≤ Finset.addEnergy A B):
    let θ:ℝ:=c^2/(2*K)
    let q:ℝ:=c^n*θ/4
    let K':ℝ:=65536*θ^(-10:ℤ)
    ∃H X:Finset G,H.Nonempty ∧ X.Nonempty ∧
      τmin/2*(A.card:ℝ) ≤ (A∩(X+H)).card ∧ q*(B.card:ℝ) ≤ (B∩H).card ∧
      ((H+H).card:ℝ) ≤ K'^4*H.card ∧ (H.card:ℝ)*X.card ≤ 2*K'/τmin*A.card ∧ ∃u:G,H⊆u+ᵥ((A-A)-(A-A)):=by
  dsimp
  let θ:ℝ:=c^2/(2*K)
  let q:ℝ:=c^n*θ/4
  let K':ℝ:=65536*θ^(-10:ℤ)
  have hKpos:0<K:=by linarith
  have hθ:0<θ:=by unfold θ;positivity
  have hθ1:θ ≤ 1:=by unfold θ;apply (div_le_iff₀ (by positivity:0<2*K)).mpr;nlinarith
  have hq:0<q:=by unfold q;positivity
  have hK':0 ≤ K':=by unfold K';positivity
  obtain ⟨S,hS0,hSN,hSS,hSR⟩:=regular_symmetry_chain A B hA hB n τ hτmin hτ hτlo hStep hAcap hBcap hc hcBound hE
  obtain ⟨j,hj1,hjn,hGrowth⟩:=chain_small_growth S hn hK hSN hKM
  have hSB:(S j).Nonempty:=(hSN j (by omega)).1
  have hSX:(S (j+1)).Nonempty:=(hSN (j+1) (by omega)).1
  have hEnergy:=energy_of_regular_growth (S j) (S (j+1)) hSB hSX hc hKpos hGrowth (hSR j hjn)
  have hE':2*θ*((S j).card:ℝ)^3 ≤ (Finset.addEnergy (S j) (S j):ℝ):=by
    refine le_trans ?_ hEnergy
    unfold θ
    field_simp
    ring_nf <;> rfl
  obtain ⟨T,hTS,hTN,hTlow,hTSmall⟩:=symmetric_BSG (S j) hSB hθ hθ1 hE'
  have hTsym:T ⊆ symmetrySet A τmin:=by
    intro x hx
    exact (symm_iff hA hτmin).mpr ((mul_le_mul_of_nonneg_right (hτlo j (by omega)) (Nat.cast_nonneg _)).trans ((symm_iff hA (hτ _)).mp (hSS j hj1 (by omega) (hTS hx))))
  have hSmall:((T-T).card:ℝ) ≤ K'*(T.card:ℝ):=by
    refine hTSmall.trans ?_
    have H:=mul_le_mul_of_nonneg_left hTlow (show 0 ≤ K' by exact hK')
    have he:K'*(θ*((S j).card:ℝ)/4)=16384*θ^(-9:ℤ)*((S j).card:ℝ):=by
      unfold K'
      rw [zpow_neg,zpow_neg]
      simp only [zpow_ofNat]
      change 65536*(θ^10)⁻¹*(θ*((S j).card:ℝ)/4)=16384*(θ^9)⁻¹*((S j).card:ℝ)
      field_simp [hθ.ne']
      ring
    rwa [he] at H
  obtain ⟨t,ht⟩:=hTN
  let H:=T-T
  have hTsub:T ⊆ (S j).filter (fun x=>x-t∈H):=by
    intro x hx
    exact Finset.mem_filter.mpr ⟨hTS hx,Finset.mem_sub.mpr ⟨x,hx,t,ht,rfl⟩⟩
  have hStart:θ/4*((S j).card:ℝ) ≤ ((S j).filter fun x=>x-t∈H).card:=by
    exact (by simpa [mul_comm,div_eq_mul_inv,mul_assoc,mul_left_comm] using hTlow : θ/4*((S j).card:ℝ) ≤ (T.card:ℝ)).trans (by exact_mod_cast Finset.card_le_card hTsub)
  obtain ⟨u,hu⟩:=chain_backward S H j (fun i hi=>(hSN i (by omega)).1) hc.le (fun i hi=>hSR i (by omega)) (by positivity:0 ≤ θ/4) t hStart
  rw [hS0] at hu
  have hBover:q*(B.card:ℝ) ≤ ((B.filter fun b=>b-u∈H).card:ℝ):=by
    have Hc:c^n ≤ c^j:=pow_le_pow_of_le_one hc.le hc1 hjn
    refine le_trans ?_ hu
    unfold q
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Hc (by positivity:0 ≤ θ/4)) (Nat.cast_nonneg _)
  obtain ⟨C,hCA,F,hC,hBudget,hCov⟩:=goodCenters_cover A T hA ⟨t,ht⟩ hτmin hTsym
  let H':=u+ᵥ H
  let X:=(-u)+ᵥ F
  have hHN:H.Nonempty:=⟨0,Finset.mem_sub.mpr ⟨t,ht,t,ht,sub_self _⟩⟩
  have hH'N:H'.Nonempty:=by exact hHN.vadd_finset
  have hCN:C.Nonempty:=by
    apply Finset.card_pos.mp
    have h0:0<(A.card:ℝ):=by exact_mod_cast hA.card_pos
    have HH:= (mul_pos (by positivity:0<τmin/2) h0).trans_le hC
    exact_mod_cast HH
  have hFN:F.Nonempty:=by
    obtain ⟨x,hx⟩:=hCN
    obtain ⟨f,hf,h,hh,he⟩:=Finset.mem_add.mp (hCov hx)
    exact ⟨f,hf⟩
  have hXN:X.Nonempty:=by exact hFN.vadd_finset
  have hA'low:τmin/2*(A.card:ℝ)≤(A∩(X+H')).card:=by
    refine hC.trans ?_
    have hSub:C⊆A∩(X+H'):=by
      intro x hx
      obtain ⟨f,hf,h,hh,he⟩:=Finset.mem_add.mp (hCov hx)
      exact Finset.mem_inter.mpr ⟨hCA hx,Finset.mem_add.mpr ⟨-u+f, Finset.mem_vadd_finset.mpr ⟨f,hf,rfl⟩,u+h,Finset.mem_vadd_finset.mpr ⟨h,hh,rfl⟩,by rw [←he];abel⟩⟩
    exact_mod_cast Finset.card_le_card hSub
  have hB'low:q*(B.card:ℝ)≤(B∩H').card:=by
    refine hBover.trans ?_
    have hSub:B.filter (fun b=>b-u∈H)⊆B∩H':=by
      intro x hx
      obtain ⟨hxb,hxh⟩:=Finset.mem_filter.mp hx
      exact Finset.mem_inter.mpr ⟨hxb,Finset.mem_vadd_finset.mpr ⟨x-u,hxh,by change u+(x-u)=x;abel⟩⟩
    exact_mod_cast Finset.card_le_card hSub
  have hCard:(H'.card:ℝ)=H.card:=by simp [H']
  have hXcard:(X.card:ℝ)=F.card:=by simp [X]
  have hTle:(T.card:ℝ)≤H.card:=by
    have hSub:T.image (fun x=>x-t)⊆H:=by
      intro x hx
      obtain ⟨y,hy,rfl⟩:=Finset.mem_image.mp hx
      exact Finset.mem_sub.mpr ⟨y,hy,t,ht,rfl⟩
    exact_mod_cast (show T.card≤H.card from by rw [←Finset.card_image_of_injective T (sub_left_injective (b:=t))];exact Finset.card_le_card hSub)
  have hDouble:((H'+H').card:ℝ)≤K'^4*H'.card:=by
    rw [hCard]
    have hs:H'+H'⊆(2•u)+ᵥ(H+H):=by
      intro x hx
      obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_add.mp hx
      obtain ⟨v,hv,rfl⟩:=Finset.mem_vadd_finset.mp ha
      obtain ⟨w,hw,rfl⟩:=Finset.mem_vadd_finset.mp hb
      exact Finset.mem_vadd_finset.mpr ⟨v+w,Finset.mem_add.mpr ⟨v,hv,w,hw,rfl⟩,by simp only [vadd_eq_add,two_nsmul];abel⟩
    calc
      _≤((H+H).card:ℝ):=by exact_mod_cast (Finset.card_le_card hs).trans_eq (by simp)
      _≤K'^4*T.card:=difference_double_bound T ⟨t,ht⟩ hK' hSmall
      _≤_:=mul_le_mul_of_nonneg_left hTle (by positivity)
  have hProd:(H'.card:ℝ)*X.card≤2*K'/τmin*A.card:=by
    rw [hCard,hXcard]
    have HH:=mul_le_mul_of_nonneg_right hSmall (Nat.cast_nonneg F.card)
    have HB:=mul_le_mul_of_nonneg_left hBudget (show 0≤2*K' by positivity)
    apply (le_of_mul_le_mul_right _ hτmin)
    calc
      _≤(K'*T.card*F.card)*τmin:=mul_le_mul_of_nonneg_right HH hτmin.le
      _≤2*K'*A.card:=by nlinarith only [HB]
      _=_:=by field_simp [hτmin.ne']
  have hTA:T⊆A-A:=fun x hx=>(Finset.mem_filter.mp (hTsym hx)).1
  have hLoc:H'⊆u+ᵥ((A-A)-(A-A)):=by
    intro x hx
    obtain ⟨v,hv,rfl⟩:=Finset.mem_vadd_finset.mp hx
    obtain ⟨a,ha,b,hb,rfl⟩:=Finset.mem_sub.mp hv
    exact Finset.mem_vadd_finset.mpr ⟨a-b,Finset.mem_sub.mpr ⟨a,hTA ha,b,hTA hb,rfl⟩,rfl⟩
  exact ⟨H',X,hH'N,hXN,hA'low,hB'low,hDouble,hProd,u,hLoc⟩
end
end R339.CSWZ
