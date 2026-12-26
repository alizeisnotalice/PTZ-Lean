import R339.CSWZBSGChain
import R339.CSWZBSGSumsetReceiver
namespace R339.CSWZ
open Finset
open scoped BigOperators Classical Pointwise
noncomputable section
set_option maxHeartbeats 5000000

lemma chain_small_growth {G:Type*}(S:ℕ → Finset G){n:ℕ}(hn:0<n){K M:ℝ}(hK:1 ≤ K)
    (hN:∀i ≤ n+1,(S i).Nonempty∧((S i).card:ℝ) ≤ M)(hPower:M ≤ K^n):
    ∃j:ℕ,1 ≤ j∧j ≤ n∧((S (j+1)).card:ℝ) ≤ K*(S j).card:=by
  by_contra! h
  have hBase:1 ≤ ((S 1).card:ℝ):=by exact_mod_cast (hN 1 (by omega)).1.card_pos
  have hGrow:∀j:ℕ,j ≤ n → K^j ≤ ((S (j+1)).card:ℝ):=by
    intro j
    induction j with
    |zero=>intro _;simpa using hBase
    |succ j ih=>
      intro hj
      have H:=h (j+1) (by omega) (by omega)
      calc
        _=K*K^j:=by rw [pow_succ,mul_comm]
        _ ≤ K*((S (j+1)).card:ℝ):=mul_le_mul_of_nonneg_left (ih (by omega)) (by linarith)
        _ ≤ _:=H.le
  have hN' :=h (n) (by omega) le_rfl
  have hL:K^(n-1) ≤ ((S n).card:ℝ):=by simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using hGrow (n-1) (by omega)
  have H:K^n<((S (n+1)).card:ℝ):=by
    rw [show n=(n-1)+1 by omega,pow_succ,Nat.sub_add_cancel (show 1 ≤ n by omega)]
    exact (mul_le_mul_of_nonneg_right hL (by linarith)).trans_lt (by simpa [mul_comm] using hN')
  exact H.not_le ((hN (n+1) le_rfl).2.trans hPower)

lemma chain_backward {G:Type*}[AddCommGroup G](S:ℕ → Finset G)(H:Finset G)(j:ℕ)
    (hN:∀i ≤ j,(S i).Nonempty){c:ℝ}(hc:0 ≤ c)
    (hR:∀i<j,∀x∈S (i+1),c*((S i).card:ℝ)^2 ≤ ((S (i+1)).card:ℝ)*(diffRep (S i) x).card)
    {q:ℝ}(hq:0 ≤ q)(t:G)(hT:q*(S j).card ≤ ((S j).filter fun x=>x-t∈H).card):
    ∃u:G,c^j*q*(S 0).card ≤ ((S 0).filter fun x=>x-u∈H).card:=by
  induction j generalizing q t with
  |zero=>exact ⟨t,by simpa using hT⟩
  |succ j ih=>
    obtain ⟨t',hT'⟩:=regular_backward_translate (S j) (S (j+1)) H (hN j (by omega)) (hN (j+1) le_rfl) hc hq t (hR j (by omega)) hT
    obtain ⟨u,hu⟩:=ih (fun i hi=>hN i (by omega)) (fun i hi=>hR i (by omega)) (mul_nonneg hc hq) t' hT'
    exact ⟨u,by rwa [pow_succ,show c^j*c*q=c^j*(c*q) by ring]⟩

/-- Exact finite asymmetric BSG, once the explicit input parameters
satisfy the chain-length and dyadic class budgets. The proof builds
actual subsets and both sum/difference estimates using the FULL
symmetric BSG theorem and finite backward concentration transfer. -/
theorem asym_BSG_finite {G:Type*}[AddCommGroup G](A B:Finset G)(hA:A.Nonempty)(hB:B.Nonempty)
    (n:ℕ)(hn:0<n)(τ:ℕ → ℝ){τmin M c K:ℝ}(hτmin:0<τmin)(hτ:∀i,0<τ i)
    (hτlo:∀i ≤ n+1,τmin ≤ τ i)(hStep:∀i,1 ≤ i → τ (i+1) ≤ (τ i)^2/2)
    (hAcap:(A.card:ℝ) ≤ τmin*M)(hBcap:(B.card:ℝ) ≤ M)
    (hc:0<c)(hc1:c ≤ 1)(hcBound:∀X:Finset G,(X.card:ℝ) ≤ M → c ≤ τmin/(2*((Nat.log 2 (X.card^2)+1:ℕ):ℝ)))
    (hK:1 ≤ K)(hKM:M ≤ K^n)
    (hE:2*τ 1*(A.card:ℝ)*(B.card:ℝ)^2 ≤ Finset.addEnergy A B):
    let θ:ℝ:=c^2/(2*K)
    let q:ℝ:=c^n*θ/4
    let K':ℝ:=65536*θ^(-10:ℤ)
    ∃A' ⊆ A,∃B' ⊆ B,τmin/2*(A.card:ℝ) ≤ A'.card∧q*(B.card:ℝ) ≤ B'.card∧
      ((A'+B').card:ℝ) ≤ 2*(K')^4/τmin*(A.card:ℝ)∧((A'-B').card:ℝ) ≤ 2*(K')^4/τmin*(A.card:ℝ):=by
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
  exact asym_BSG_from_symmetry A B T hA hB ⟨t,ht⟩ hτmin hq hK' hTsym hSmall u hBover
end
end R339.CSWZ
