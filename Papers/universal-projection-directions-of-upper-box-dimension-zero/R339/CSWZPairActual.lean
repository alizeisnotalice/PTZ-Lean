import R339.CSWZPairGeometry
import R339.CSWZWeightedBinDyadic
import R339.CSWZBSGLocalizedDyadic
namespace R339.CSWZ
open R339.Actual Finset Filter MeasureTheory
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 10000000
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] [FiniteDimensional ℝ E]

lemma retained_card_nonempty {α β:Type*}{A:Finset α}{B:Finset β}(hA:A.Nonempty)
    {c:ℝ}(hc:0 < c)(h:c*A.card  ≤  (B.card:ℝ)):B.Nonempty  :=  by
  apply Finset.card_pos.mp
  exact_mod_cast (mul_pos hc (by exact_mod_cast hA.card_pos)).trans_le h

lemma bsg_log_product {α β χ:Type*}{P:Finset α}{Q:Finset β}{R:Finset χ}
    (hP:P.Nonempty)(hQ:Q.Nonempty)(hR:R.Nonempty)
    {j:ℕ}{η:ℝ}(H:(P.card:ℝ)*Q.card  ≤  dyScale j^(-η)*R.card):
    Real.log P.card+Real.log Q.card-Real.log R.card  ≤  η*(j:ℝ)*Real.log 2  :=  by
  rw [dyScale_pow_exp] at H
  have hP':0 < (P.card:ℝ) := by exact_mod_cast hP.card_pos
  have hQ':0 < (Q.card:ℝ) := by exact_mod_cast hQ.card_pos
  have hR':0 < (R.card:ℝ) := by exact_mod_cast hR.card_pos
  have W := Real.log_le_log (mul_pos hP' hQ') H
  rw [Real.log_mul hP'.ne' hQ'.ne',Real.log_mul (Real.exp_pos _).ne' hR'.ne',Real.log_exp] at W
  nlinarith

lemma log_to_branch_lower {d L R:ℕ}(hR:0 < R)(ζ:ℝ)
    (h:(1-ζ)*(d:ℝ)*blockLog L  ≤  Real.log (R:ℝ)):
    dyScale L^(-(1-ζ)*(d:ℝ))  ≤  (R:ℝ)  :=  by
  rw [dyScale_pow_exp]
  have H := Real.exp_le_exp.mpr h
  rw [Real.exp_log (by exact_mod_cast hR)] at H
  rw [blockLog_eq] at H
  convert H using 1
  congr 1
  ring

lemma comparable_mass_ratio {G:Type*}{B Q:Finset G}(hQB:Q⊆B)(v:G→ℝ)(b:ℝ)(hb:0 < b)
    (hv:∀y∈B,b ≤ v y∧v y ≤ 2*b)
    {δ η ε:ℝ}(hδ:0 < δ)
    (hCard:δ^η*(B.card:ℝ)  ≤  Q.card)(hMass:δ^(2*ε)  ≤  ∑y∈B,v y):
    δ^(η+2*ε)  ≤  2*∑y∈Q,v y := by
  have hM1:(∑y∈B,v y)  ≤  (2*b)*B.card := by
    calc
      _ ≤ ∑y∈B,(2*b) := Finset.sum_le_sum fun y hy=>(hv y hy).2
      _=_ := by simp;ring
  have hM2:b*Q.card  ≤  ∑y∈Q,v y := by
    calc
      _=∑y∈Q,b := by simp;ring
      _ ≤ _ := Finset.sum_le_sum fun y hy=>(hv y (hQB hy)).1
  rw [Real.rpow_add hδ]
  calc
    _ ≤ δ^η*(∑y∈B,v y) := mul_le_mul_of_nonneg_left hMass (Real.rpow_nonneg hδ.le _)
    _ ≤ δ^η*(2*b*B.card) := mul_le_mul_of_nonneg_left hM1 (Real.rpow_nonneg hδ.le _)
    _=(2*b)*(δ^η*B.card) := by ring
    _ ≤ (2*b)*Q.card := mul_le_mul_of_nonneg_left hCard (by positivity)
    _ ≤ _ := by linarith

/-- Literal CSWZ I Theorem 3.4, finite lattice probability
form. Actual finite convolution, actual retained support,
actual lattice translations, actual uniform branching and
central half-cell conditions, and actual half-open children
intersecting a hyperplane. No inverse theorem is assumed. -/
theorem actual_CSWZ_pair {d:ℕ}(hd:Module.finrank ℝ E=d)(hd0:0 < d)(b:OrthonormalBasis (Fin d) ℝ E)
    (ζ:ℝ)(hζ:0 < ζ)(hζ1:ζ ≤ 1)(Lmin:ℕ):
    ∃L:ℕ,Lmin ≤ L∧4 ≤ L∧∃ε:ℝ,0 < ε∧∃n0:ℕ,∀n ≥ n0,
      ∀A B:Finset (Param d),A.Nonempty→B.Nonempty→
      GridPoints (baseScale L n) A→GridPoints (baseScale L n) B→
      (∀x∈A,∀i,(1:ℝ)/3 ≤ x i∧x i ≤ 2/3)→
      (∀x∈B,∀i,(1:ℝ)/3 ≤ x i∧x i ≤ 2/3)→
      ∀u v:Param d→ℝ,(∀x∈A,0 ≤ u x)→(∀x∈B,0 ≤ v x)→
      (∑x∈A,u x=1)→(∑x∈B,v x=1)→
      (baseScale L n)^ε*finiteL2 A u ≤ finiteL2 (A+B) (finiteConv A B u v)→
      ∃A'⊆A,∃B'⊆B,∃t:Param d,A'.Nonempty∧B'.Nonempty∧
        (∀x∈A',0 < u x)∧(∀x∈B',0 < v x)∧
        (∃v':Lattice d,t=gridCenter (baseScale L n) v')∧
        (∀x∈t+ᵥB',∀i,0 ≤ x i∧x i < 1)∧
        (∀x∈t+ᵥB',∀i < n,centralAt L i x)∧
        (baseScale L n)^ζ ≤ ∑y∈B',v y∧
        ∃R:ℕ→ℕ,branchData L n A' R∧∀i < n,
          dyScale L^(-(1-ζ)*(d:ℝ)) ≤ (R i:ℝ)∨
          ∀z∈cubeParent L i (t+ᵥB'),
            planeHitChildren b (baseScale L (i+1)) (cubeChildren L i (cubeParent L (i+1) (t+ᵥB')) z) := by
  let γ := ζ^2/1000
  have hγ:0 < γ := by unfold γ;positivity
  have hγζ:γ ≤ ζ/1000 := by unfold γ;nlinarith [mul_nonneg hζ.le (sub_nonneg.mpr hζ1)]
  have hγζ':γ ≤ ζ/2 := by linarith only [hγζ,hζ]
  obtain ⟨L0,hL0,hCost⟩ := pair_block_cost_eventually d γ hγ
  obtain ⟨L,hLL,hL2,σ,hσ,nRank,hRank⟩ := actual_small_doubling_rank hd hd0 γ hγ (max L0 Lmin)
  have hL4:4 ≤ L := hL0.trans ((le_max_left _ _).trans hLL)
  have hL:0 < L := by omega
  have hC := hCost L ((le_max_left _ _).trans hLL)
  let η := min γ (σ/2)
  have hη:0 < η := lt_min hγ (by positivity)
  have hηγ:η ≤ γ := min_le_left _ _
  have hησ:η ≤ σ/2 := min_le_right _ _
  obtain ⟨ζ0,hζ0,Jb,hBSG⟩ := asymmetric_BSG_localized_dyadic.{0} d η hη
  let ε := min (ζ0/5) (min (γ/2) (1/8))
  have hε:0 < ε := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hε1:ε ≤ ζ0/5 := min_le_left _ _
  have hε2:ε ≤ γ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε3:ε < 1/4 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  obtain ⟨Jw,hWeight⟩ := weighted_dyadic_energy_extract.{0} d ε hε hε3
  obtain ⟨nLoss,hLoss⟩ := local_loss_absorbed d L hη hL
  refine ⟨L,(le_max_right _ _).trans hLL,hL4,ε,hε,max (max nRank nLoss) (max Jb Jw)+1,?_⟩
  intro n hn A B hA hB hAg hBg hACent hBCent u v hu hv hmu hmv hConv
  have hn0:0 < n := by omega
  have hnR:nRank ≤ n := by omega
  have hnL:nLoss ≤ n := by omega
  let j := L*n
  let δ := dyScale j
  have hjn:n≤j:=by
    unfold j
    simpa using Nat.mul_le_mul_right n (show 1≤L by omega)
  have hjb:Jb≤j:=(show Jb≤n by omega).trans hjn
  have hjw:Jw≤j:=(show Jw≤n by omega).trans hjn
  have heδ:baseScale L n=δ := rfl
  have hδ:0 < δ := dyScale_pos j
  have hδ1:δ ≤ 1 := dyScale_le_one j
  have hLog:0 < blockLog L := blockLog_pos hL
  have hN:0 ≤ (n:ℝ)*blockLog L := by positivity
  have hAL:∀x∈A,∀i,0 ≤ x i∧x i < 1 := fun x hx i=>⟨by linarith only [(hACent x hx i).1],by linarith only [(hACent x hx i).2]⟩
  have hBL:∀x∈B,∀i,0 ≤ x i∧x i < 1 := fun x hx i=>⟨by linarith only [(hBCent x hx i).1],by linarith only [(hBCent x hx i).2]⟩
  have hAc := unit_grid_card hAg hAL
  have hBc := unit_grid_card hBg hBL
  have hDE : (fun a b : Param d => Classical.propDecidable (a=b)) = (inferInstance : DecidableEq (Param d)) := Subsingleton.elim _ _
  obtain ⟨P,hPA,Q,hQB,hPn,hQn,a,c,ha,hc,hu',hv',hMass,hE⟩ := @hWeight j hjw (Param d) inferInstance A B hA hB hAc hBc u v hu hv hmu hmv (by rw [hDE];exact hConv)
  rw [hDE] at hE
  have hE':δ^ζ0*(P.card:ℝ)*(Q.card:ℝ)^2 ≤ Finset.addEnergy P Q := 
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hε1]:5*ε ≤ ζ0)) (Nat.cast_nonneg _)) (sq_nonneg _)).trans hE
  have hPc:(P.card:ℝ) ≤ δ^(-(d:ℝ)) := (by exact_mod_cast Finset.card_le_card hPA : (P.card:ℝ) ≤ A.card).trans hAc
  have hQc:(Q.card:ℝ) ≤ δ^(-(d:ℝ)) := (by exact_mod_cast Finset.card_le_card hQB : (Q.card:ℝ) ≤ B.card).trans hBc
  obtain ⟨H0,X,hH0,hX,hPC,hQC,hDouble,hProd,hLoc⟩  :=  @hBSG j hjb (Param d) inferInstance P Q hPn hQn hPc hQc (by rw [hDE];exact hE')
  rw [hDE] at hPC hQC hDouble hLoc
  have hP0 := retained_card_nonempty hPn (Real.rpow_pos_of_pos hδ η) hPC
  have hQ0 := retained_card_nonempty hQn (Real.rpow_pos_of_pos hδ η) hQC
  have hPg := gridPoint_subset hAg hPA
  have hQg := gridPoint_subset hBg hQB
  have hPHalf:∀x∈P,∀i,0 ≤ x i∧x i < 1 := fun x hx=>hAL x (hPA hx)
  have hQCent:∀x∈Q,∀i,(1:ℝ)/3 ≤ x i∧x i ≤ 2/3 := fun x hx=>hBCent x (hQB hx)
  obtain ⟨hH0g,z,hz,hDia⟩ := localized_H_grid_diameter hPg hQg hPHalf hQ0 hLoc
  obtain ⟨U,hUH0,tH,hUn,hLocL,htH,hUtg,hUtHalf⟩ := localized_H_unit hH0 hH0g z hDia
  let P0 := tH+ᵥU
  have hP0n:P0.Nonempty := hUn.vadd_finset
  have hP0c:P0.card=U.card := by simp [P0]
  have hLocLog:Real.log H0.card-Real.log P0.card ≤ η*(n:ℝ)*blockLog L := by
    have H := log_card_loss_of_mul hH0 hUn (show 0 < ((11:ℕ)^d:ℝ) by positivity) (by exact_mod_cast hLocL)
    rw [hP0c]
    exact H.trans (hLoss n hnL).1
  have hDD:(H0+H0).Nonempty := hH0.add hH0
  have hDLog := log_card_upper_ratio hDD hH0 hDouble
  change Real.log (H0+H0).card-Real.log H0.card ≤ η*((L*n:ℕ):ℝ)*Real.log 2 at hDLog
  rw [nat_block_exp] at hDLog
  have hP0Sum:(P0+P0).Nonempty := hP0n.add hP0n
  have hP0Sub:P0⊆tH+ᵥH0 := translated_subset hUH0 tH
  have hSmallLog := log_sum_both_translated hP0n hP0n hP0Sub hP0Sub
  have hSmall:((P0+P0).card:ℝ) ≤ Real.exp (σ*(L*n:ℕ)*Real.log 2)*P0.card := by
    have hP0p:0 < (P0.card:ℝ) := by exact_mod_cast hP0n.card_pos
    apply (Real.log_le_log_iff (by exact_mod_cast hP0Sum.card_pos) (mul_pos (Real.exp_pos _) hP0p)).mp ?_
    rw [Real.log_mul (Real.exp_pos _).ne' hP0p.ne',Real.log_exp,nat_block_exp]
    have H := mul_le_mul_of_nonneg_right (show 2*η ≤ σ by linarith only [hησ]) hN
    linarith only [H,hSmallLog,hDLog,hLocLog]
  obtain ⟨H,hHP0,r,S,hH,hHL,hHigh⟩ := hRank n hnR P0 hP0n b hUtg hUtHalf hSmall
  have hHg := gridPoint_subset hUtg hHP0
  have hHHalf:∀x∈H,∀i,0 ≤ x i∧x i < 1 := fun x hx=>hUtHalf x (hHP0 hx)
  have hHC := hHP0.trans hP0Sub
  have hEt := mul_le_mul_of_nonneg_right hηγ hN
  have hAlog := log_card_ratio_le hPn hP0 hPC
  change Real.log P.card-Real.log (P∩(X+H0)).card ≤ η*((L*n:ℕ):ℝ)*Real.log 2 at hAlog
  rw [nat_block_exp] at hAlog
  have hBlog := log_card_ratio_le hQn hQ0 hQC
  change Real.log Q.card-Real.log (Q∩H0).card ≤ η*((L*n:ℕ):ℝ)*Real.log 2 at hBlog
  rw [nat_block_exp] at hBlog
  have hProdLog := bsg_log_product hH0 hX hPn hProd
  change Real.log H0.card+Real.log X.card-Real.log P.card ≤ η*((L*n:ℕ):ℝ)*Real.log 2 at hProdLog
  rw [nat_block_exp] at hProdLog
  obtain ⟨A',hA'P,B',hB'Q,t,hA'n,hB'n,ht,hBHalf,hBC,hBLoss,R,hR,hPlane⟩ := 
    actual_pair_geometry hd hd0 b hL4 hn0 γ ζ hγ hζ hγζ' hC P Q H0 X H hPn hQn hH0 hX hPg hQg hHg hPHalf hQCent hHHalf tH hHC r S hH hHigh hP0 hQ0
      (by linarith only [hAlog,hEt]) (by linarith only [hBlog,hEt]) (by linarith only [hHL,hLocLog,hEt])
      (by linarith only [hDLog,hEt]) (by linarith only [hProdLog,hEt])
  let τ := 8*γ+10*γ/ζ
  have hBCards:δ^τ*(Q.card:ℝ) ≤ B'.card := by
    apply card_ratio_of_log_loss hQn hB'n
    change Real.log Q.card-Real.log B'.card  ≤  τ*((L*n:ℕ):ℝ)*Real.log 2
    rw [nat_block_exp]
    exact hBLoss
  have hBMass := comparable_mass_ratio hB'Q v c hc hv' hδ hBCards hMass
  have hHalf:δ^γ ≤ 1/2 := by
    rw [dyScale_pow_exp]
    have hL2:Real.log 2 ≤ γ*(n:ℝ)*blockLog L := ((hLoss n hnL).2).trans (by linarith only [hEt])
    have hExp:-(γ*Real.log 2)*(j:ℝ) ≤  -Real.log 2 := by
      have he := nat_block_exp L n γ
      change γ*((L*n:ℕ):ℝ)*Real.log 2=γ*(n:ℝ)*blockLog L at he
      change -(γ*Real.log 2)*((L*n:ℕ):ℝ) ≤  -Real.log 2
      linarith only [he,hL2]
    have hI := Real.exp_le_exp.mpr hExp
    simpa [Real.exp_neg,Real.exp_log (by norm_num:0 < (2:ℝ))] using hI
  have hτγ:τ=8*γ+ζ/100 := by
    unfold τ γ
    field_simp [hζ.ne'] <;> ring
  have hExpBudget:γ+τ+2*ε ≤ ζ := by
    calc
      _ ≤ γ+τ+γ := by linarith only [hε2]
      _ = 10*γ+ζ/100 := by rw [hτγ];ring
      _ ≤ 10*(ζ/1000)+ζ/100 := add_le_add_right (mul_le_mul_of_nonneg_left hγζ (by norm_num)) _
      _ ≤ ζ := by linarith only [hζ]
  have hFinalMass:δ^ζ ≤ ∑y∈B',v y := by
    calc
      _ ≤ δ^(γ+(τ+2*ε)) := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hExpBudget])
      _=δ^γ*δ^(τ+2*ε) := Real.rpow_add hδ _ _
      _ ≤ (1/2:ℝ)*δ^(τ+2*ε) := mul_le_mul_of_nonneg_right hHalf (Real.rpow_nonneg hδ.le _)
      _ ≤ _ := by linarith only [hBMass]
  refine ⟨A',hA'P.trans hPA,B',hB'Q.trans hQB,t,hA'n,hB'n,
    fun x hx=>ha.trans_le (hu' x (hA'P hx)).1,fun x hx=>hc.trans_le (hv' x (hB'Q hx)).1,ht,hBHalf,hBC,hFinalMass,R,hR,?_⟩
  intro i hi
  exact (hPlane i hi).imp (log_to_branch_lower (hR.2 i hi).1 ζ) id
end
end R339.CSWZ
