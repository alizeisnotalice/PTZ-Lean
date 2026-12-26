import R339.CSWZFurstLocalGain
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

/-- Actual regular multiscale path inequality with finite reserve
budget and genuine telescoping of zoomed direction cardinalities. -/
theorem actual_sticky_path {k m Jbase l:ℕ}(hl:0 < l)(t γ u b κ:ℝ)(ht:0 ≤ t)(hu:0 ≤ u)(hb:0 < b)(hκ:0 ≤ κ)(hκu:u≤b*κ)
    (hCommon:RegularCommonAt k m l t γ u b):
    let N:=(Jbase+2)*(k+m+k*m)
    let K:=regularStepLoss (k+m) N t
    ∀h j:ℕ,(h+2)*l≤j→j≤Jbase→∀C:ℝ,1≤C→(K*C)^(2^(h+1))≤(dyScale l)^(-b)→
    ∀P:Finset (Param (k+m)),RegularGridSupport j P t C→
    ∀M:ℕ,0<M→∀S:Param (k+m)→Finset (Lattice (k*m)),
      (∀p∈P,(S p).card=M)→
      (∀p∈P,∀g∈S p,gridCenter (dyScale j) g∈unitCube (k*m))→
      (∀p∈P,directionGridSpread j (S p) γ C)→
      StickyPathWitness k m j l h M N P S u κ:=by
  let N:=(Jbase+2)*(k+m+k*m)
  let K:=regularStepLoss (k+m) N t
  dsimp only
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
    intro j hj hjB C hC hReserve P hReg M hM S hS hDir hSp
    let n:=j-l
    have hl2:2*l≤j:=(Nat.mul_le_mul_right l (by omega:2≤h+2)).trans hj
    have hnl:l≤n:=by unfold n;omega
    have hnj:n≤j:=Nat.sub_le _ _
    have he:j-n=l:=Nat.sub_sub_self (by omega)
    have hK:1≤K:=(regularStepLoss_bounds (k+m) N t).1
    obtain ⟨hN,hMN⟩:=actual_grid_configuration_bound hjB P hReg.1 hReg.2.1 hReg.2.2.1 S M hS hDir
    obtain ⟨R⟩:=actual_furst_regular_step hnj hnl P S M N hM hMN hN t γ C ht hC hReg hS hDir hSp
    let D:=R.split
    by_cases h0:h=0
    · obtain ⟨q,hq⟩:=R.coarse_regular.1
      obtain ⟨p,hp,g,hHz,hMz,hCap,hCount,hSize⟩:=regular_step_first_witness he R q hq
      refine ⟨p,hp,g,D.Hz q,D.Mz q,hHz,hMz,hCap,hCount,hSize,?_⟩
      have hF:M≤(affineGridFamily j P S).card:=by rw [←hS p hp];exact affineGridFamily_shading_lower hp
      have hR:((D.Mz q:ℝ)/(stickyDirectionCap k m l:ℝ))^κ≤1:=Real.rpow_le_one (by positivity)
        ((div_le_one (by unfold stickyDirectionCap;positivity)).mpr (by exact_mod_cast hCap)) hκ
      rw [h0]
      simpa using hR.trans ((le_div_iff₀ (by exact_mod_cast hM)).mpr (by simpa using (show (M:ℝ)≤(affineGridFamily j P S).card by exact_mod_cast hF)))
    · let h':=h-1
      have hE:h=h'+1:=by unfold h';omega
      have hnLower:(h'+2)*l≤n:=by
        have H: (h'+2)*l+l≤j:=by rw [show (h'+2)*l+l=(h+2)*l by rw [hE];ring];exact hj
        unfold n
        omega
      let C1:=K*C^2
      have hC1:1≤C1:=one_le_mul_of_one_le_of_one_le hK (one_le_pow₀ hC)
      rw [hE] at hReserve
      have hR1:=sticky_reserve_next hK hC (h'+1) hReserve
      have hReady:C1≤(dyScale l)^(-b):=hR1.1
      have hRchild:(K*C1)^(2^(h'+1))≤(dyScale l)^(-b):=hR1.2
      have hCoarseSp:∀q∈D.Q,directionGridSpread n (D.T q) γ C1:=by
        intro q hq
        have hKA: (furstLoss N:ℝ)≤K:=(regularStepLoss_bounds (k+m) N t).2.2.2.2.2.1
        have hCsq:C≤C^2:=by nlinarith only [hC,mul_nonneg (show 0≤C by linarith) (sub_nonneg.mpr hC)]
        exact directionGridSpread_mono_constant (mul_le_mul hKA hCsq (by linarith) (by linarith)) (D.T_spread q hq)
      obtain ⟨q,hq,gNext,Hnext,Mnext,hHnext,hMnext,hCapNext,hNext,hNextSize,hRec⟩:=
        ih h' (by omega) n hnLower (hnj.trans hjB) C1 hC1 hRchild D.Q R.coarse_regular D.Mc D.Mc_pos D.T D.T_card R.coarse_dir hCoarseSp
      obtain ⟨p,hp,g,hHz,hMz,hCap,hCount,hSize⟩:=regular_step_first_witness he R q hq
      have hGain:=regular_step_local_gain hnl he hC R q hq b u κ hb hu hκ hκu hReady hCommon gNext Hnext Mnext hHnext hMnext hNext hNextSize
      let Fz:ℝ:=(affineGridFamily (j-n) (zoomPoints n q (D.W q)) (zoomShadings n q (D.Z q))).card
      let Fc:ℝ:=(affineGridFamily n D.Q D.T).card
      let F0:ℝ:=(affineGridFamily j P S).card
      let L:ℝ:=2*(stickyDirectionLoss N:ℝ)^κ
      have hPmon:(affineGridFamily j R.P0 S).card≤(affineGridFamily j P S).card:=Finset.card_le_card (affineGridFamily_mono R.P0_sub (fun _ _=>Finset.Subset.refl _))
      have hPro:=D.product q hq
      have hProdN: (affineGridFamily n D.Q D.T).card*(affineGridFamily (j-n) (zoomPoints n q (D.W q)) (zoomShadings n q (D.Z q))).card*M
          ≤furstProductLoss k m N*(affineGridFamily j P S).card*D.Mc*D.Mz q:=
        hPro.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hPmon)))
      have hProd':Fc*Fz*(M:ℝ)≤(furstProductLoss k m N:ℝ)*F0*(D.Mc:ℝ)*(D.Mz q:ℝ):=by unfold Fc Fz F0;exact_mod_cast hProdN
      have hPL:0<(furstProductLoss k m N:ℝ):=by unfold furstProductLoss furstLoss;positivity
      have hL:0<L:=by unfold L stickyDirectionLoss furstLoss;positivity
      have hRec':(dyScale l)^(-u*(h':ℝ))*((Mnext:ℝ)/(stickyDirectionCap k m l:ℝ))^κ≤((furstProductLoss k m N:ℝ)*L)^h'*(Fc/(D.Mc:ℝ)):=by
        convert hRec using 1 <;> unfold stickyPathLoss L Fc <;> ring
      have H:=sticky_path_scalar_step (δ:=dyScale l) (u:=u) (κ:=κ) (m:=(D.Mz q:ℝ)) (mn:=(Mnext:ℝ))
        (Dmax:=(stickyDirectionCap k m l:ℝ)) (Fc:=Fc) (Fz:=Fz) (F0:=F0) (Mc:=(D.Mc:ℝ)) (M:=(M:ℝ))
        (P:=(furstProductLoss k m N:ℝ)) (L:=L) (h:=h') (dyScale_pos l) (by exact_mod_cast hMz) (by exact_mod_cast hMnext)
        (by unfold stickyDirectionCap;positivity) (by exact_mod_cast hM) (by exact_mod_cast D.Mc_pos) hPL hL
        (by unfold F0;positivity) (by unfold Fz;positivity) (by unfold Fc;positivity) hκ hProd' hRec' hGain
      refine ⟨p,hp,g,D.Hz q,D.Mz q,hHz,hMz,hCap,hCount,hSize,?_⟩
      rw [hE]
      convert H using 1 <;> unfold stickyPathLoss L F0 <;> ring

end
end R339.CSWZ
