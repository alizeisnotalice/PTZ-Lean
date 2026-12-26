import R339.CSWZStickyABCReceiver
namespace R339.CSWZ
open R339.Actual Finset Set Filter MeasureTheory Metric
open scoped Classical BigOperators Pointwise Topology
noncomputable section
set_option maxHeartbeats 8000000

theorem weightedABC_mono_parameters {k m l:ℕ}{α αmax β βmin γ γmin χ:ℝ}(hα:α ≤ αmax)(hβ0:0 ≤ βmin)(hβ:βmin ≤ β)
    (hγ:γmin ≤ γ)(hχ:0 < χ)(H:WeightedABCAt k m l αmax βmin γmin χ):WeightedABCAt k m l α β γ χ:=by
  intro A hA hAg hAb hAc Y hY hYg hYb hYF I _ center cells F hF w hw hM hCenter hCell hS
  let δ:=dyScale l
  have hδ:=dyScale_pos l
  have hδ1:=dyScale_le_one l
  have hC:1 ≤ δ^(-χ):=by simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (show -χ ≤ 0 by linarith)
  exact H A hA hAg hAb (hAc.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith only [hα]))) Y hY hYg hYb
    (discreteFrostman_mono_exp hδ hβ0 hβ hC hYF) center cells F hF w hw hM hCenter hCell
    (weighted_indexed_gamma_mono hγ (Real.rpow_nonneg hδ.le _) hS)

lemma sticky_half_scale (j:ℕ):
    let n:=j/2
    let l:=j-n
    n ≤ l∧l ≤ j∧l ≤ n+1∧dyScale j=dyScale n*dyScale l∧dyScale n ≤ 2*dyScale l∧
      dyScale l ≤ (dyScale j)^(1/2:ℝ)∧(dyScale j)^(1/2:ℝ) ≤ dyScale n∧
      dyScale n ≤ 2*(dyScale j)^(1/2:ℝ)∧(dyScale j)^(1/2:ℝ) ≤ 2*dyScale l:=by
  let n:=j/2
  let l:=j-n
  let δ:=dyScale j
  let Δ:=dyScale n
  let s:=dyScale l
  have hn:n ≤ l:=by unfold n l;omega
  have hl:l ≤ j:=by unfold l;omega
  have hnl:l ≤ n+1:=by unfold n l;omega
  have hδ:δ=Δ*s:=by unfold δ Δ s;rw [←dyScale_mul];congr 1;unfold n l;omega
  have hSD:s ≤ Δ:=dyScale_le _ _ hn
  have hDS:Δ ≤ 2*s:=by
    have H:=dyScale_le l (n+1) hnl
    rw [dyScale_succ] at H
    linarith only [H]
  have hS:=dyScale_pos l
  have hD:=dyScale_pos n
  have hδ0:=dyScale_pos j
  have hSqrt:δ^(1/2:ℝ)=Real.sqrt δ:=by rw [Real.sqrt_eq_rpow]
  have hS1:s ≤ Real.sqrt δ:=by
    apply (Real.le_sqrt hS.le hδ0.le).mpr
    change s^2≤δ
    rw [hδ]
    nlinarith only [mul_le_mul_of_nonneg_right hSD hS.le]
  have hD1:Real.sqrt δ ≤ Δ:=by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨hD.le,?_⟩
    change δ≤Δ^2
    rw [hδ]
    nlinarith only [mul_le_mul_of_nonneg_left hSD hD.le]
  have hD2:Δ ≤ 2*Real.sqrt δ:=by linarith only [hDS,hS1]
  have hS2:Real.sqrt δ ≤ 2*s:=by linarith only [hD1,hDS]
  exact ⟨hn,hl,hnl,hδ,hDS,hSqrt.symm ▸ hS1,hSqrt.symm ▸ hD1,hSqrt.symm ▸ hD2,hSqrt.symm ▸ hS2⟩

lemma sticky_half_powers (j:ℕ){t:ℝ}(ht:0 ≤ t):
    let δ:=dyScale j
    let Δ:=dyScale (j/2)
    let s:=dyScale (j-j/2)
    s^(-t) ≤ (2:ℝ)^t*δ^(-t/2)∧Δ^t ≤ (2:ℝ)^t*δ^(t/2)∧Δ^(-t) ≤ δ^(-t/2):=by
  let δ:=dyScale j
  let Δ:=dyScale (j/2)
  let s:=dyScale (j-j/2)
  have hδ:=dyScale_pos j
  have hS:=dyScale_pos (j-j/2)
  have hD:=dyScale_pos (j/2)
  obtain ⟨hn,hl,hnl,hδE,hDS,hS1,hD1,hD2,hS2⟩:=sticky_half_scale j
  have hQ:(δ^(1/2:ℝ))/2 ≤ s:=by linarith only [hS2]
  have hQ0:0 < (δ^(1/2:ℝ))/2:=by positivity
  refine ⟨?_,?_,?_⟩
  · calc
      _ ≤ ((δ^(1/2:ℝ))/2)^(-t):=Real.rpow_le_rpow_of_nonpos hQ0 hQ (neg_nonpos.mpr ht)
      _=(2:ℝ)^t*δ^(-t/2):=by
        rw [Real.div_rpow (Real.rpow_nonneg hδ.le _) (by norm_num),←Real.rpow_mul hδ.le,Real.rpow_neg (by norm_num:0 ≤ (2:ℝ))]
        rw [show (1/2:ℝ)*(-t)= -t/2 by ring,div_inv_eq_mul,mul_comm]
  · calc
      _ ≤ (2*(δ^(1/2:ℝ)))^t:=Real.rpow_le_rpow hD.le hD2 ht
      _=_:=by rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hδ.le _),←Real.rpow_mul hδ.le,show (1/2:ℝ)*t=t/2 by ring]
  · calc
      _ ≤ (δ^(1/2:ℝ))^(-t):=Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hδ _) hD1 (neg_nonpos.mpr ht)
      _=_:=by rw [←Real.rpow_mul hδ.le,show (1/2:ℝ)*(-t)= -t/2 by ring]

end
end R339.CSWZ
