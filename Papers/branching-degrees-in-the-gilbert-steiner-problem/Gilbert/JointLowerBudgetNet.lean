import Gilbert.JointLowerBudgetSize
namespace GS.JointLower
open Set Filter
open scoped Topology BigOperators
noncomputable section
set_option maxHeartbeats 2000000

def netBudget (q k m M:ℕ) (B ξ:ℝ): ℝ:=
  ((2*(M:ℝ)+1)^q*(k+1))*Real.exp (-(m:ℝ)*ξ^2/(2*((q:ℝ)+B)^2))

def pairBudget (q k m:ℕ):ℝ:=
  2*(m:ℝ)^2*Real.exp (-(3/5:ℝ)*q)/(m-k+1:ℕ)

/-- Finite net budget: the entropy of the actual grid and threshold table
is quadratic, and m≫q^4 suffices with all constants fixed. -/
lemma netBudget_small {q k m:ℕ} {B ξ:ℝ} (hξ:0 < ξ) (hB:0 ≤ B)
    (hq:1 ≤ q) (hBq:B ≤ q) (hk:0 < k) (hkm:k ≤ m)
    (hlog:Real.log (2*(k:ℝ)) ≤ (q:ℝ)/2)
    (hbig:8*(4/ξ+10)/ξ^2*(q:ℝ)^4 ≤ k):
    netBudget q k m (gridM q ξ) B ξ < 1/4:=by
  let M:=gridM q ξ
  let D:ℝ:=4/ξ+5
  have hD:0 < D:=by unfold D;positivity
  have hqR:(1:ℝ) ≤ q:=by exact_mod_cast hq
  have hqp:(0:ℝ) < q:=by linarith
  have hkR:(0:ℝ) < k:=by exact_mod_cast hk
  have hm:0 < (m:ℝ):=by exact_mod_cast (hk.trans_le hkm)
  have hM:=gridM_bounds q hξ
  have hM' :2*(M:ℝ)+1 ≤ D*q:=by
    have Hbound : (M:ℝ) ≤ 2*(q:ℝ)/ξ+2 := hM.2.2
    have E:D*q=4*(q:ℝ)/ξ+5*(q:ℝ):=by dsimp [D];ring
    rw [E]
    have H:=mul_le_mul_of_nonneg_left hqR (show 0 ≤ (5:ℝ) by norm_num)
    calc
      _ ≤ 2*(2*(q:ℝ)/ξ+2)+1:=by linarith only [Hbound]
      _ = 4*(q:ℝ)/ξ+5:=by ring
      _ ≤ _:=add_le_add_left (by linarith only [H]) _
  have hbase:0 < 2*(M:ℝ)+1:=by positivity
  have hlogM:Real.log (2*(M:ℝ)+1) ≤ D*q:=by
    linarith [Real.log_le_sub_one_of_pos hbase,hM']
  have hlogK:Real.log ((k:ℝ)+1) ≤ (q:ℝ)/2:=by
    apply le_trans (Real.log_le_log (by positivity) ?_) hlog
    have H:(1:ℝ) ≤ k:=by exact_mod_cast hk
    linarith
  have hentropy:(q:ℝ)*Real.log (2*(M:ℝ)+1)+Real.log ((k:ℝ)+1) ≤ (D+1)*(q:ℝ)^2:=by
    have H:=mul_le_mul_of_nonneg_left hlogM hqp.le
    nlinarith [mul_nonneg hqp.le (sub_nonneg.mpr hqR)]
  have hden:0 < 2*((q:ℝ)+B)^2:=by positivity
  have hdenUpper:2*((q:ℝ)+B)^2 ≤ 8*(q:ℝ)^2:=by
    have H: (q:ℝ)+B ≤ 2*(q:ℝ):=by linarith
    nlinarith [(sq_le_sq₀ (by positivity : 0 ≤ (q:ℝ)+B) (by positivity : 0 ≤ 2*(q:ℝ))).mpr H]
  have hbudget:(D+5)*(q:ℝ)^2 ≤ (m:ℝ)*ξ^2/(2*((q:ℝ)+B)^2):=by
    apply (le_div_iff₀ hden).mpr
    have H:=mul_le_mul_of_nonneg_left hdenUpper (show 0 ≤ (D+5)*(q:ℝ)^2 by positivity)
    have Hm:(k:ℝ) ≤ m:=by exact_mod_cast hkm
    have hB':8*(D+5)/ξ^2*(q:ℝ)^4 ≤ (m:ℝ):=by
      change 8*((4/ξ+5)+5)/ξ^2*(q:ℝ)^4 ≤ (m:ℝ)
      convert hbig.trans Hm using 2 <;> ring
    have Heq:8*(D+5)/(ξ^2)*(q:ℝ)^4*ξ^2 = (D+5)*(q:ℝ)^2*(8*(q:ℝ)^2):=by
      field_simp [hξ.ne'];ring
    exact H.trans (by rw [←Heq];exact mul_le_mul_of_nonneg_right hB' (sq_nonneg _))
  have he:netBudget q k m M B ξ ≤ Real.exp (-4):=by
    unfold netBudget
    rw [←Real.exp_log hbase,←Real.exp_nat_mul,show (k:ℝ)+1=Real.exp (Real.log ((k:ℝ)+1)) by rw [Real.exp_log (by positivity)],
      ←Real.exp_add,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    -- cast normalization in the product k+1 as above
    have ht := sub_le_sub hentropy hbudget
    have hq2 := (sq_le_sq₀ (by norm_num:0 ≤ (1:ℝ)) hqp.le).mpr hqR
    calc
      _ = (q:ℝ)*Real.log (2*(M:ℝ)+1)+Real.log ((k:ℝ)+1)-(m:ℝ)*ξ^2/(2*((q:ℝ)+B)^2):=by ring
      _ ≤ (D+1)*(q:ℝ)^2-(D+5)*(q:ℝ)^2:=ht
      _ = -4*(q:ℝ)^2:=by ring
      _ ≤ -4:=by nlinarith [hq2]
  have he4:Real.exp (-4) < (1/4:ℝ):=by
    rw [Real.exp_neg,one_div]
    exact (inv_lt_inv₀ (Real.exp_pos _) (by norm_num : 0 < (4:ℝ))).mpr (by linarith [Real.add_one_le_exp (4:ℝ)])
  exact he.trans_lt he4

theorem netBudget_eventually (q:ℕ→ℕ) (a:ℕ→ℝ) (hq:Tendsto q atTop atTop)
    (ha:∀ i,0 < a i) (ha0:Tendsto a atTop (𝓝 0)) {c ξ B:ℝ} (hc:0 < c) (hc1:c < 1)
    (hξ:0 < ξ) (hB:0 ≤ B):
    ∀ᶠ j in atTop,netBudget (q j) (targetK (q j) c (a j))
      (sampleK (q j) (targetK (q j) c (a j))) (gridM (q j) ξ) B ξ < 1/4 := by
  have hqR:Tendsto (fun j=> (q j:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp hq
  filter_upwards [hq.eventually (eventually_ge_atTop (1:ℕ)),hqR.eventually (eventually_ge_atTop B),
    target_eventually_pos q a hq ha ha0 hc,
    targetK_superpoly q a hq ha ha0 hc 4 (8*(4/ξ+10)/ξ^2) (by positivity)] with j hq1 hBq hk hbig
  have H:=target_log_upper (q:=q j) (c:=c) (a:=a j) (Nat.cast_nonneg _) hc hc1.le (ha j)
    (show 0 < targetN (q j) c (a j) by unfold targetN;omega)
  unfold targetN at H
  push_cast at H
  exact netBudget_small hξ hB hq1 hBq hk (sampleK_lower ..) H hbig

/-- Expurgation error. Oversampling is only k/q rounded upwards, and the
fixed .6q correlation Chernoff exponent beats the exact q/2 log n bound. -/
lemma pairBudget_le {q k:ℕ} (hq:0 < q) (hk:0 < k)
    (hr:(sampleK q k:ℝ)/(k:ℝ) ≤ 2)
    (hlog:Real.log (2*(k:ℝ)) ≤ (q:ℝ)/2):
    pairBudget q k (sampleK q k) ≤ 4*(q:ℝ)*Real.exp (-(q:ℝ)/10):=by
  let m:=sampleK q k
  have hqR:(0:ℝ) < q:=by exact_mod_cast hq
  have hkR:(0:ℝ) < k:=by exact_mod_cast hk
  have hmR:(0:ℝ) < m:=by exact_mod_cast (hk.trans_le (sampleK_lower q k))
  have hm2:(m:ℝ) ≤ 2*(k:ℝ):=(div_le_iff₀ hkR).mp hr
  have hden0:0 < ((m-k+1:ℕ):ℝ):=by positivity
  have hden:(k:ℝ)/q ≤ ((m-k+1:ℕ):ℝ):=by
    have H: (k:ℝ)/q ≤ ((m-k:ℕ):ℝ):=(sampleK_extra_bounds (q:=q) (k:=k) hq).1
    push_cast
    linarith
  have hkexp:2*(k:ℝ) ≤ Real.exp ((q:ℝ)/2):=by
    rw [←Real.exp_log (show 0 < 2*(k:ℝ) by positivity)]
    exact Real.exp_le_exp.mpr hlog
  have hfactor:2*(m:ℝ)^2/((m-k+1:ℕ):ℝ) ≤ 8*(k:ℝ)*q:=by
    apply (div_le_iff₀ hden0).mpr
    have hs:=(sq_le_sq₀ hmR.le (show 0 ≤ 2*(k:ℝ) by positivity)).mpr hm2
    have H:=mul_le_mul_of_nonneg_left hden (show 0 ≤ 8*(k:ℝ)*q by positivity)
    have he:8*(k:ℝ)*q*((k:ℝ)/q)=8*(k:ℝ)^2:=by field_simp;ring
    rw [he] at H
    nlinarith only [hs,H]
  unfold pairBudget
  change 2*(m:ℝ)^2*Real.exp (-(3/5:ℝ)*q)/(m-k+1:ℕ) ≤ _
  rw [mul_div_assoc,show 2*(m:ℝ)^2*(Real.exp (-(3/5:ℝ)*q)/((m-k+1:ℕ):ℝ)) =
    (2*(m:ℝ)^2/((m-k+1:ℕ):ℝ))*Real.exp (-(3/5:ℝ)*q) by ring]
  calc
    _ ≤ 8*(k:ℝ)*q*Real.exp (-(3/5:ℝ)*q):=mul_le_mul_of_nonneg_right hfactor (Real.exp_pos _).le
    _ ≤ 4*(q:ℝ)*Real.exp ((q:ℝ)/2)*Real.exp (-(3/5:ℝ)*q):=by
      have H:=mul_le_mul_of_nonneg_left hkexp (show 0 ≤ 4*(q:ℝ)*Real.exp (-(3/5:ℝ)*q) by positivity)
      convert H using 1 <;> ring
    _=_:=by rw [mul_assoc,←Real.exp_add]; congr 2;ring

theorem pairBudget_eventually (q:ℕ→ℕ) (a:ℕ→ℝ) (hq:Tendsto q atTop atTop)
    (ha:∀ i,0 < a i) (ha0:Tendsto a atTop (𝓝 0)) {c:ℝ} (hc:0 < c) (hc1:c < 1):
    ∀ᶠ j in atTop,pairBudget (q j) (targetK (q j) c (a j))
      (sampleK (q j) (targetK (q j) c (a j))) < 1/4 := by
  have hqR:Tendsto (fun j=> (q j:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp hq
  have hT:Tendsto (fun j=> 4*(q j:ℝ)*Real.exp (-(q j:ℝ)/10)) atTop (𝓝 0):=by
    have H: Tendsto (fun x:ℝ=> x*Real.exp (-(x/10))) atTop (𝓝 0):=by
      convert tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1/10) (by norm_num) using 1
      funext x
      rw [Real.rpow_one]
      congr 1
      ring
    simpa [mul_assoc,neg_div] using (H.comp hqR).const_mul 4
  filter_upwards [hq.eventually (eventually_ge_atTop (1:ℕ)),target_eventually_pos q a hq ha ha0 hc,
    (sampleK_ratio_tendsto q a hq ha ha0 hc).eventually_lt_const (show (1:ℝ) < 2 by norm_num),
    hT.eventually_lt_const (show 0 < (1/4:ℝ) by norm_num)] with j hq1 hk hr ht
  have H:=target_log_upper (q:=q j) (c:=c) (a:=a j) (Nat.cast_nonneg _) hc hc1.le (ha j)
    (show 0 < targetN (q j) c (a j) by unfold targetN;omega)
  unfold targetN at H
  push_cast at H
  exact (pairBudget_le (by omega) hk hr.le H).trans_lt ht

end
end GS.JointLower
