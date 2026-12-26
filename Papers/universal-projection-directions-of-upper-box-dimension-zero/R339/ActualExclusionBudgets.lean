import R339.ActualThresholdSchedule
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3500000

def binNumber (d B N:ℕ):ℕ:=(d+2)*(B*N)
def binSlope (d B:ℕ):ℝ:=((d+2:ℕ):ℝ)*(B:ℝ)
lemma binNumber_cast (d B N:ℕ):(binNumber d B N:ℝ)=binSlope d B*(N:ℝ):=by unfold binNumber binSlope;push_cast;ring
lemma binNumber_pos {d B N:ℕ}(hB:0<B)(hN:0<N):0<binNumber d B N:=by unfold binNumber;positivity

lemma actual_loss_bound {d B:ℕ}(hB:0<B):
    ∀ᶠ N:ℕ in atTop,(sourceCells d (B*N)).card*dyScale (binNumber d B N)≤ captureThreshold N/2:=by
  have hT:Tendsto (fun N:ℕ=>((3:ℝ)^d)*((N:ℝ)^2*(((2:ℝ)⁻¹)^(2*B))^N)) atTop (nhds 0):=by
    have hQ:((2:ℝ)⁻¹)^(2*B)<1:=pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    simpa only [mul_zero] using (tendsto_pow_const_mul_const_pow_of_lt_one 2 (by positivity) hQ).const_mul ((3:ℝ)^d)
  filter_upwards [eventually_ge_atTop (1:ℕ),hT.eventually (Iio_mem_nhds (by norm_num:0<(1/2:ℝ)))] with N hN hLoss
  have hNr:0<(N:ℝ):=by exact_mod_cast (show 0<N by omega)
  have hCard:(sourceCells d (B*N)).card≤(3:ℝ)^d*((2:ℝ)^(B*N))^d:=by exact_mod_cast sourceCells_card d (B*N)
  have hEq:((2:ℝ)^(B*N))^d*dyScale (binNumber d B N)=(((2:ℝ)⁻¹)^(2*B))^N:=by
    unfold binNumber dyScale
    rw [Nat.add_mul,pow_add,←pow_mul]
    have he:d*(B*N)=B*N*d:=by ring
    rw [he,inv_pow,←mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
    rw [←Nat.mul_assoc,pow_mul]
  have hUp:(sourceCells d (B*N)).card*dyScale (binNumber d B N)≤(3:ℝ)^d*(((2:ℝ)⁻¹)^(2*B))^N:=by
    refine (mul_le_mul_of_nonneg_right hCard (dyScale_pos _).le).trans_eq ?_
    rw [mul_assoc,hEq]
  unfold captureThreshold
  refine hUp.trans ?_
  rw [show ((N:ℝ)^2)⁻¹/2=(1/2)/((N:ℝ)^2) by ring]
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith [hLoss]

lemma actual_stage_budgets {D d B M N:ℕ}(hD:0<D)(hB:0<B)(hN:0<N)
    (C:ℝ≥0∞)(t:NNReal)(ε:ℝ)
    (hM1:4*binSlope d B≤(M:ℝ))
    (hM2:4*C.toReal*(2:ℝ)^(t:ℝ)*binSlope d B≤(M:ℝ))
    (hBudget:(M:ℝ)*spreadConst D B M*((N:ℝ)+1)^10≤(baseScale B N)^(-ε)):
    let J:=binNumber d B N
    spreadConst D B M*(J:ℝ)/(captureThreshold N)≤(baseScale B N)^(-ε) ∧
    (baseScale B N)^ε≤ captureThreshold N/(4*(J:ℝ)) ∧
    4*C.toReal*(2:ℝ)^(t:ℝ)*(J:ℝ)/(captureThreshold N)≤(baseScale B N)^(-ε):=by
  dsimp only
  let J:=binNumber d B N
  let C₀:=spreadConst D B M
  let L:=binSlope d B
  let τ:=captureThreshold N
  let δ:=baseScale B N
  have hδ:0<δ:=baseScale_pos _ _
  have hτ:0<τ:=by unfold τ captureThreshold;positivity
  have hC₀:1≤C₀:=spreadConst_ge_one hD hB
  have hC₀n:0≤C₀:=by linarith
  have hNr:0<(N:ℝ):=by exact_mod_cast hN
  have hJr:0<(J:ℝ):=by exact_mod_cast binNumber_pos (d:=d) hB hN
  have hL:0<L:=by unfold L binSlope;positivity
  have hPow:(N:ℝ)^3≤((N:ℝ)+1)^10:=
    (pow_le_pow_left₀ hNr.le (by linarith) 3).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have he:(J:ℝ)/τ=L*(N:ℝ)^3:=by
    unfold J L τ captureThreshold
    rw [binNumber_cast,div_inv_eq_mul]
    ring
  have hM:0≤(M:ℝ):=Nat.cast_nonneg _
  have hFirst:C₀*(J:ℝ)/τ≤ δ^(-ε):=by
    rw [mul_div_assoc,he]
    refine (show C₀*(L*(N:ℝ)^3)≤(M:ℝ)*C₀*((N:ℝ)+1)^10 from ?_).trans hBudget
    have H:L≤(M:ℝ):=by linarith
    have H1:=mul_le_mul H hPow (by positivity) hM
    nlinarith [mul_le_mul_of_nonneg_left H1 hC₀n]
  have hFull:4*(J:ℝ)/τ≤ δ^(-ε):=by
    rw [mul_div_assoc,he]
    refine (show 4*(L*(N:ℝ)^3)≤(M:ℝ)*C₀*((N:ℝ)+1)^10 from ?_).trans hBudget
    have H:=mul_le_mul hM1 hPow (by positivity) hM
    have H2:(M:ℝ)*((N:ℝ)+1)^10≤(M:ℝ)*C₀*((N:ℝ)+1)^10:=by
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hM hC₀) (by positivity)
    linarith [H.trans H2]
  have hSecond:δ^ε≤τ/(4*(J:ℝ)):=by
    have hP:0<δ^ε:=Real.rpow_pos_of_pos hδ _
    have hR:0<4*(J:ℝ)/τ:=div_pos (by positivity) hτ
    rw [Real.rpow_neg hδ.le] at hFull
    have H:((δ^ε)⁻¹)⁻¹≤(4*(J:ℝ)/τ)⁻¹:=(inv_le_inv₀ (inv_pos.mpr hP) hR).mpr hFull
    rw [inv_inv,inv_div] at H
    exact H
  have hThird:4*C.toReal*(2:ℝ)^(t:ℝ)*(J:ℝ)/τ≤ δ^(-ε):=by
    rw [mul_div_assoc,he]
    refine (show 4*C.toReal*(2:ℝ)^(t:ℝ)*(L*(N:ℝ)^3)≤(M:ℝ)*C₀*((N:ℝ)+1)^10 from ?_).trans hBudget
    have H:=mul_le_mul hM2 hPow (by positivity) hM
    have H2:(M:ℝ)*((N:ℝ)+1)^10≤(M:ℝ)*C₀*((N:ℝ)+1)^10:=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hM hC₀) (by positivity)
    nlinarith [H.trans H2]
  exact ⟨hFirst,hSecond,hThird⟩
end
end R339.Actual
