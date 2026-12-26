import R339.CSWZBSGAsymptotic
namespace R339.CSWZ
open R339.Actual Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 3000000

lemma half_integer_away (z:ℤ): (1:ℝ)/2 ≤ |(z:ℝ)-1/2|:=by
  by_cases h:z ≤ 0
  · rw [le_abs]
    right
    have H:(z:ℝ) ≤ 0:=by exact_mod_cast h
    linarith
  · rw [le_abs]
    left
    have H:(1:ℝ) ≤ z:=by exact_mod_cast (show 1 ≤ z by omega)
    linarith

/-- One common dyadic coarse mesh for every local covariance
configuration. Both coarse and fine boundaries avoid zero by
half a fine cell. The aligned common box contains the prescribed
mass window and is small enough on the scale of active variances. -/
theorem common_dyadic_gaussian_grid (T0 p:ℝ)(hT0:0 < T0)(hp:0 < p)(M:ℕ)(hM:0 < M):
    ∃u N:ℕ,∃a η:ℝ,0 < η∧ - (T0+4) ≤ a ∧ a ≤  -T0 ∧
      T0 < a+N*dyScale u ∧ a+N*dyScale u ≤ T0+4∧
      (T0+4)*dyScale u ≤ p∧
      (∀i:ℕ,η ≤ |a+i*dyScale u|)∧
      (∀i:ℕ,η ≤ |a+i*(dyScale u/M)|):=by
  have hGoal:0 < min 1 (p/(T0+4)):=lt_min zero_lt_one (by positivity)
  have hLim:Tendsto (fun u:ℕ=>dyScale u) atTop (𝓝 0):=by
    simpa [Real.rpow_one] using dyScale_pos_power_zero (show 0 < (1:ℝ) by norm_num)
  obtain ⟨u,hU⟩:=eventually_atTop.mp (hLim.eventually (gt_mem_nhds hGoal))
  let h:=dyScale u
  have hh:0 < h:=dyScale_pos u
  have hSmall:h < min 1 (p/(T0+4)):=hU u le_rfl
  have hh1:h ≤ 1:=(hSmall.trans_le (min_le_left _ _)).le
  have hBudget:(T0+4)*h ≤ p:=by
    have H:h < p/(T0+4):=hSmall.trans_le (min_le_right _ _)
    have H':h*(T0+4) < p:=(lt_div_iff₀ (by positivity)).mp H
    linarith
  have hM':0 < (M:ℝ):=by exact_mod_cast hM
  let K:=⌈T0/h⌉₊+1
  let N:=2*K+2
  let a:=-(K:ℝ)*h-h/(2*M)
  let η:=h/(2*M)
  have hη:0 < η:=by unfold η;positivity
  have hKLo:T0+h ≤ (K:ℝ)*h:=by
    have H:T0/h ≤ (⌈T0/h⌉₊:ℝ):=Nat.le_ceil _
    unfold K
    push_cast
    linarith [(div_le_iff₀ hh).mp H]
  have hKHi:(K:ℝ)*h ≤ T0+2*h:=by
    have H:(⌈T0/h⌉₊:ℝ) < T0/h+1:=Nat.ceil_lt_add_one (by positivity)
    unfold K
    push_cast
    have H':(⌈T0/h⌉₊:ℝ)-1 < T0/h:=by linarith
    linarith [(lt_div_iff₀ hh).mp H']
  have hηh:η ≤ h/2:=by
    unfold η
    apply div_le_div_of_nonneg_left hh.le (by norm_num) ?_
    have H:1 ≤ (M:ℝ):=by exact_mod_cast Nat.succ_le_of_lt hM
    linarith
  have ha1: - (T0+4) ≤ a:=by unfold a;change -(T0+4) ≤ -(K:ℝ)*h-η;linarith
  have ha2:a ≤  -T0:=by unfold a;change -(K:ℝ)*h-η ≤  -T0;linarith
  have haN:a+(N:ℝ)*h=(K:ℝ)*h+2*h-η:=by unfold a N η;push_cast;ring
  have hb1:T0 < a+(N:ℝ)*h:=by rw [haN];linarith
  have hb2:a+(N:ℝ)*h ≤ T0+4:=by rw [haN];linarith
  have hFine:∀i:ℕ,η ≤ |a+(i:ℝ)*(h/M)|:=by
    intro i
    let z:ℤ:=(i:ℤ)-(K:ℤ)*(M:ℤ)
    have he:a+(i:ℝ)*(h/M)=(h/M)*((z:ℝ)-1/2):=by unfold a z;push_cast;field_simp;ring
    rw [he,abs_mul,abs_of_nonneg (by positivity:h/M≥0)]
    have H:=mul_le_mul_of_nonneg_left (half_integer_away z) (show 0 ≤ h/M by positivity)
    exact (by unfold η;ring : η=h/M*(1/2)).le.trans H
  have hCoarse:∀i:ℕ,η ≤ |a+(i:ℝ)*h|:=by
    intro i
    have he:(i:ℝ)*h=((i*M:ℕ):ℝ)*(h/M):=by push_cast;field_simp;ring
    rw [he]
    exact hFine (i*M)
  exact ⟨u,N,a,η,hη,ha1,ha2,hb1,hb2,hBudget,hCoarse,hFine⟩
end
end R339.CSWZ
