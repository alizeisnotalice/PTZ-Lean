import Mathlib
namespace R411
open Set Filter Metric
open scoped ENNReal RealInnerProductSpace Classical
noncomputable section
set_option maxHeartbeats 1500000

/-- Synchronous recurrence collapse without multiplying a geometric
crossing constant at each level. A smaller parent exponent β0<β<α
allows large fixed branching b to absorb the entire parent term. -/
theorem chanRecurrence_collapse (α β γ : ℝ) (hγ : 0≤γ) (hγβ : γ<β) (hβα : β<α)
    (C₀ C₁ : ℝ) (h₀ : 0≤C₀) (h₁ : 0≤C₁) :
    ∃ b : ℕ,2≤b ∧ ∃ K : ℝ,0<K ∧
      ∀ (N : ℝ) (L : ℕ→ℝ),1≤N→L 0≤1→
      (∀ j,L (j+1)≤C₀*((b:ℝ)^(j+1))^α+
        C₁*(b:ℝ)^γ*L j+C₀*(b:ℝ)*Real.log (2+N))→
      ∀ j,L j≤K*(((b:ℝ)^j)^α+((b:ℝ)^j)^β*Real.log (2+N)) := by
  have hβ : 0<β := lt_of_le_of_lt hγ hγβ
  have hα : 0<α := hβ.trans hβα
  have hδ : 0<β-γ := sub_pos.mpr hγβ
  obtain ⟨b,hb'⟩ := exists_nat_gt (max 2 ((2*C₁+1)^((β-γ)⁻¹)))
  have hb : 2≤b := by exact_mod_cast (show (2:ℝ)≤b by linarith [le_max_left (2:ℝ) ((2*C₁+1)^((β-γ)⁻¹))])
  have hbR : 0<(b:ℝ) := by exact_mod_cast (show 0<b by omega)
  have hb1 : 1≤(b:ℝ) := by exact_mod_cast (show 1≤b by omega)
  have hB0 : (2*C₁+1)^((β-γ)⁻¹)≤(b:ℝ) := (le_max_right _ _).trans hb'.le
  have hB := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hB0 hδ.le
  rw [← Real.rpow_mul (by positivity : 0≤2*C₁+1),inv_mul_cancel₀ hδ.ne',Real.rpow_one] at hB
  have hAbs : C₁*(b:ℝ)^γ≤(b:ℝ)^β/2 := by
    have H := mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hbR.le γ)
    rw [← Real.rpow_add hbR,show β-γ+γ=β by ring] at H
    nlinarith [Real.rpow_nonneg hbR.le γ]
  let K := 2*(C₀*(b:ℝ)+C₀+1)
  refine ⟨b,hb,K,by unfold K; positivity,?_⟩
  intro N L hN hL hRec j
  have hLog : 0≤Real.log (2+N) := Real.log_nonneg (by linarith)
  have hK : 0<K := by unfold K; positivity
  have hK0 : C₀≤K/2 := by unfold K; nlinarith
  have hK1 : C₀*(b:ℝ)≤K/2 := by unfold K; linarith
  induction j with
  | zero =>
    simpa only [pow_zero,Real.one_rpow,one_mul] using
      hL.trans (show 1≤K*(1+Real.log (2+N)) by unfold K; nlinarith [mul_nonneg h₀ hbR.le,mul_nonneg h₀ hLog])
  | succ j IH =>
    have hT0 : 0<(b:ℝ)^j := pow_pos hbR _
    have hT1 : 1≤(b:ℝ)^(j+1) := one_le_pow₀ hb1
    have hTα : 0≤((b:ℝ)^j)^α := Real.rpow_nonneg hT0.le _
    have hTβ : 0≤((b:ℝ)^j)^β := Real.rpow_nonneg hT0.le _
    have hTα' : ((b:ℝ)^j)^α*(b:ℝ)^α=((b:ℝ)^(j+1))^α := by rw [pow_succ,Real.mul_rpow hT0.le hbR.le]
    have hTβ' : ((b:ℝ)^j)^β*(b:ℝ)^β=((b:ℝ)^(j+1))^β := by rw [pow_succ,Real.mul_rpow hT0.le hbR.le]
    have hBα : (b:ℝ)^β≤(b:ℝ)^α := Real.rpow_le_rpow_of_exponent_le hb1 hβα.le
    have hPα : C₁*(b:ℝ)^γ*(K*((b:ℝ)^j)^α)≤K*((b:ℝ)^(j+1))^α/2 := by
      calc
        _≤((b:ℝ)^β/2)*(K*((b:ℝ)^j)^α) := mul_le_mul_of_nonneg_right hAbs (mul_nonneg hK.le hTα)
        _≤((b:ℝ)^α/2)*(K*((b:ℝ)^j)^α) := by gcongr
        _=_ := by rw [← hTα']; ring
    have hPβ : C₁*(b:ℝ)^γ*(K*((b:ℝ)^j)^β*Real.log (2+N))≤
        K*((b:ℝ)^(j+1))^β*Real.log (2+N)/2 := by
      calc
        _≤((b:ℝ)^β/2)*(K*((b:ℝ)^j)^β*Real.log (2+N)) :=
          mul_le_mul_of_nonneg_right hAbs (mul_nonneg (mul_nonneg hK.le hTβ) hLog)
        _=_ := by rw [← hTβ']; ring
    have hFα : C₀*((b:ℝ)^(j+1))^α≤K*((b:ℝ)^(j+1))^α/2 := by
      linarith [mul_le_mul_of_nonneg_right hK0 (Real.rpow_nonneg (pow_nonneg hbR.le (j+1)) α)]
    have hFβ : C₀*(b:ℝ)*Real.log (2+N)≤K*((b:ℝ)^(j+1))^β*Real.log (2+N)/2 := by
      have H := Real.one_le_rpow hT1 hβ.le
      have H' := le_mul_of_one_le_right (by positivity : 0≤K/2) H
      nlinarith [mul_le_mul_of_nonneg_right (hK1.trans H') hLog]
    have hI := mul_le_mul_of_nonneg_left IH (mul_nonneg h₁ (Real.rpow_nonneg hbR.le γ))
    linarith [hRec j,hI,hPα,hPβ,hFα,hFβ]

end
end R411
