import R339.ActualSpread
namespace R339.Actual
open MeasureTheory Set Filter Finset Metric
open scoped ENNReal NNReal Topology BigOperators Classical
noncomputable section
set_option maxHeartbeats 3000000

lemma spread_mass_rate {D B M ℓ s:ℕ}(hD:0<D)(hB:0<B)
    (h:ℓ ≤ scaleBudgetH D B M+scaleBudgetK B M*s):
    (1-((2:ℝ)^D)⁻¹)^s ≤ spreadConst D B M*(2:ℝ)^(-spreadBeta D B M*(ℓ:ℝ)):=by
  let p:=1-((2:ℝ)^D)⁻¹
  let β:=spreadBeta D B M
  let K:ℝ:=scaleBudgetK B M
  let H:ℝ:=scaleBudgetH D B M
  have hL:1<(2:ℝ)^D:=one_lt_pow₀ (by norm_num) hD.ne'
  have hp:0<p:=sub_pos.mpr (inv_lt_one_of_one_lt₀ hL)
  have hβ:0<β:=spreadBeta_pos hD hB
  have hK:0<K:=by unfold K scaleBudgetK; exact_mod_cast Nat.mul_pos hB (Nat.succ_pos M)
  have hlog:0<Real.log 2:=Real.log_pos (by norm_num)
  have hRate:β*(Real.log 2*K) ≤ -Real.log p:=
    (le_div_iff₀ (mul_pos hlog hK)).mp (spreadBeta_le_rate D B M)
  have hh:(ℓ:ℝ) ≤ H+K*(s:ℝ):=by unfold H K;exact_mod_cast h
  have h1:β*Real.log 2*((ℓ:ℝ)-H) ≤ β*Real.log 2*K*(s:ℝ):=by nlinarith [mul_le_mul_of_nonneg_left hh (mul_nonneg hβ.le hlog.le)]
  have h2:β*Real.log 2*K*(s:ℝ) ≤ -Real.log p*(s:ℝ):=by
    rw [mul_assoc β (Real.log 2) K]
    exact mul_le_mul_of_nonneg_right hRate (Nat.cast_nonneg _)
  have hExp:(s:ℝ)*Real.log p ≤ (β*H-β*(ℓ:ℝ))*Real.log 2:=by nlinarith [h1,h2]
  change p^s≤(2:ℝ)^(β*H)*(2:ℝ)^(-β*(ℓ:ℝ))
  rw [←Real.rpow_add (by norm_num:0<(2:ℝ)),Real.rpow_def_of_pos (by norm_num:0<(2:ℝ)),
     ←Real.exp_log (pow_pos hp s),Real.log_pow]
  apply Real.exp_le_exp.mpr
  nlinarith [hExp]

/-- Actual geometric spread-out theorem for the compact product-digit law.
All missing-child events charged to genuine prefixes; arbitrary Borel
subset, all singular dyadic radii through the base-b scale B*N. -/
theorem actual_spread_mass {D B:ℕ}(hD:0<D)(hB:3≤B)(m:ℕ→ℕ)(hm:∀j,1 ≤ m j)(hmono:Monotone m)
    (N ℓ:ℕ)(Θ:Set (Param D))(hΘ:MeasurableSet Θ)
    (hSing:∀x∈Θ,ℓ≤(singularScales Θ x (B*N) (spreadBeta D B (m (B*N)))).card):
    digitLaw (2^B) (fun a=>activeLevel B m (a+1)) Θ ≤
      ENNReal.ofReal (spreadConst D B (m (B*N))*(2:ℝ)^(-spreadBeta D B (m (B*N))*(ℓ:ℝ))):=by
  let n:=fun a=>activeLevel B m (a+1)
  have hn:StrictMono n:=(activeLevel_strictMono hm).comp (fun _ _ h=>Nat.succ_lt_succ h)
  let M:=m (B*N)
  let A:=prefixCount n hn N
  let T:=retained (2^B) n Θ A
  have hb:8≤2^B:=by exact (show 8=2^3 by norm_num).le.trans (Nat.pow_le_pow_right (by norm_num) hB)
  have hMass:=retained_measure_le (by omega:5≤2^B) n hn Θ hΘ N
  change digitLaw (2^B) n Θ ≤ _ 
  refine hMass.trans ?_
  change (T.card:ℝ≥0∞)*(((2:ℝ≥0∞)^D)⁻¹)^A ≤ _
  by_cases hT:T.Nonempty
  · obtain ⟨w,hw,hmin⟩:=Finset.exists_min_image T (treeMarks T) hT
    let s:=treeMarks T w
    obtain ⟨ω,hω,he⟩:=retained_mem.mp hw
    have hMarks:=actual_scale_marks hB m hm hmono N Θ ω
    change (singularScales Θ (digitPoint (2^B) n ω) (B*N) (spreadBeta D B M)).card ≤
      scaleBudgetH D B M+scaleBudgetK B M*treeMarks T (pathRestrict A ω) at hMarks
    rw [he] at hMarks
    have hℓ:= (hSing (digitPoint (2^B) n ω) hω).trans hMarks
    have hL:2≤Fintype.card (Word D):=by simp [Word,Fintype.card_fun]; exact (show 2=2^1 by norm_num).le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
    have hC:=actual_branching_card hL T hmin
    have hFac:(Fintype.card (Word D):ℝ)=(2:ℝ)^D:=by simp [Word,Fintype.card_fun]
    rw [hFac] at hC
    have hp:0<((2:ℝ)^D):=by positivity
    have hR: (T.card:ℝ)*(((2:ℝ)^D)⁻¹)^A ≤ (1-((2:ℝ)^D)⁻¹)^s :=by
      have hh:=mul_le_mul_of_nonneg_right hC (pow_nonneg (inv_nonneg.mpr hp.le) A)
      refine hh.trans_eq ?_
      change ((2:ℝ)^D)^A*(1-((2:ℝ)^D)⁻¹)^s*(((2:ℝ)^D)⁻¹)^A=(1-((2:ℝ)^D)⁻¹)^s
      simp only [inv_pow]
      field_simp [hp.ne'] <;> ring
    have hRate:= spread_mass_rate hD (by omega:0<B) hℓ
    have hFin: (T.card:ℝ≥0∞)*(((2:ℝ≥0∞)^D)⁻¹)^A ≠ ⊤:=ENNReal.mul_ne_top (by simp)
      (ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr (pow_ne_zero D (by norm_num))))
    apply (ENNReal.toReal_le_toReal hFin ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_pow,ENNReal.toReal_inv,ENNReal.toReal_pow]
    norm_num only [ENNReal.toReal_ofNat]
    rw [ENNReal.toReal_ofReal (by unfold spreadConst;positivity)]
    exact hR.trans hRate
  · have hEmpty:T=∅:=Finset.not_nonempty_iff_eq_empty.mp hT
    simp [hEmpty]

end
end R339.Actual
