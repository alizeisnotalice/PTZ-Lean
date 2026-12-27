import R256.ActualWindowMeasurable

namespace R256.Actual
open Set MeasureTheory
open scoped ENNReal BigOperators

theorem ennreal_le_integer_tail_sum (z : ℝ≥0∞) :
    z ≤ ∑' n : ℕ, if (n:ℝ≥0∞)<z then 1 else 0 := by
  classical
  by_cases hz : z=⊤
  · subst z
    have h (m : ℕ) : (m:ℝ≥0∞) ≤ ∑' n : ℕ, if (n:ℝ≥0∞)<⊤ then 1 else 0 := by
      rw [ENNReal.tsum_eq_iSup_nat]
      apply le_iSup_of_le m
      simp [ENNReal.natCast_lt_top]
    calc ⊤ = ⨆ n : ℕ, (n:ℝ≥0∞) := ENNReal.iSup_natCast.symm
      _ ≤ _ := iSup_le h
  · let m := Nat.ceil z.toReal
    have hm : z≤(m:ℝ≥0∞) := (ENNReal.toReal_le_toReal hz (by simp)).mp (by simpa using Nat.le_ceil z.toReal)
    refine hm.trans ?_
    rw [ENNReal.tsum_eq_iSup_nat]
    apply le_iSup_of_le m
    have hlt (n : ℕ) (hn : n∈Finset.range m) : (n:ℝ≥0∞)<z :=
      (ENNReal.toReal_lt_toReal (by simp) hz).mp (by
        rw [ENNReal.toReal_natCast]
        exact Nat.lt_ceil.mp (Finset.mem_range.mp hn))
    simpa only [hlt,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] using
      (show (m:ℝ≥0∞) ≤ ∑ n ∈ Finset.range m, if (n:ℝ≥0∞)<z then 1 else 0 by
        rw [Finset.sum_congr rfl (fun n hn=>if_pos (hlt n hn))]
        simp [nsmul_eq_mul])

theorem lintegral_le_tsum_integer_tails {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (g : Ω→ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x, g x ∂μ ≤ ∑' n : ℕ, μ {x | (n:ℝ≥0∞)<g x} := by
  let E : ℕ→Set Ω := fun n=>{x | (n:ℝ≥0∞)<g x}
  have hpoint (x : Ω) : g x ≤ ∑' n : ℕ, (E n).indicator (fun _=>1) x := by
    simpa [E,Set.indicator_apply] using ennreal_le_integer_tail_sum (g x)
  refine (lintegral_mono hpoint).trans ?_
  rw [lintegral_tsum (fun n=>(measurable_const.indicator (measurableSet_lt measurable_const hg)).aemeasurable)]
  apply ENNReal.tsum_le_tsum
  intro n
  rw [lintegral_indicator (measurableSet_lt measurable_const hg),lintegral_const,Measure.restrict_apply_univ,one_mul]

theorem summable_shifted_inverse_square : Summable (fun k : ℕ => ((k:ℝ)+2)^(-2:ℝ)) := by
  have h := (Real.summable_nat_rpow.mpr (by norm_num : (-2:ℝ)< -1))
  have h' := (summable_nat_add_iff (f:=fun n:ℕ=>(n:ℝ)^(-2:ℝ)) 2).mpr h
  simpa [Nat.cast_add] using h'

theorem exp_geometric_tsum_finite (c : ℝ) (hc : 0<c) :
    (∑' n : ℕ, ENNReal.ofReal (Real.exp (-c*(n:ℝ)))) ≠ ⊤ := by
  have hq : Real.exp (-c)<1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc)
  have hs := summable_geometric_of_lt_one (Real.exp_pos (-c)).le hq
  have heq (n : ℕ) : Real.exp (-c*(n:ℝ)) = (Real.exp (-c))^n := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  simp_rw [heq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n=>pow_nonneg (Real.exp_pos (-c)).le _) hs]
  exact ENNReal.ofReal_ne_top


section Exponential
variable {Ω : Type*} [MeasurableSpace Ω]

theorem low_tail_bound (μ : Measure Ω) [IsFiniteMeasure μ] (Z : ℕ→Ω→ℝ≥0∞)
    (hZ : ∀ k, Measurable (Z k)) (C c : ℝ) (hC : 0≤C) (hc : 0<c)
    (hTail : ∀ k (u : ℝ), 0≤u → μ {x | ENNReal.ofReal u < Z k x} ≤ ENNReal.ofReal (C*Real.exp (-c*u))) :
    ∫⁻ x, ⨆ k, Z k x / ENNReal.ofReal (Real.log ((k:ℝ)+2)) ∂μ ≤
      ENNReal.ofReal (4/c) * (μ Set.univ +
        ENNReal.ofReal C * (∑' k : ℕ, ENNReal.ofReal (((k:ℝ)+2)^(-2:ℝ))) *
          (∑' n : ℕ, ENNReal.ofReal (Real.exp (-(2*Real.log 2)*(n:ℝ))))) := by
  let B := 4/c
  have hB : 0<B := by unfold B; positivity
  let G : Ω→ℝ≥0∞ := fun x=>⨆ k, Z k x/ENNReal.ofReal (B*Real.log ((k:ℝ)+2))
  have hG : Measurable G := Measurable.iSup (fun k => (hZ k).div_const _)
  let S := ∑' k : ℕ, ENNReal.ofReal (((k:ℝ)+2)^(-2:ℝ))
  have hS : S≠⊤ := by
    unfold S
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k=>Real.rpow_nonneg (by positivity) _) summable_shifted_inverse_square]
    exact ENNReal.ofReal_ne_top
  have hlog2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hbound (n : ℕ) (hn : 1≤n) :
      μ {x | (n:ℝ≥0∞)<G x} ≤
        ENNReal.ofReal C * S * ENNReal.ofReal (Real.exp (-(2*Real.log 2)*(n:ℝ))) := by
    have heq : {x | (n:ℝ≥0∞)<G x} = ⋃ k : ℕ,
        {x | ENNReal.ofReal ((n:ℝ)*B*Real.log ((k:ℝ)+2)) < Z k x} := by
      ext x
      unfold G
      simp only [mem_iUnion,mem_setOf_eq,lt_iSup_iff]
      apply exists_congr
      intro k
      have hlog : 0<Real.log ((k:ℝ)+2) := Real.log_pos (by linarith [show (0:ℝ)≤(k:ℝ) by positivity])
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr (mul_pos hB hlog)))) (Or.inl ENNReal.ofReal_ne_top)]
      have hreal : ENNReal.ofReal ((n:ℝ)*B*Real.log ((k:ℝ)+2)) =
          (n:ℝ≥0∞)*ENNReal.ofReal (B*Real.log ((k:ℝ)+2)) := by
        rw [mul_assoc,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
      rw [hreal]
    rw [heq]
    refine (measure_iUnion_le _).trans ?_
    have hpoint (k : ℕ) :
        μ {x | ENNReal.ofReal ((n:ℝ)*B*Real.log ((k:ℝ)+2)) < Z k x} ≤
          ENNReal.ofReal C * ENNReal.ofReal (((k:ℝ)+2)^(-2:ℝ)) *
            ENNReal.ofReal (Real.exp (-(2*Real.log 2)*(n:ℝ))) := by
      have hlog0 : 0≤Real.log ((k:ℝ)+2) := Real.log_nonneg (by linarith [show (0:ℝ)≤(k:ℝ) by positivity])
      have hh := hTail k ((n:ℝ)*B*Real.log ((k:ℝ)+2)) (mul_nonneg (by positivity) hlog0)
      refine hh.trans ?_
      rw [← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hassoc : C*((k:ℝ)+2)^(-2:ℝ)*Real.exp (-(2*Real.log 2)*(n:ℝ)) =
          C*(((k:ℝ)+2)^(-2:ℝ)*Real.exp (-(2*Real.log 2)*(n:ℝ))) := mul_assoc ..
      rw [hassoc]
      apply mul_le_mul_of_nonneg_left _ hC
      have hlog : Real.log 2 ≤ Real.log ((k:ℝ)+2) :=
        Real.log_le_log (by norm_num) (by linarith [show (0:ℝ)≤(k:ℝ) by positivity])
      have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
      have he : c * ((n:ℝ)*B*Real.log ((k:ℝ)+2)) = 4*(n:ℝ)*Real.log ((k:ℝ)+2) := by
        have hcb : c*B=4 := by unfold B; field_simp [hc.ne']
        calc c*((n:ℝ)*B*Real.log ((k:ℝ)+2)) = c*B*((n:ℝ)*Real.log ((k:ℝ)+2)) := by ring
          _ = _ := by rw [hcb]; ring
      have hpow : -c*((n:ℝ)*B*Real.log ((k:ℝ)+2)) ≤
          (-2:ℝ)*Real.log ((k:ℝ)+2) - (2*Real.log 2)*(n:ℝ) := by
        rw [neg_mul,he]
        nlinarith [mul_nonneg (show 0≤(n:ℝ)-1 by linarith) (show 0≤Real.log ((k:ℝ)+2) by linarith [hlog]),
          mul_le_mul_of_nonneg_left hlog (show (0:ℝ)≤(n:ℝ) by positivity)]
      rw [Real.rpow_def_of_pos (show (0:ℝ)<(k:ℝ)+2 by positivity),mul_comm (Real.log ((k:ℝ)+2)),
        ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    refine (ENNReal.tsum_le_tsum hpoint).trans_eq ?_
    rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left]
  have hGbound : (∫⁻ x, G x ∂μ) ≤ μ Set.univ +
        ENNReal.ofReal C*S * ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(2*Real.log 2)*(n:ℝ))) := by
    have htail := lintegral_le_tsum_integer_tails μ G hG
    have hsum0 : (∑' n : ℕ, μ {x | (n:ℝ≥0∞)<G x}) ≤
        (∑' n : ℕ, ((if n=0 then μ Set.univ else 0) +
            ENNReal.ofReal C*S*ENNReal.ofReal (Real.exp (-(2*Real.log 2)*(n:ℝ))))) := by
      apply ENNReal.tsum_le_tsum
      intro n
      by_cases hn : n=0
      · exact (measure_mono (subset_univ _)).trans (by simp [hn])
      · simpa [hn] using hbound n (Nat.one_le_iff_ne_zero.mpr hn)
    rw [ENNReal.tsum_add,ENNReal.tsum_mul_left] at hsum0
    have heq : (∑' n : ℕ, if n=0 then μ Set.univ else 0) = μ Set.univ := by simp
    rw [heq] at hsum0
    exact htail.trans hsum0
  have heq : (fun x=>⨆ k, Z k x / ENNReal.ofReal (Real.log ((k:ℝ)+2))) =
      (fun x=>ENNReal.ofReal B * G x) := by
    funext x
    unfold G
    rw [ENNReal.mul_iSup]
    congr 1
    funext k
    have hlog : 0<Real.log ((k:ℝ)+2) := Real.log_pos (by linarith [show (0:ℝ)≤(k:ℝ) by positivity])
    rw [ENNReal.ofReal_mul hB.le]
    simp only [div_eq_mul_inv]
    rw [ENNReal.mul_inv (Or.inl (ne_of_gt (ENNReal.ofReal_pos.mpr hB))) (Or.inl ENNReal.ofReal_ne_top)]
    symm
    calc ENNReal.ofReal B * (Z k x * ((ENNReal.ofReal B)⁻¹*(ENNReal.ofReal (Real.log ((k:ℝ)+2)))⁻¹)) =
        (ENNReal.ofReal B*(ENNReal.ofReal B)⁻¹)*(Z k x*(ENNReal.ofReal (Real.log ((k:ℝ)+2)))⁻¹) := by ac_rfl
      _ = _ := by rw [ENNReal.mul_inv_cancel (ne_of_gt (ENNReal.ofReal_pos.mpr hB)) ENNReal.ofReal_ne_top,one_mul]
  rw [heq,lintegral_const_mul _ hG]
  exact mul_le_mul_left' hGbound _


theorem high_tail_bound (μ : Measure Ω) [IsFiniteMeasure μ] (Z : ℕ→Ω→ℝ≥0∞)
    (hZ : ∀ k, Measurable (Z k)) (C c : ℝ) (hC : 0≤C) (hc : 0<c)
    (hTail : ∀ k (u : ℝ), 0≤u → μ {x | ENNReal.ofReal u < Z k x} ≤ ENNReal.ofReal (C*Real.exp (-c*u))) :
    ∫⁻ x, ⨆ k : ℕ, if ENNReal.ofReal ((2:ℝ)^((k:ℝ)/2)) < Z k x then Z k x else 0 ∂μ ≤
      ENNReal.ofReal C * (∑' k : ℕ, ENNReal.ofReal (Real.exp (-(c*Real.log 2/4)*(k:ℝ)))) *
        (∑' n : ℕ, ENNReal.ofReal (Real.exp (-(c/2)*(n:ℝ)))) := by
  let G : Ω→ℝ≥0∞ := fun x=>⨆ k : ℕ, if ENNReal.ofReal ((2:ℝ)^((k:ℝ)/2)) < Z k x then Z k x else 0
  have hG : Measurable G := by
    apply Measurable.iSup
    intro k
    exact Measurable.ite (measurableSet_lt measurable_const (hZ k)) (hZ k) measurable_const
  let S := ∑' k : ℕ, ENNReal.ofReal (Real.exp (-(c*Real.log 2/4)*(k:ℝ)))
  have hl2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hS : S≠⊤ := exp_geometric_tsum_finite _ (by positivity)
  have hbound (n : ℕ) : μ {x | (n:ℝ≥0∞)<G x} ≤
      ENNReal.ofReal C * S * ENNReal.ofReal (Real.exp (-(c/2)*(n:ℝ))) := by
    have heq : {x | (n:ℝ≥0∞)<G x} = ⋃ k : ℕ,
        {x | ENNReal.ofReal (max (n:ℝ) ((2:ℝ)^((k:ℝ)/2))) < Z k x} := by
      ext x
      unfold G
      simp only [mem_setOf_eq,mem_iUnion,lt_iSup_iff]
      apply exists_congr
      intro k
      by_cases hk : ENNReal.ofReal ((2:ℝ)^((k:ℝ)/2)) < Z k x
      · rw [if_pos hk]
        constructor
        · intro hn
          rcases le_total (n:ℝ) ((2:ℝ)^((k:ℝ)/2)) with h | h
          · simpa [max_eq_right h] using hk
          · simpa [max_eq_left h] using hn
        · intro h
          have hh := (ENNReal.ofReal_le_ofReal (le_max_left ..)).trans_lt h
          simpa using hh
      · rw [if_neg hk]
        exact iff_of_false (not_lt_of_ge bot_le)
          (fun h => hk ((ENNReal.ofReal_le_ofReal (le_max_right ..)).trans_lt h))
    rw [heq]
    refine (measure_iUnion_le _).trans ?_
    have hpoint (k : ℕ) :
        μ {x | ENNReal.ofReal (max (n:ℝ) ((2:ℝ)^((k:ℝ)/2))) < Z k x} ≤
          ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-(c*Real.log 2/4)*(k:ℝ))) *
            ENNReal.ofReal (Real.exp (-(c/2)*(n:ℝ))) := by
      refine (hTail k _ (le_trans (Nat.cast_nonneg n) (le_max_left ..))).trans ?_
      rw [← ENNReal.ofReal_mul hC,← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hC
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hT : (k:ℝ)/2*Real.log 2 ≤ (2:ℝ)^((k:ℝ)/2) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
        linarith [Real.add_one_le_exp (Real.log 2*((k:ℝ)/2))]
      have hmax1 := le_max_left (n:ℝ) ((2:ℝ)^((k:ℝ)/2))
      have hmax2 := le_max_right (n:ℝ) ((2:ℝ)^((k:ℝ)/2))
      nlinarith
    refine (ENNReal.tsum_le_tsum hpoint).trans_eq ?_
    rw [ENNReal.tsum_mul_right,ENNReal.tsum_mul_left]
  have hsum := (lintegral_le_tsum_integer_tails μ G hG).trans (ENNReal.tsum_le_tsum hbound)
  rw [ENNReal.tsum_mul_left] at hsum
  exact hsum

end Exponential
end R256.Actual
